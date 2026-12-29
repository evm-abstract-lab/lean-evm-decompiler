import Batteries.Tactic.OpenPrivate
import Decompiler.Graph.Flow

/-!
The context analysis runs the dominator algorithm in three directions.
Keep its iteration order and all failure results while avoiding temporary
event pairs, numbered lists and filtered predecessor lists.
-/
namespace Decompiler.Graph.Dominators
open private order intersect from Decompiler.Graph.Flow

/-- Open and close events share their list cell. Keep duplicate and
    out-of-range edges in the schedule just as in the original DFS. -/
private inductive Events where
  | empty
  | visit (node : Nat) (more : Events)
  | close (node : Nat) (more : Events)

private def events : List (Nat × Bool) → Events
  | [] => .empty
  | (x,false)::xs => .visit x (events xs)
  | (x,true)::xs => .close x (events xs)

private def descend (adj : Array (List Nat)) :
    Nat → Array Bool → Array Nat → Events → Array Nat
  | 0,_,post,_ | _+1,_,post,.empty => post.reverse
  | fuel+1,visited,post,.close x more => descend adj fuel visited (post.push x) more
  | fuel+1,visited,post,.visit x more =>
    if !(visited[x]?.getD true) then
      let todo := (adj[x]?.getD []).foldl (fun acc y => Events.visit y acc) (.close x more)
      descend adj fuel (visited.set! x true) post todo
    else descend adj fuel visited post more

private theorem events_fold (xs : List Nat) (start : List (Nat × Bool)) :
    xs.foldl (fun acc y => Events.visit y acc) (events start) =
      events ((forIn (m := Id) xs start (fun y acc => pure (.yield ((y,false)::acc)))).run) := by
  induction xs generalizing start with
  | nil => rfl
  | cons y ys ih =>
    rw [List.forIn_cons]
    exact ih ((y,false)::start)

private theorem descend_eq (adj : Array (List Nat)) (ticks : List Nat)
    (vs : Array Bool) (out : Array Nat) (todo : List (Nat × Bool)) :
    descend adj ticks.length vs out (events todo) =
      (Id.run do
        let mut visited := vs
        let mut post := out
        let mut stack := todo
        for _ in ticks do
          let (x,close) :: rest := stack | break
          stack := rest
          if close then post := post.push x
          else if !(visited[x]?.getD true) then
            visited := visited.set! x true
            stack := (x,true) :: stack
            for y in adj[x]?.getD [] do stack := (y,false) :: stack
        return post.reverse) := by
  induction ticks generalizing vs out todo with
  | nil => rfl
  | cons i ticks ih =>
    rcases todo with _|⟨⟨x,_|_⟩,xs⟩
    · rfl
    · simp only [List.forIn_cons,List.length_cons,events,descend,Bool.false_eq_true,ite_false]
      split
      · have h := events_fold (adj[x]?.getD []) ((x,true)::xs)
        rw [events] at h
        rw [h]
        exact ih ..
      · exact ih ..
    · simp only [List.forIn_cons,List.length_cons,events,descend,ite_true]
      exact ih ..

private def directOrder (adj : Array (List Nat)) (root : Nat) : Array Nat :=
  let edges := adj.foldl (fun s xs => s + xs.length) 0
  descend adj (2*adj.size+edges+1) (Array.replicate adj.size false) #[] (.visit root .empty)

private theorem directOrder_eq (adj : Array (List Nat)) (root : Nat) :
    directOrder adj root = order adj root := by
  let edges := adj.foldl (fun s xs => s + xs.length) 0
  have h := descend_eq adj (List.range' 0 (2*adj.size+edges+1))
    (Array.replicate adj.size false) #[] [(root,false)]
  simp [directOrder,order,events,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,
    edges] at h ⊢
  exact h

/-- Eliminate the list of pairs used only to number reverse postorder. -/
private def ranks (n : Nat) (rpo : Array Nat) : Array Nat :=
  (rpo.foldl (fun (r,i) x => (r.set! x i,i+1)) (Array.replicate n n,0)).1

private theorem ranks_eq (n : Nat) (rpo : Array Nat) :
    ranks n rpo = (forIn (m := Id) rpo.toList.zipIdx (Array.replicate n n)
      (fun (x,i) r => pure (.yield (r.set! x i)))).run := by
  have go (xs : List Nat) (rank : Array Nat) (i : Nat) :
      (xs.foldl (fun (r,k) x => (r.set! x k,k+1)) (rank,i)).1 =
      (forIn (m := Id) (xs.zipIdx i) rank (fun (x,j) r => pure (.yield (r.set! x j)))).run := by
    induction xs generalizing rank i with
    | nil => rfl
    | cons x xs ih =>
      rw [List.zipIdx_cons,List.forIn_cons]
      exact ih _ _
  unfold ranks
  rw [← Array.foldl_toList]
  exact go ..

/-- Keep the exact fuel, equality test and direction of every parent
    step, including the exhaustion result on a malformed input. -/
private def ascend (p rank : Array Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => p.size
  | fuel+1,x,y =>
    if x == y then x
    else if rank[x]! > rank[y]! then ascend p rank fuel p[x]! y
    else ascend p rank fuel x p[y]!

private theorem ascend_eq (p rank : Array Nat) (a b : Nat) :
    ascend p rank (p.size+1) a b = intersect p rank a b := by
  have go (ticks : List Nat) (x y : Nat) :
      ascend p rank ticks.length x y = (Id.run do
        let mut u := x
        let mut v := y
        for _ in ticks do
          if u == v then return u
          if rank[u]! > rank[v]! then u := p[u]! else v := p[v]!
        return p.size) := by
    induction ticks generalizing x y with
    | nil => rfl
    | cons i ticks ih =>
      simp only [List.length_cons,ascend,List.forIn_cons]
      split
      · rfl
      · split
        · exact ih _ _
        · exact ih _ _
  unfold intersect
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have h := go (List.range' 0 (p.size+1)) a b
  simpa [Std.Legacy.Range.size] using h

/-- Skip unavailable predecessors and combine the remaining ones in
    their original order without constructing a filtered list. -/
private def joinParents (n : Nat) (parent rank : Array Nat) : List Nat → Nat
  | [] => n
  | p::ps =>
    if parent[p]?.getD n < n then
      ps.foldl (fun x y => if parent[y]?.getD n < n then ascend parent rank (parent.size+1) x y else x) p
    else joinParents n parent rank ps

private theorem joinParents_eq (n : Nat) (parent rank : Array Nat) (xs : List Nat) :
    joinParents n parent rank xs =
      match xs.filter (fun p => parent[p]?.getD n < n) with
      | [] => n
      | p::ps => ps.foldl (intersect parent rank) p := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [joinParents,List.filter_cons]
    simp only [decide_eq_true_eq]
    split
    · simp only [List.foldl_filter,decide_eq_true_eq,ascend_eq]
    · exact ih

@[inline] private def updateNode (n root : Nat) (back : Array (List Nat)) (rank : Array Nat)
    (node : Nat) (state : Array Nat × Bool) : Id (ForInStep (Array Nat × Bool)) := do
  if node == root then return .yield state
  let id := joinParents n state.1 rank (back[node]?.getD [])
  if id < n && state.1[node]! != id then return .yield (state.1.set! node id,true)
  return .yield state

private theorem updateNode_eq (n root : Nat) (back : Array (List Nat)) (rank : Array Nat) :
    updateNode n root back rank = fun node state => do
      if node == root then return .yield state
      let p::xs := (back[node]?.getD []).filter (fun p => state.1[p]?.getD n < n) | return .yield state
      let id := xs.foldl (intersect state.1 rank) p
      if id < n && state.1[node]! != id then return .yield (state.1.set! node id,true)
      return .yield state := by
  funext node state
  simp only [updateNode,joinParents_eq]
  split
  · rfl
  generalize (back[node]?.getD []).filter (fun p => state.1[p]?.getD n < n) = ps
  cases ps <;> simp

private def compute (adj back : Array (List Nat)) (root : Nat) : Array Nat := Id.run do
  let rpo := directOrder adj root
  let n := adj.size
  let rank := ranks n rpo
  let mut parent := (Array.replicate n n).set! root root
  for _ in [:min (n+1) 64] do
    let (next,changed) ← forIn (m := Id) rpo (parent,false) (updateNode n root back rank)
    parent := next
    if !changed then return parent
  return Array.replicate n n

/-- The order, rank of every node, and all parent updates agree for
    arbitrary inputs. This includes the empty predecessor case and
    the original limit on global iterations. -/
@[csimp] theorem immediateDominators_eq : immediateDominators = compute := by
  funext adj back root
  simp only [compute,directOrder_eq,ranks_eq,updateNode_eq]
  rfl

end Decompiler.Graph.Dominators
