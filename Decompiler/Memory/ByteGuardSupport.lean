import Decompiler.Memory.ByteFactIndex

namespace Decompiler.MemoryBytes.ByteGuardSupport

open MemoryRange

/-- Structural support for interval queries and branch decomposition. A
    sampled unary is an atomic observation: its printed argument is not
    reevaluated by the interval query and does not enter this support. -/
def nodes : Expr → List Expr
  | expression@(.unary _ child) => expression :: nodes child
  | expression@(.binary _ left right) => expression :: (nodes left ++ nodes right)
  | expression@(.ternary _ first second third) =>
      expression :: (nodes first ++ nodes second ++ nodes third)
  | expression => [expression]

theorem nodes_self (expression : Expr) : expression ∈ nodes expression := by
  cases expression <;> simp [nodes]

theorem nodes_trans {parent child expression : Expr}
    (member : child ∈ nodes parent) (inside : expression ∈ nodes child) :
    expression ∈ nodes parent := by
  induction parent with
  | ref _ | lit _ | sampledHash _ | sampledUnary _ _ _ _ =>
      simp only [nodes,List.mem_singleton] at member
      simpa only [member] using inside
  | unary op value ih =>
      rcases List.mem_cons.mp member with same | nested
      · simpa only [same] using inside
      · exact List.mem_cons_of_mem _ (ih nested)
  | binary op left right ih jh =>
      rcases List.mem_cons.mp member with same | nested
      · simpa only [same] using inside
      · rcases List.mem_append.mp nested with first | second
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih first))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (jh second))
  | ternary op first second third ih jh kh =>
      rcases List.mem_cons.mp member with same | nested
      · simpa only [same] using inside
      · rcases List.mem_append.mp nested with earlier | last
        · rcases List.mem_append.mp earlier with one | two
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_left _ (ih one)))
          · exact List.mem_cons_of_mem _
              (List.mem_append_left _ (List.mem_append_right _ (jh two)))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (kh last))

/-- Agreement keeps arbitrary initial intervals, not only Range.top.
    This distinction preserves empty and out-of-word bounds as well. -/
def Agrees (support : List Expr) (left right : List Fact) : Prop :=
  ∀ expression ∈ support, ∀ initial,
    refineBounds left expression initial = refineBounds right expression initial

theorem Agrees.mono {smaller larger : List Expr} {left right : List Fact}
    (agrees : Agrees larger left right) (included : ∀ expression ∈ smaller, expression ∈ larger) :
    Agrees smaller left right := fun expression member => agrees expression (included expression member)

theorem Agrees.unary {left right : List Fact} {op : UInt8} {child : Expr}
    (agrees : Agrees (nodes (.unary op child)) left right) : Agrees (nodes child) left right :=
  agrees.mono (fun _ member => List.mem_cons_of_mem _ member)

theorem Agrees.binary_left {left right : List Fact} {op : UInt8} {a b : Expr}
    (agrees : Agrees (nodes (.binary op a b)) left right) : Agrees (nodes a) left right :=
  agrees.mono (fun _ member => List.mem_cons_of_mem _ (List.mem_append_left _ member))

theorem Agrees.binary_right {left right : List Fact} {op : UInt8} {a b : Expr}
    (agrees : Agrees (nodes (.binary op a b)) left right) : Agrees (nodes b) left right :=
  agrees.mono (fun _ member => List.mem_cons_of_mem _ (List.mem_append_right _ member))

theorem Agrees.prepend {support : List Expr} {left right : List Fact}
    (agrees : Agrees support left right) (fact : Fact) :
    Agrees support (fact :: left) (fact :: right) := by
  intro expression member initial
  simp only [refineBounds,List.foldl_cons]
  exact agrees expression member _

theorem Agrees.prependAll {support : List Expr} {left right : List Fact}
    (agrees : Agrees support left right) (extra : List Fact) :
    Agrees support (extra ++ left) (extra ++ right) := by
  intro expression member initial
  simpa only [refineBounds,List.foldl_append] using
    agrees expression member (refineBounds extra expression initial)

theorem Agrees.appendAll {support : List Expr} {left right : List Fact}
    (agrees : Agrees support left right) (suffix : List Fact) :
    Agrees support (left ++ suffix) (right ++ suffix) := by
  intro expression member initial
  have same := agrees expression member initial
  simp only [refineBounds,List.foldl_append]
  exact congrArg (fun current => refineBounds suffix expression current) same

/-- Every recursive interval operation consults only a node of this exact
    expression. Unrelated initial facts cannot change the returned bounds. -/
theorem bounds_congr (left right : List Fact) (expression : Expr) :
    Agrees (nodes expression) left right →
      boundsWith left expression = boundsWith right expression := by
  fun_induction boundsWith left expression with
  | case1 word =>
      intro agrees
      exact agrees _ (nodes_self _) _
  | case2 child ih =>
      intro agrees
      simp only [boundsWith,ih agrees.unary]
      exact agrees _ (nodes_self _) _
  | case3 a b ih jh | case4 a b ih jh | case5 a b ih jh | case6 a b ih jh | case7 a b ih jh | case8 a b ih jh | case9 a b ih jh =>
      intro agrees
      simp only [boundsWith,ih agrees.binary_left,jh agrees.binary_right]
      exact agrees _ (nodes_self _) _
  | case10 shift child ih =>
      intro agrees
      simp only [boundsWith,ih agrees.binary_right]
      exact agrees _ (nodes_self _) _
  | case11 =>
      intro agrees
      simpa only [boundsWith] using agrees _ (nodes_self _) Range.top

theorem indexed_bounds_congr {left right : List Fact}
    (leftIndex : FactIndex.Index left) (rightIndex : FactIndex.Index right)
    (expression : Expr) (agrees : Agrees (nodes expression) left right) :
    leftIndex.bounds expression = rightIndex.bounds expression := by
  rw [FactIndex.Index.bounds_eq,FactIndex.Index.bounds_eq]
  exact bounds_congr left right expression agrees

end Decompiler.MemoryBytes.ByteGuardSupport
