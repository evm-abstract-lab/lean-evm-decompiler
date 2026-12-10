namespace Decompiler.Analysis.ParallelAll

variable {α : Type}
/-- Disjoint batches share an immutable certificate and evaluate each check
    against its original entry. There is no dependence between entries. -/
private def jobs (test : α → Bool) (width : Nat) : Nat → List α → List (Task Bool)
  | 0, remaining => [Task.spawn fun _ => remaining.all test]
  | k+1, remaining =>
    let batch := remaining.take width
    Task.spawn (fun _ => batch.all test) :: jobs test width k (remaining.drop width)

private theorem jobs_eq (test : α → Bool) (width count : Nat) (items : List α) :
    (jobs test width count items).all Task.get = items.all test := by
  induction count generalizing items with
  | zero => simp [jobs]; rfl
  | succ k ih =>
    simp only [jobs,List.all_cons,ih]
    change ((items.take width).all test && (items.drop width).all test) = items.all test
    rw [← List.all_append, List.take_append_drop]

def all (items : List α) (test : α → Bool) : Bool :=
  let n := items.length
  if n < 512 then items.all test
  else (jobs test ((n+7)/8) 7 items).all Task.get

@[simp] theorem all_eq (items : List α) (test : α → Bool) :
    all items test = items.all test := by
  simp only [all,jobs_eq,ite_self]

end Decompiler.Analysis.ParallelAll
