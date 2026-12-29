import WbWords

/-! A perturbation at one input of one letter. The fibres carry a rotation
through p positions. A word is evaluated from the right. -/
namespace WeakBranch.Sparse
variable {I X Y : Type*} {p : ℕ}

def run (a : I → X → X) (x : X) : List I → X
  | [] => x
  | i :: w => a i (run a x w)

/-- One lift of an action to a finite cover. We only need the cyclic
symmetry on the fibres, not transitivity on a fibre. -/
structure Cover (p : ℕ) (a : I → X → X) (Y : Type*) where
  down : Y → X
  onto : Function.Surjective down
  rot : ZMod p → Y → Y
  zero : ∀ y, rot 0 y = y
  plus : ∀ u v y, rot u (rot v y) = rot (u + v) y
  fibre : ∀ u y, down (rot u y) = down y
  col : Y → ZMod p
  read : ∀ u y, col (rot u y) = u + col y
  up : I → Y → Y
  proj : ∀ i y, down (up i y) = a i (down y)
  commute : ∀ i u y, up i (rot u y) = rot u (up i y)

namespace Cover
variable {a : I → X → X} (C : Cover p a Y)

theorem down_run (y : Y) (w : List I) :
    C.down (run C.up y w) = run a (C.down y) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [run, run, C.proj, ih]

variable [DecidableEq I] [DecidableEq X]

/-- Only the full preimage of x under a single chosen letter is changed
at the input, before the old letter acts. -/
def switch (i : I) (x : X) (c : ZMod p) (j : I) (y : Y) : Y :=
  if i = j then C.up j (C.rot (if C.down y = x then c else 0) y) else C.up j y

theorem single_site (i : I) (x : X) (c : ZMod p) (j : I) (y : Y)
    (h : C.switch i x c j y ≠ C.up j y) : j = i ∧ C.down y = x := by
  by_cases e : i = j
  · refine ⟨e.symm, ?_⟩
    by_contra hx
    simp only [switch, ite_eq_left e, ite_eq_right hx, C.zero, ne_eq, not_true_eq_false] at h
  · exact (h (ite_eq_right e)).elim

theorem switched (i : I) (x : X) (c : ZMod p) (y : Y) (w : List I) :
    run (C.switch i x c) y w =
      C.rot (scan i (fun t => if run a (C.down y) t = x then c else 0) w) (run C.up y w) := by
  induction w with
  | nil => simp [run, scan, C.zero]
  | cons j w ih =>
    rw [run, run, ih, scan]
    by_cases e : i = j
    · rw [switch, ite_eq_left e, C.fibre, C.down_run, C.plus, C.commute, ite_eq_left e]
    · rw [switch, ite_eq_right e, C.commute, ite_eq_right e, zero_add]

theorem local_scan (i : I) (x : X) (c : ZMod p) (y : Y) :
    scan i (fun t => if run a (C.down y) t = x then c else 0) =
      (fun t => C.col (run (C.switch i x c) y t)) + (fun t => -C.col (run C.up y t)) := by
  funext t
  rw [Pi.add_apply, C.switched, C.read, add_neg_cancel_right]

#print axioms down_run
#print axioms single_site
#print axioms switched
#print axioms local_scan

end Cover
end WeakBranch.Sparse
