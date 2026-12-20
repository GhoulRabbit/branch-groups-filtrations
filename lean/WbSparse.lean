import WbRotation

/-! Sparse tests of marked quotients. The number of stages depends only on
the finite target and its marking. A whole stage needs one site at most. -/
namespace WeakBranch.Sparse
universe v
variable {I X Y Q : Type*} {p : ℕ}

inductive Readable (p : ℕ) (A : Set (I → X → X)) : (List I → ZMod p) → Prop
  | read {a} (ha : a ∈ A) (x : X) (f : X → ZMod p) :
      Readable p A (fun w => f (run a x w))
  | add {f g} : Readable p A f → Readable p A g → Readable p A (f + g)
  | neg {f} : Readable p A f → Readable p A (-f)

variable {A : Set (I → X → X)} {B : Set (I → Y → Y)}

theorem Readable.const [Nonempty X] (ha : A.Nonempty) (c : ZMod p) :
    Readable p A (fun _ => c) := by
  obtain ⟨a, h⟩ := ha
  exact .read h (Classical.arbitrary _) (fun _ => c)

theorem Readable.sum {J : Type*} [Nonempty X] (ha : A.Nonempty)
    (s : Finset J) (f : J → List I → ZMod p) (h : ∀ j, Readable p A (f j)) :
    Readable p A (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Readable.const ha 0
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j).add ih

theorem Readable.equal {f : List I → ZMod p} (h : Readable p A f) (u v : List I)
    (e : ∀ a ∈ A, ∀ x, run a x u = run a x v) : f u = f v := by
  induction h with
  | read ha x f => exact congrArg f (e _ ha x)
  | add _ _ a b => exact congrArg₂ (· + ·) a b
  | neg _ t => exact congrArg Neg.neg t

variable [DecidableEq I]

/-- B admits the unchanged lift and all changes at one input of one letter. -/
def Next (p : ℕ) [DecidableEq X] (A : Set (I → X → X)) (B : Set (I → Y → Y)) : Prop :=
  ∀ a ∈ A, ∃ C : Cover p a Y, C.up ∈ B ∧
    ∀ i x c, C.switch i x c ∈ B

variable [DecidableEq X] [Finite X] [Nonempty Y]

theorem Next.read (h : Next p A B) {a : I → X → X} (ha : a ∈ A) (x : X)
    (f : X → ZMod p) (i : I) :
    Readable p B (scan i (fun t => f (run a x t))) := by
  letI := Fintype.ofFinite X
  obtain ⟨C, hu, hs⟩ := h a ha
  obtain ⟨y, rfl⟩ := C.onto x
  let g (z : X) (t : List I) := if run a (C.down y) t = z then f z else 0
  have e : (fun t => f (run a (C.down y) t)) = ∑ z : X, g z := by
    funext t
    simp [Finset.sum_apply, g]
  rw [e, scan_sum]
  apply Readable.sum ⟨_, hu⟩
  intro z
  unfold g
  rw [C.local_scan]
  exact (Readable.read (hs i z (f z)) y C.col).add (Readable.read hu y C.col).neg

theorem Next.scan (h : Next p A B) {f : List I → ZMod p} (hf : Readable p A f)
    (i : I) : Readable p B (WeakBranch.scan i f) := by
  induction hf with
  | read ha x f => exact h.read ha x f i
  | add _ _ a b => rw [scan_add]; exact a.add b
  | neg _ t => rw [scan_neg]; exact t.neg

structure Tower (p : ℕ) (I : Type*) [DecidableEq I] where
  space : ℕ → Type v
  dec : ∀ n, DecidableEq (space n)
  finite : ∀ n, Finite (space n)
  point : ∀ n, Nonempty (space n)
  tests : ∀ n, Set (I → space n → space n)
  base : (tests 0).Nonempty
  step : ∀ n, letI := dec n; Next p (tests n) (tests (n+1))

namespace Tower
variable (T : Tower.{v} p I)
attribute [local instance] Tower.finite Tower.point Tower.dec

theorem inhabited (n : ℕ) : (T.tests n).Nonempty := by
  induction n with
  | zero => exact T.base
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨C, hu, _⟩ := T.step n a ha
    exact ⟨_, hu⟩

theorem counts (n : ℕ) (w : List I) (h : w.length ≤ n) :
    Readable p (T.tests n) (count p w) := by
  induction w generalizing n with
  | nil => exact Readable.const (T.inhabited _) 1
  | cons i w ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [count]
      exact (T.step n).scan (ih n (Nat.le_of_succ_le_succ h)) i

/-- The depth is independent of the initial permutations and the tower. -/
theorem marked [Fact p.Prime] [Finite I] [Group Q] [Finite Q]
    (hp : IsPGroup p Q) (b : I → Q) :
    ∃ k : ℕ, ∀ R : Tower.{v} p I, ∀ u v : List I,
      (∀ a ∈ R.tests k, ∀ x, run a x u = run a x v) → ev b u = ev b v := by
  obtain ⟨s, hs⟩ := finite_p_separation hp b
  refine ⟨s.sup List.length, ?_⟩
  intro R u v e
  apply hs
  intro w hw
  exact (R.counts _ w (Finset.le_sup (f := List.length) hw)).equal u v e

#print axioms Readable.equal
#print axioms Next.read
#print axioms Next.scan
#print axioms counts
#print axioms marked

end Tower
end WeakBranch.Sparse
