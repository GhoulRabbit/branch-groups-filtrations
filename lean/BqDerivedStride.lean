import BqDerivedCycle
import BqRootLength
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

def Stride (H : Sg X) (i p q : ℕ) : Prop :=
  ∀ n : ℕ, i ≤ n → track H (n+p) = track H n + q

theorem Stride.repeated {i p q : ℕ} (f : Stride H i p q) (n : ℕ) :
    track H (i+n*p) = track H i + n*q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc, f _ (by omega),ih,add_assoc]

theorem slope_compare {a b p q : ℕ} (h : ∀ n : ℕ, a+n*p ≤ b+n*q) : p ≤ q := by
  by_contra! no
  have u := Nat.mul_le_mul_left (b+1) (show q+1 ≤ p by omega)
  rw [Nat.mul_succ] at u
  have v := h (b+1)
  omega

variable [Finite X] [Nonempty X] {i p q e : ℕ}

theorem recurrent_stride (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H)
    (same : increase (derivedAt H i) = increase (derivedAt H (i+p))) :
    Stride H i p (increase (derivedAt H i) p) := by
  intro n hn
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show i+z+p = i+p+z by omega,track_shift T hd dt R (i+p),
    track_shift T hd dt R i p,track_shift T hd dt R i z,← same]
  omega

theorem compare_stride (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (S : Kernel G W)
    (hp : 0 < p) (a : Stride H i p q) (b : Stride W i p e)
    (d : derivedAt W m ≤ H) : q ≤ e := by
  have e0 : m ≤ m*p := by simpa using Nat.mul_le_mul_left m hp
  have h := (later_le (S.closed T.complete) e0).trans d
  apply slope_compare (a:=track H i) (b:=track W i + m*e)
  intro n
  rw [← a.repeated n,add_assoc,← add_mul,← b.repeated]
  apply depth_mono _ (at_track T hd dt S _) (at_track T hd dt R _)
  rw [show i+(m+n)*p = m*p+(i+n*p) by ring,derived_add W (m*p)]
  exact derived_mono h _

end BranchCode
end

#print axioms BranchCode.Stride.repeated
#print axioms BranchCode.slope_compare
#print axioms BranchCode.recurrent_stride
#print axioms BranchCode.compare_stride
