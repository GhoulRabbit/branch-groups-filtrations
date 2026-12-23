import BqChainRows
import BqSaturated
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

/-- The cost of projections per level. -/
def unitCost (X : Type) := bits (letters X)
def liftCoeff (X : Type) := 1 + unitCost X / bits 2

theorem unitCost_nonneg (X : Type) [Finite X] : 0 ≤ unitCost X :=
  bits_nonneg (letters_pos X).ne'

theorem liftCoeff_pos (X : Type) [Finite X] : 0 < liftCoeff X :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (unitCost_nonneg X) bits_two.le)

theorem cut_at_le [Finite X] (hd : 2 ≤ Nat.card X) {q a : ℕ} (h : q+a ≤ n) (c : ℕ)
    {σ : ℝ} (hσ : (Nat.card X:ℝ)⁻¹ ≤ σ) :
    cutRate X (c+q) n ≤ (Nat.card X:ℝ)^c * unitCost X * σ^a := by
  let D := (Nat.card X:ℝ)
  have one : 1 ≤ D := base_unit hd
  have pp : 0 < D := zero_lt_one.trans_le one
  have b := unitCost_nonneg X
  calc
    _ ≤ D^(c+q) * unitCost X / D^(q+a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one h)
    _ = D^c * unitCost X * (D⁻¹)^a := by
      rw [pow_add,pow_add,inv_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_pos.mpr pp).le hσ a)
      (by positivity)

variable [Finite X] [Nonempty X]

theorem lift_at_le (hd : 2 ≤ Nat.card X) (W K : Sg X) (j s : ℕ) :
    liftRate W K j s ≤ liftCoeff X * (Nat.card X:ℝ)^(j+s) := by
  have one := base_unit hd
  have pp := zero_lt_one.trans_le one
  have w0 : 0 ≤ width (picture K s) := ln_pos _
  have w1 : width (picture K s) ≤ (Nat.card X:ℝ)^s * unitCost X := by
    rw [ln_full]
    exact row_cost hd K s
  have act := fraction_le W j
  rw [fraction,div_le_iff₀ (pow_pos pp _),one_mul] at act
  have size := div_le_div_of_nonneg_right w1 bits_two.le
  unfold liftRate liftCoeff
  refine (mul_le_mul_of_nonneg_right act
    (add_nonneg zero_le_one (div_nonneg w0 bits_two.le))).trans ?_
  rw [pow_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_comm (unitCost X)]
  exact add_le_add (one_le_pow₀ one) size

omit [Finite X] [Nonempty X] in
theorem attenuate {d : ℕ} (hd : 2 ≤ d) {ρ σ : ℝ}
    (hp : 0 < ρ) (hu : ρ < 1) (hs : 0 < σ) (t : ℕ) :
    ∃ L : ℕ, ∀ a m i : ℕ, L*a ≤ m → i ≤ (t+2)*a →
      (d : ℝ)^i * ρ^m ≤ σ^a := by
  have dp := zero_lt_one.trans_le (base_unit hd)
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (div_pos hs (pow_pos dp (t+2))) hu
  have h := (lt_div_iff₀ (pow_pos dp (t+2))).mp hL
  refine ⟨L,?_⟩
  intro a m i hm hi
  refine (mul_le_mul (pow_le_pow_right₀ (base_unit hd) hi)
    (pow_le_pow_of_le_one hp.le hu.le hm) (by positivity) (by positivity)).trans ?_
  rw [pow_mul,pow_mul,mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h.le _

end BranchCode
end

#print axioms BranchCode.unitCost_nonneg
#print axioms BranchCode.liftCoeff_pos
#print axioms BranchCode.cut_at_le
#print axioms BranchCode.lift_at_le
#print axioms BranchCode.attenuate
