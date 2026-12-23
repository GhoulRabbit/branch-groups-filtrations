import BqDerivedQuotient
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable {N : Sg X}

def gauge (G N : Sg X) : ℝ := Real.log (1 + mass N G) / Real.log (Nat.card X)

theorem log_units {d k : ℕ} {y U L : ℝ}
    (hd : 2 ≤ d) (lo : 1 ≤ y) (hi : y ≤ (1+U)*(d:ℝ)^k)
    (up : 0 ≤ U) (pos : 0 < L) (bot : L*(d:ℝ)^k ≤ y) :
    |Real.log y / Real.log d - (k:ℝ)| ≤
      (|Real.log (1+U)| + |Real.log L|) / Real.log d := by
  have dp : 0 < (d:ℝ) := by linarith [real_base hd]
  have lp := Real.log_pos (show 1 < (d:ℝ) by linarith [real_base hd])
  have u := Real.log_le_log (by linarith : 0 < y) hi
  have v := Real.log_le_log (by positivity) bot
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at u v
  rw [show Real.log y / Real.log d - (k:ℝ) = (Real.log y - (k:ℝ) * Real.log d)/Real.log d by
    rw [sub_div,mul_div_cancel_right₀ _ lp.ne'],abs_div,abs_of_pos lp]
  apply div_le_div_of_nonneg_right _ lp.le
  rw [abs_le]
  constructor
  · linarith only [v,neg_le_abs (Real.log L),abs_nonneg (Real.log (1+U))]
  · linarith only [u,le_abs_self (Real.log (1+U)),abs_nonneg (Real.log L)]

variable [Finite X] [Nonempty X]

theorem read_scale (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ⦃N : Sg X⦄, Kernel G N →
      |gauge G N - (dval N:ℝ)| ≤ A := by
  obtain ⟨l,u,b,hb,hm⟩ := T.mover hd
  let d := Nat.card X
  let U := (d:ℝ)^(t+1) * bits (letters X)
  let L := min (slope d l) (1/(d:ℝ)^l)
  have dp : 0 < (d:ℝ) := by dsimp [d];linarith [real_base hd]
  have lp := Real.log_pos (show 1 < (d:ℝ) by dsimp [d];linarith [real_base hd])
  have hu : 0 ≤ U := mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne')
  have pos : 0 < L := lt_min (slope_pos hd _) (by positivity)
  refine ⟨(|Real.log (1+U)|+|Real.log L|) / Real.log d,by positivity,?_⟩
  intro N R
  have q := at_dval T hd R
  have nz := mass_ge R le_rfl
  have up := upper_growth T R hd dt q
  have one : 1 ≤ (d:ℝ)^dval N := one_le_pow₀ (base_unit hd)
  refine log_units hd (by linarith) ?_ hu pos ?_
  · rw [add_mul,one_mul]
    exact add_le_add one up
  · by_cases e : l ≤ dval N
    · exact (mul_le_mul_of_nonneg_right (show L ≤ slope d l from min_le_left _ _) (by positivity)).trans
        ((lower_growth T R hd hb hm e q).trans (le_add_of_nonneg_left zero_le_one))
    · have low : L * (d:ℝ)^dval N ≤ 1/(d:ℝ)^l * (d:ℝ)^l :=
        mul_le_mul (min_le_right _ _) (pow_le_pow_right₀ (base_unit hd) (by omega))
          (by positivity) (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at low
      exact low.trans (le_add_of_nonneg_right nz)

end BranchCode
end

#print axioms BranchCode.log_units
#print axioms BranchCode.read_scale
