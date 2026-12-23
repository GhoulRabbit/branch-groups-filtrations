import BqChainDepth
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

theorem length_budget {d s : ℕ} {U : ℝ} (hd : 2 ≤ d) (hs : 0 < s)
    (hu : 0 ≤ U) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k n : ℕ, ∀ y : ℝ, 0 ≤ y → y ≤ U * (d:ℝ)^k →
      (n:ℝ) ≤ γ * Real.log y → n ≤ height s k := by
  let L := Real.log (1+U) + 4*(s:ℝ)*Real.log d + 1
  have a := Real.log_nonneg (show 1 ≤ 1+U by linarith)
  have b := Real.log_nonneg (base_unit hd)
  have hL : 0 < L := by unfold L;positivity
  refine ⟨1/(2*L),by positivity,?_⟩
  intro k n y y0 up bound
  by_cases nt : n = 0
  · simp [nt]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nt
  rcases eq_or_lt_of_le y0 with e|e
  · rw [← e,Real.log_zero,mul_zero] at bound
    linarith
  have ly := Real.log_le_log e (up.trans (mul_le_mul_of_nonneg_right
    (show U ≤ 1 + U by linarith) (by positivity)))
  have dp : 0 < (d:ℝ) := by linarith [real_base hd]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at ly
  have hi : (k:ℝ) ≤ 4*s + (2*(s:ℝ))*(height s k:ℝ) := by
    exact_mod_cast height_upper hs k
  have pk := mul_le_mul_of_nonneg_right hi b
  have extra : 0 ≤ (Real.log (1+U)+2*(s:ℝ)*Real.log d+1)*(height s k:ℝ) := by
    positivity
  have le : Real.log y ≤ L*((height s k:ℝ)+1) := by
    unfold L
    linarith only [ly,pk,extra]
  rw [one_div,inv_mul_eq_div] at bound
  have m := (le_div_iff₀ (by positivity : 0 < 2*L)).mp bound
  have h : 2*(n:ℝ) ≤ (height s k:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [m,le]
  exact_mod_cast (show (n:ℝ) ≤ (height s k:ℝ) by linarith only [h,hn])

end BranchCode
end

#print axioms BranchCode.length_budget
