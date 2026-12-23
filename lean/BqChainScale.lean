import BqChainLoss
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X] {A ρ σ p C : ℝ} {a z : ℕ} {N : Sg X}

/-- At scale a the upper estimate uses the moved fraction of W. The lower
estimate applies simultaneously to every admissible derived group of W. -/
theorem at_scale (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : System G (derivedAt K (r+z)) (c+t)) (u : H ≤ G) (ch : Steps H r W)
    (cl : hull W ≤ W) (R : Kernel G N) (cover : G ⊓ level X (a+n) ≤ N)
    (hA : 0 < A) (hr : 0 < ρ) (hh : FastDefect G H A ρ) (hw : FastSupport W A ρ)
    (hσ : (Nat.card X:ℝ)⁻¹ ≤ σ) (rs : ρ ≤ σ)
    (hs : t+a ≤ n)
    (fade : (Nat.card X:ℝ)^(a+(t+a)) * ρ^(a+n) ≤ σ^a)
    (hp : 0 < p) (price : p * (Nat.card X:ℝ)^(a+n) ≤ mass N G)
    (near : |mass N (cutAt G W a) - fraction W a * mass N G| ≤
      C * σ^a * mass N G) :
    |mass N (derivedAt W z) - supportMass W * mass N G| ≤
      (C + A + 2 * rowCoeff X c A / p) * σ^a * mass N G := by
  have sig := hr.trans_le rs
  obtain ⟨h1,h2,h3⟩ := rowCoeff_le X c hA
  have s0 : 0 ≤ σ^a := (pow_pos sig _).le
  have h4 : (Nat.card X:ℝ)^c * unitCost X ≤ rowCoeff X c A :=
    (le_add_of_nonneg_right (mul_nonneg (liftCoeff_pos X).le hA.le)).trans h1
  have gap := (hw a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le rs a) hA.le)
  have top : (supportMass W - fraction W a) * bits (letters X) ≤ rowCoeff X c A * σ^a := by
    refine (mul_le_mul_of_nonneg_right gap (unitCost_nonneg X)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h2 s0
  have cut : cutRate X c n ≤ rowCoeff X c A * σ^a := by
    have q := cut_at_le hd (show 0 + a ≤ n by omega) c hσ
    rw [add_zero] at q
    exact q.trans (mul_le_mul_of_nonneg_right h4 s0)
  have low := chain_small T hd dt u ch hA hh hσ (t+a)
    (Nat.add_le_add_left hs a) le_rfl fade
  refine (amount_between T hd R cover (ch.le.trans u) (derivedAt_le W cl z)
    top cut near low le_rfl).trans ?_
  have v := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (show (Nat.card X:ℝ)^(a+n) * p ≤ mass N G by rwa [mul_comm]))
    (show 0 ≤ 2 * rowCoeff X c A * σ^a by positivity)
  rw [← mul_div_assoc,div_eq_mul_inv] at v
  rw [div_eq_mul_inv]
  linarith only [v,mul_le_mul_of_nonneg_right gap (mass_ge R le_rfl)]

end BranchCode
end

#print axioms BranchCode.at_scale
