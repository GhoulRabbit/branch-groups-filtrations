import BqRetainedLevel
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Finite X] [Nonempty X] {A ρ σ p C : ℝ}

def forestCost (X : Type) (c t : ℕ) (A : ℝ) : ℝ :=
  (Nat.card X:ℝ)^(c+1+t) * unitCost X + A * unitCost X + unitCost X

def tailAt (W : Sg X) (j : ℕ) : ℝ := supportMass W - fraction W j

theorem tailAt_nonneg (W : Sg X) (j : ℕ) : 0 ≤ tailAt W j := sub_nonneg.mpr (fraction_cap W j)

theorem forest_price (X : Type) [Finite X] (hd : 2 ≤ Nat.card X)
    (c t : ℕ) (a : 0 < A) :
    (Nat.card X:ℝ)^c * unitCost X ≤ forestCost X c t A ∧
    unitCost X ≤ forestCost X c t A ∧ 0 ≤ forestCost X c t A := by
  have hb := unitCost_nonneg X
  have h := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (base_unit hd) (show c ≤ c+1+t by omega)) hb
  unfold forestCost
  exact ⟨h.trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right hb)),le_add_of_nonneg_left (by positivity),by positivity⟩

theorem retained_shortfall (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (ch : Steps H r W) (f : Retains H K A ρ)
    (a : 0 < A) (b : 0 < ρ)
    (hσ : (Nat.card X:ℝ)⁻¹ ≤ σ) (rs : ρ ≤ σ) (room : track K (r+z) + j ≤ n) :
    fraction W j * ln (picture G (j+n)) - ln (picture (derivedAt W z) (j+n)) ≤
      forestCost X c t A * σ^j * (Nat.card X:ℝ)^(j+n) := by
  refine (retained_level T hd dt ch f j n z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hb := unitCost_nonneg X
  have p := cut_at_le hd room (c+1+t) hσ
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le rs j) (mul_nonneg a.le hb)
  have ps := b.trans_le rs
  have w := mul_nonneg hb (pow_pos ps j).le
  unfold forestCost
  linarith only [p,q,w]

theorem forest_scale (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (u : H ≤ G) (ch : Steps H r W)
    (cl : hull W ≤ W) (R : Kernel G N) (cover : G ⊓ level X (j+n) ≤ N)
    (a : 0 < A) (b : 0 < ρ) (f : Retains H K A ρ)
    (hσ : (Nat.card X:ℝ)⁻¹ ≤ σ) (rs : ρ ≤ σ)
    (room : track K (r+z)+j ≤ n) (hp : 0 < p)
    (price : p * (Nat.card X:ℝ)^(j+n) ≤ mass N G) (hC : 1 ≤ C)
    (near : |mass N (cutAt G W j) - fraction W j * mass N G| ≤
      C * σ^j * mass N G) :
    |mass N (derivedAt W z) - supportMass W * mass N G| ≤
      (C + 1 + 2 * forestCost X c t A / p) * (σ^j + tailAt W j) * mass N G := by
  have sg := b.trans_le rs
  have t0 := tailAt_nonneg W j
  let E := σ^j + tailAt W j
  have e0 : 0 ≤ E := by unfold E; positivity
  have sE : σ^j ≤ E := le_add_of_nonneg_right t0
  have tE : tailAt W j ≤ E := le_add_of_nonneg_left (by positivity)
  let M := forestCost X c t A
  obtain ⟨k1,k2,k0⟩ := forest_price X hd c t a
  have top : (supportMass W - fraction W j) * bits (letters X) ≤ M * E := by
    rw [mul_comm]
    exact mul_le_mul k2 tE t0 k0
  have cut : cutRate X c n ≤ M*E := by
    have q := cut_at_le hd (show 0+j ≤ n by omega) c hσ
    rw [add_zero] at q
    exact q.trans (mul_le_mul k1 sE (by positivity) k0)
  have d0 : 0 ≤ (Nat.card X:ℝ)^(j+n) := by positivity
  have low := (retained_shortfall T hd dt ch f a b hσ rs room).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sE k0) d0)
  refine (amount_between T hd R cover (ch.le.trans u) (derivedAt_le W cl z)
    top cut near low le_rfl).trans ?_
  have v := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (show (Nat.card X:ℝ)^(j+n) * p ≤ mass N G by rwa [mul_comm]))
    (show 0 ≤ 2 * forestCost X c t A * E by positivity)
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sE (zero_le_one.trans hC)) (mass_ge R le_rfl)
  have h := mul_le_mul_of_nonneg_right tE (mass_ge R le_rfl)
  unfold M
  rw [div_eq_mul_inv] at v ⊢
  change _ ≤ (C+1+2 * forestCost X c t A * p⁻¹) * E * mass N G
  unfold tailAt at h
  rw [← two_mul,← mul_assoc 2]
  refine (add_le_add (add_le_add w h) v).trans ?_
  exact le_of_eq (by ring)

end BranchCode
end

#print axioms BranchCode.tailAt_nonneg
#print axioms BranchCode.forest_price
#print axioms BranchCode.retained_shortfall
#print axioms BranchCode.forest_scale
