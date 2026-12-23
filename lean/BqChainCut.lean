import BqChainRows
import BqSubnormal
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable {N : Sg X} {z : ℕ}

theorem derivedAt_le (W : Sg X) (cl : hull W ≤ W) (z : ℕ) :
    derivedAt W z ≤ W := by
  induction z with
  | zero => exact le_rfl
  | succ z ih =>
    rw [derivedAt]
    exact (hull_mono ((der_le _).trans ih)).trans cl

variable [Finite X] [Nonempty X]

theorem support_limits (W : Sg X) : 0 ≤ supportMass W ∧ supportMass W ≤ 1 := by
  refine ⟨le_trans ?_ (fraction_cap W 0),ciSup_le (fraction_le W)⟩
  unfold fraction
  positivity

/-- A comparison with the original moved set even after taking derived groups. -/
theorem amount_between (T : System G K c) (hd : 2 ≤ Nat.card X)
    (R : Kernel G N) (cover : G ⊓ level X (j+n) ≤ N) (u : W ≤ G) (v : V ≤ W)
    {a e f : ℝ}
    (top : (supportMass W - fraction W j) * bits (letters X) ≤ a)
    (cut : cutRate X c n ≤ a)
    (near : |mass N (cutAt G W j) - fraction W j * mass N G| ≤ e)
    (low : fraction W j * ln (picture G (j+n)) - ln (picture V (j+n)) ≤
      f * (Nat.card X:ℝ)^(j+n))
    (af : a ≤ f) :
    |mass N V - supportMass W * mass N G| ≤
      e + (supportMass W - fraction W j) * mass N G +
        (a + f) * (Nat.card X:ℝ)^(j+n) := by
  have d := dual_push T R cover u (cut_le G W j) (cut_dom G W (Nat.le_add_right j n))
  have p := pushes R cover u (v.trans u)
  rw [inf_of_le_left (picture_mono v _)] at p
  have tt := sub_nonneg.mpr (fraction_cap W j)
  have tv := mul_le_mul_of_nonneg_left (row_cost hd G (j+n)) tt
  rw [mul_comm ((Nat.card X:ℝ)^(j+n)),← mul_assoc] at tv
  have dn : 0 ≤ (Nat.card X:ℝ)^(j+n) := by positivity
  have under := mul_le_mul_of_nonneg_right (fraction_cap W (j+n))
    (ln_pos (picture G (j+n)))
  have atop := mul_le_mul_of_nonneg_right top dn
  have q := roof_gap T hd top cut
  rw [abs_le] at near ⊢
  unfold err at d
  constructor
  · linarith only [near.1,d.1,p,low,under,tv,atop]
  · linarith only [near.2,d.2,q,mass_le R v u,mul_le_mul_of_nonneg_right af dn,
      mul_nonneg tt (mass_ge R le_rfl)]

/- Trivial bound, also valid when the quotient has order one. -/
omit [Nonempty X] in
theorem crude_between (R : Kernel G N) (h : V ≤ G) {a : ℝ} (ha : 0 ≤ a) (aa : a ≤ 1) :
    |mass N V - a * mass N G| ≤ mass N G := by
  have z := mass_ge R le_rfl
  rw [abs_le]
  constructor
  · linarith only [mass_ge R h,mul_le_mul_of_nonneg_right aa z]
  · linarith only [mass_le R h le_rfl,mul_nonneg ha z]

end BranchCode
end

#print axioms BranchCode.derivedAt_le
#print axioms BranchCode.support_limits
#print axioms BranchCode.amount_between
#print axioms BranchCode.crude_between
