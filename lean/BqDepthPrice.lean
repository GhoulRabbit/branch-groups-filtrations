import BqSaturated
import BqCutSize
import BqPush
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

open Filter Topology
variable [Finite X] [Nonempty X] {N : Sg X}

theorem depth_price (T : System G K c) (hd : 2 ≤ Nat.card X) (t : ℕ) :
    ∃ p : ℝ, 0 < p ∧ ∃ l : ℕ, ∀ k ≥ l, ∀ N : Sg X, Kernel G N → Detected N k →
      p * (Nat.card X:ℝ)^(k+1+t) ≤ mass N G := by
  obtain ⟨l,u,b,hb,move⟩ := T.mover hd
  have d : 0 < (Nat.card X:ℝ) := by exact_mod_cast Nat.card_pos
  refine ⟨slope (Nat.card X) l / (Nat.card X:ℝ)^(1+t),
    div_pos (slope_pos hd _) (by positivity),l,?_⟩
  intro k hk N R h
  rw [add_assoc,pow_add _ k (1+t),mul_comm ((Nat.card X:ℝ)^k),← mul_assoc,
    div_mul_cancel₀ _ (pow_pos d _).ne']
  exact lower_growth T R hd hb move hk h

theorem roof_gap (T : System G K c) (hd : 2 ≤ Nat.card X)
    {δ : ℝ} (x : (supportMass H - fraction H j) * bits (letters X) ≤ δ)
    (e : cutRate X c n ≤ δ) :
    fraction H (j+n) * ln (picture G (j+n)) - ln (picture (cutAt G H j) (j+n)) ≤
      2 * δ * (Nat.card X:ℝ)^(j+n) := by
  have a := cut_lower T hd H j n
  have u := row_cost hd G (j+n)
  have z := sub_nonneg.mpr (fraction_cap H j)
  have d := pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.card X)) (j+n)
  linarith only [a,mul_le_mul_of_nonneg_right e d,
    mul_le_mul_of_nonneg_right x d,mul_le_mul_of_nonneg_left u z,
    mul_le_mul_of_nonneg_right (fraction_cap H (j+n)) (ln_pos (picture G (j+n)))]

theorem price_comparison (T : System G K c) (hd : 2 ≤ Nat.card X)
    (u : H ≤ G) (R : Kernel G N) (cN : G ⊓ level X (j+n) ≤ N)
    {p ε : ℝ} (he : 0 < ε) (q : p * (Nat.card X:ℝ)^(j+n) ≤ mass N G)
    (x : (supportMass H - fraction H j) * bits (letters X) ≤ ε*p)
    (e : cutRate X c n ≤ ε*p) :
    mass N (cutAt G H j) - err G H (j+n) ≤ mass N H ∧
    mass N H ≤ mass N (cutAt G H j) + 2*ε*mass N G := by
  have d := dual_push T R cN u (cut_le G H j) (cut_dom G H (Nat.le_add_right j n))
  refine ⟨d.1, d.2.trans (add_le_add_right ((roof_gap T hd x e).trans ?_) _)⟩
  linarith only [mul_le_mul_of_nonneg_left q he.le]

end BranchCode
end

#print axioms BranchCode.depth_price
#print axioms BranchCode.roof_gap
#print axioms BranchCode.price_comparison
