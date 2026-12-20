import BqDepthPrice
import BqApprox
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

open Filter Topology
variable [Finite X] [Nonempty X]

theorem uniform_depth (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (u : H ≤ G) {ε : ℝ} (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N : Sg X, Kernel G N → Detected N k →
      mass N H ≤ (supportMass H + ε) * mass N G ∧
      (supportMass H - ε) * mass N G - err G H (k+1+t) ≤ mass N H := by
  obtain ⟨p,hp,l,lp⟩ := depth_price T hd t
  have ep : 0 < ε/3 := by positivity
  have hd' := mul_pos ep hp
  obtain ⟨j,hj,qj⟩ := ((sup_gap H (bits (letters X)) hd').and (sup_gap H 1 ep)).exists
  rw [mul_one] at qj
  obtain ⟨r,hr⟩ := eventually_atTop.1 (cut_small hd c hd')
  obtain ⟨m,hm⟩ := cut_precise T hd dt H j ep
  refine ⟨l+j+r+m,?_⟩
  intro k hk N R q
  have a := hm k (by omega) N R q
  have ck := sandwich T R q dt
  have price := lp k (by omega) N R q
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show j ≤ k+1+t by omega)
  rw [e] at ck price ⊢
  have f := price_comparison T hd u R ck ep price hj (hr n (by omega))
  have h := mass_ge R le_rfl
  constructor
  · linarith only [f.2,a.2,mul_le_mul_of_nonneg_right (fraction_cap H j) h]
  · linarith only [f.1,a.1,mul_le_mul_of_nonneg_right qj h,mul_nonneg he.le h]

theorem uniform_depth_sat (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (u : H ≤ G) (z : Saturated G H) {ε : ℝ} (he : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N : Sg X, Kernel G N → Detected N k →
      (supportMass H - ε) * mass N G ≤ mass N H ∧
      mass N H ≤ (supportMass H + ε) * mass N G := by
  obtain ⟨p,hp,l,lp⟩ := depth_price T hd t
  have ep : 0 < ε/2 := by positivity
  obtain ⟨m,hm⟩ := eventually_atTop.1 (z _ (mul_pos ep hp))
  obtain ⟨r,hr⟩ := uniform_depth T hd dt u ep
  refine ⟨l+m+r,?_⟩
  intro k hk N R q
  have h := mass_ge R le_rfl
  have f := hr k (by omega) N R q
  constructor
  · linarith only [f.2,hm (k+1+t) (by omega),
      mul_le_mul_of_nonneg_left (lp k (by omega) N R q) ep.le]
  · linarith only [f.1,mul_nonneg he.le h]

end BranchCode
end

#print axioms BranchCode.uniform_depth
#print axioms BranchCode.uniform_depth_sat
