import BqForestRate
import BqRemainingDepth
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Finite X] [Nonempty X] {A ρ σ D : ℝ} {s a : ℕ}

/-- A geometric profile in the number of derived steps still available.
The exponent and the support observation depth are both the integer quotient
of the remaining length by s. No decay assumption on the bottom support. -/
def Remaining (G K : Sg X) (A ρ : ℝ) (s : ℕ) (σ D : ℝ) : Prop :=
  ∀ ⦃H W : Sg X⦄, H ≤ G → hull W ≤ W → Retains H K A ρ →
    ∀ r : ℕ, Steps H r W → ∀ N : Sg X, Kernel G N →
    ∃ L : ℕ, FirstKill G N L ∧
    (∀ ⦃P : Type⦄ [Group P] (φ : G →* P), Realizes N φ → ExactLength P L) ∧
    ∀ z : ℕ, let j := (L-(r+z))/s
             |mass N (derivedAt W z) - supportMass W * mass N G| ≤
               D * (σ^j + tailAt W j) * mass N G

theorem remaining_at (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (root : tower a (picture G 1) ≤ ⊥)
    (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ (s : ℕ) (σ D : ℝ), 0 < s ∧ 0 < σ ∧ σ < 1 ∧ 1 ≤ D ∧ Remaining G K A ρ s σ D := by
  obtain ⟨l,v,x,hx,move⟩ := T.mover hd
  obtain ⟨p,hp,h,price⟩ := depth_price T hd t
  let f := factor (Nat.card X) l
  let σ := max ρ f
  have ff := factor_range hd (moved_length move)
  have rs : ρ ≤ σ := le_max_left _ _
  have sf : f ≤ σ := le_max_right _ _
  have pos := hr.trans_le rs
  have high : σ < 1 := max_lt hρ ff.2
  have sig : (Nat.card X:ℝ)⁻¹ ≤ σ := by
    rw [← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) (real_base hd)).trans (ff.1.trans sf)
  let m := l+h+2
  let s := (c+m+1+t)*a+1
  have hs : 0 < s := Nat.succ_pos _
  let C := coeff (Nat.card X) l c t (unitCost X)
  let D := C + 1 + 2 * forestCost X c t A / p
  have hC : 1 ≤ C := coeff_one hd _ _ _ (unitCost_nonneg X)
  have hD : 1 ≤ D := hC.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
      (forest_price X hd c t hA).2.2) hp.le)))
  refine ⟨s,σ,D,hs,pos,high,hD,?_⟩
  intro H W u cl kept r ch N R
  obtain ⟨L,dL⟩ := exists_kill T root (all_kernel G) R
  refine ⟨L,dL,fun _ _ _ e => first_length le_rfl T.complete R e dL,?_⟩
  intro z
  let j := (L-(r+z))/s
  by_cases b : j=0
  · have w := (derivedAt_le W cl z).trans (ch.le.trans u)
    have d : 1 ≤ D * (σ^j + tailAt W j) := by
      rw [b,pow_zero]
      exact one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right (tailAt_nonneg W 0))
    exact (crude_between R w (support_limits W).1 (support_limits W).2).trans
      (le_mul_of_one_le_left (mass_ge R le_rfl) d)
  have hj := Nat.pos_of_ne_zero b
  obtain ⟨k,q⟩ := R.detected T hd
  have budget : s*j ≤ L-(r+z) := Nat.mul_div_le _ _
  have room := room_before_end T hd dt root R q dL
    (remaining_room (m:=m) hj rfl budget)
  have mj : m ≤ m*j := Nat.le_mul_of_pos_right _ hj
  have lj : (l+1)*j ≤ m*j := Nat.mul_le_mul_right _ (by unfold m;omega)
  have jj : 2*j ≤ m*j := Nat.mul_le_mul_right _ (by unfold m;omega)
  have mk : m ≤ k := by omega
  have hk : h ≤ k := le_trans (show h ≤ m by unfold m;omega) mk
  have lk : l ≤ k := le_trans (show l ≤ m by unfold m;omega) mk
  have near := near_at_height (W:=W) T hd dt hx move R q lk
    (show (l+1)*j ≤ k by omega) sf
  have pay := price k hk N R q
  have cover := sandwich T R q dt
  obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le (show j ≤ k+1+t by omega)
  rw [e] at pay cover
  exact forest_scale T hd dt u ch cl R cover hA hr kept sig rs
    (z:=z) (by omega) hp pay hC near

theorem remaining_length {p : ℕ} [Fact (Nat.Prime p)]
    (T : System G K c) (hd : 2 ≤ Nat.card X) {l : ℕ} (f : Fin l → K) (gen : Generates f)
    (root : IsPGroup p (picture G 1)) (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ (s : ℕ) (σ D : ℝ), 0 < s ∧ 0 < σ ∧ σ < 1 ∧ 1 ≤ D ∧ Remaining G K A ρ s σ D := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  obtain ⟨a,ha⟩ := roots_prime root
  exact remaining_at T hd dt ha hA hr hρ

end BranchCode
end

#print axioms BranchCode.remaining_at
#print axioms BranchCode.remaining_length
