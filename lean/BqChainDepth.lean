import BqChainScale
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X] {A ρ σ p C : ℝ} {a z l L : ℕ} {N : Sg X}

theorem near_at_height (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {v : Row X l} {x : Aut X} (hx : x ∈ K) (move : act x v.val ≠ v.val)
    (R : Kernel G N) (q : Detected N k) (lk : l ≤ k)
    (en : (l+1)*a ≤ k) (sf : factor (Nat.card X) l ≤ σ) :
    |mass N (cutAt G W a) - fraction W a * mass N G| ≤
      coeff (Nat.card X) l c t (unitCost X) * σ^a * mass N G := by
  have e : a+l*a ≤ k := by rw [add_mul,one_mul] at en;omega
  have g := cut_cost T hd dt hx move W R q lk e
  dsimp only at g
  have b := coeff_one hd l c t (unitCost_nonneg X)
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (factor_pos hd (moved_length move)).le sf a)
    (zero_le_one.trans b)) (mass_ge R le_rfl)
  unfold unitCost at *
  rw [abs_le]
  constructor <;> linarith only [le,g.1,g.2]

omit [Finite X] [Nonempty X] in
theorem chain_room (h : t+2 ≤ s) (big : s*a ≤ k) (bound : r ≤ a) :
    ∃ n, k+1+t = a+n ∧ r*t+a ≤ n ∧ a+(r*t+a) ≤ (t+2)*a := by
  have m := (Nat.mul_le_mul_right a h).trans big
  have b := Nat.mul_le_mul_right t bound
  rw [add_mul,mul_comm t a] at m
  rw [add_mul t 2 a,mul_comm t a]
  exact ⟨k+1+t-a,by omega,by omega,by omega⟩

theorem depth_chain (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (F : ℕ → ℕ) (derived : ∀ n, System G (derivedAt K n) (c+F n*t))
    (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ (s : ℕ) (σ D : ℝ), 0 < s ∧ 0 < σ ∧ σ < 1 ∧ 1 ≤ D ∧
    ∀ ⦃H W : Sg X⦄, H ≤ G → hull W ≤ W → FastDefect G H A ρ →
      FastSupport W A ρ → ∀ r : ℕ, Steps H r W →
      ∀ (k : ℕ) (N : Sg X), Kernel G N → Detected N k →
      ∀ z : ℕ, F (r+z) ≤ height s k →
      |mass N (derivedAt W z) - supportMass W * mass N G| ≤
        D * σ^(height s k) * mass N G := by
  obtain ⟨l,v,x,hx,move⟩ := T.mover hd
  obtain ⟨p,hp,j,hj⟩ := depth_price T hd t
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
  obtain ⟨L,hL⟩ := attenuate hd hr hρ pos t
  let s := L+t+l+j+2
  have hs : 0 < s := by dsimp [s];omega
  let C := coeff (Nat.card X) l c t (unitCost X)
  let D := C + A + 2 * rowCoeff X c A / p
  have hC : 1 ≤ C := coeff_one hd _ _ _ (unitCost_nonneg X)
  have hD : 1 ≤ D := hC.trans ((le_add_of_nonneg_right hA.le).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num)
      (rowCoeff_le X c hA).2.2) hp.le)))
  refine ⟨s,σ,D,hs,pos,high,hD,?_⟩
  intro H W u cl rich fast r ch k N R q z bound
  by_cases hk : 2*s ≤ k
  · obtain ⟨i,o,eq,hi,_⟩ := height_plan hs hk
    have ka : s * height s k ≤ k := by rw [mul_add,mul_one] at hi;omega
    have ts : t+2 ≤ s := by dsimp [s];omega
    have ls : l+1 ≤ s := by dsimp [s];omega
    have js : j ≤ s := by dsimp [s];omega
    have lk : l ≤ k := by omega
    have price := hj k (by omega) N R q
    have cover := sandwich T R q dt
    have near := near_at_height (W:=W) T hd dt hx move R q lk
      ((Nat.mul_le_mul_right _ ls).trans ka) sf
    obtain ⟨n,e,hizen,is⟩ := chain_room ts ka bound
    rw [e] at price cover
    have ml : L ≤ s := by dsimp [s];omega
    have nl := (Nat.mul_le_mul_right _ ml).trans ka
    exact at_scale T hd (derived (r+z)) u ch cl R cover hA hr rich fast sig rs hizen
      (hL _ _ _ (by omega) is) hp price near
  · have e : height s k = 0 := by rw [height,Nat.div_eq_of_lt (by omega)]
    rw [e,pow_zero,mul_one]
    have w := (derivedAt_le W cl z).trans (ch.le.trans u)
    exact (crude_between R w (support_limits W).1 (support_limits W).2).trans
      (le_mul_of_one_le_left (mass_ge R le_rfl) hD)

end BranchCode
end

#print axioms BranchCode.near_at_height
#print axioms BranchCode.chain_room
#print axioms BranchCode.depth_chain
