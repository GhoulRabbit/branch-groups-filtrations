import BqChainBudget
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X] {A ρ : ℝ}

/-- The chain and the derived depth may both depend on the open normal kernel.
Only the deficit at the top and the support tail at the bottom enter the hypotheses. -/
def ChainEstimate (G : Sg X) (A ρ C η γ : ℝ) : Prop :=
  ∀ ⦃H W : Sg X⦄, H ≤ G → hull W ≤ W → FastDefect G H A ρ →
    FastSupport W A ρ → ∀ r : ℕ, Steps H r W →
    ∀ N : Sg X, Kernel G N →
    ∀ z : ℕ, ((r+z:ℕ):ℝ) ≤ γ * Real.log (mass N G) →
    |mass N (derivedAt W z) - supportMass W * mass N G| ≤
      C * mass N G ^ (1-η)

theorem chain_saving_at (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ C η γ : ℝ, 1 ≤ C ∧ 0 < η ∧ η < 1 ∧ 0 < γ ∧ ChainEstimate G A ρ C η γ := by
  obtain ⟨s,σ,D,hs,pos,high,hD,f⟩ := depth_chain T hd dt id (derived_depth T dt) hA hr hρ
  let U := (Nat.card X:ℝ)^(t+1)*bits (letters X)
  have hu : 0 ≤ U := mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne')
  obtain ⟨F,η,hF,he,el,g⟩ := rate_choice hd hs pos high hu
  obtain ⟨γ,hg,b⟩ := length_budget hd hs hu
  refine ⟨D*F,η,γ,one_le_mul_of_one_le_of_one_le hD hF,he,el,hg,?_⟩
  intro H W u cl rich fast r ch N R z bound
  obtain ⟨k,q⟩ := R.detected T hd
  have p := mass_ge R le_rfl
  have up := upper_growth T R hd dt q
  have bn := b k (r+z) _ p up bound
  refine (f u cl rich fast r ch k N R q z bn).trans ?_
  rw [mul_assoc,mul_assoc D F]
  exact mul_le_mul_of_nonneg_left (g k _ p up) (zero_le_one.trans hD)

theorem chain_saving (T : System G K c) (hd : 2 ≤ Nat.card X)
    {i : ℕ} (f : Fin i → K) (gen : Generates f)
    (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ C η γ : ℝ, 1 ≤ C ∧ 0 < η ∧ η < 1 ∧ 0 < γ ∧ ChainEstimate G A ρ C η γ := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  exact chain_saving_at T hd dt hA hr hρ

end BranchCode
end

#print axioms BranchCode.chain_saving_at
#print axioms BranchCode.chain_saving
