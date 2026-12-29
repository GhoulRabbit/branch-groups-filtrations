import BqChainSaving
import BqDerivedStop
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Finite X] [Nonempty X] {A ρ : ℝ}

/-- If the branching subgroup has a nonsoluble finite image, the powers
of its derived series can all use the same level. -/
theorem fixed_branch_depth (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (no : ¬ Descends K) :
    ∃ b : ℕ, ∀ z, System G (derivedAt K z) b := by
  unfold Descends at no
  push Not at no
  obtain ⟨m,h⟩ := no
  refine ⟨m+t,fun z => ?_⟩
  have R : Kernel G K := ⟨T.sub,T.stable,c,T.deep⟩
  have d := at_track T hd dt R z
  have w : track K z < m := lt_of_not_ge (mt (exact_depth d m).mpr (h z))
  exact { derived_depth T dt z with
    deep := (inf_le_inf_left G (level_le (show track K z+1+t ≤ m+t by omega))).trans (sandwich T (series_kernel T dt R z) d dt) }

theorem unlimited_chains (T : System G K c) (hd : 2 ≤ Nat.card X)
    {i : ℕ} (f : Fin i → K) (gen : Generates f) (no : ¬ Descends K)
    (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ C η : ℝ, 1 ≤ C ∧ 0 < η ∧ η < 1 ∧
    ∀ ⦃H W : Sg X⦄, H ≤ G → hull W ≤ W → FastDefect G H A ρ →
      FastSupport W A ρ → ∀ r : ℕ, Steps H r W →
      ∀ N : Sg X, Kernel G N → ∀ z : ℕ,
      |mass N (derivedAt W z) - supportMass W * mass N G| ≤
        C * mass N G ^ (1-η) := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  obtain ⟨b,all⟩ := fixed_branch_depth T hd dt no
  have init : System G K b := all 0
  have full (n : ℕ) : System G (derivedAt K n) (b+0*t) := by simpa using all n
  obtain ⟨s,σ,D,hs,pos,high,hD,w⟩ := depth_chain init hd dt (fun _ => 0) full hA hr hρ
  let U := (Nat.card X:ℝ)^(t+1)*bits (letters X)
  have hu : 0 ≤ U := mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne')
  obtain ⟨F,η,hF,he,el,g⟩ := rate_choice hd hs pos high hu
  refine ⟨D*F,η,one_le_mul_of_one_le_of_one_le hD hF,he,el,?_⟩
  intro H W u cl rich fast r ch N R z
  obtain ⟨k,q⟩ := R.detected T hd
  have up := upper_growth T R hd dt q
  refine (w u cl rich fast r ch k N R q z (Nat.zero_le _)).trans ?_
  rw [mul_assoc,mul_assoc D F]
  exact mul_le_mul_of_nonneg_left (g k _ (mass_ge R le_rfl) up) (zero_le_one.trans hD)

end BranchCode
end

#print axioms BranchCode.fixed_branch_depth
#print axioms BranchCode.unlimited_chains
