import BqEstimate
import BqMovedCut
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable [Finite X] [Nonempty X]

omit [Nonempty X] in
theorem cut_size (T : System G K c) (H : Sg X) (j b s : ℕ) :
    (Nat.card (active H j) : ℝ) * ((Nat.card X:ℝ)^b * ln (picture K s)) ≤
      ln (picture (cutAt G H j) (j+(b+s))) := by
  letI := Fintype.ofFinite (Row X j)
  have h : ∀ i ∈ (active H j).toFinset, ∃ V ≤ picture (cutAt G H j) (j+(b+s)),
      (Nat.card X:ℝ)^b * ln (picture K s) ≤ ln V ∧
        ∀ g ∈ V, ∀ x, parent j x ≠ i → g x = x := by
    intro v hv
    have a : v ∈ active H j := by simpa using hv
    refine ⟨(plant (K := K) (s := s) (b := b) v).range,?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      exact ⟨_,cut_in T H j v a _ (layer_in (fun i => pre (f i))
        fun i => T.localize _ (pre_data (f i)).1),rfl⟩
    · rw [ln_region _ (plant_inj v),row_card,Nat.cast_pow,ln_full]
      exact le_rfl
    · rintro _ ⟨f,rfl⟩ x hx
      obtain ⟨y,u,rfl⟩ := split x
      rw [parent_join] at hx
      exact panel_off (Ne.symm hx) _ _
  have z := sum_parts _ _ _ h
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card] at z
  exact z

theorem cut_lower (T : System G K c) (hd : 2 ≤ Nat.card X) (H : Sg X)
    (j s : ℕ) :
    fraction H j * ln (picture G (j+s)) - ln (picture (cutAt G H j) (j+s)) ≤
      cutRate X c s * (Nat.card X:ℝ)^(j+s) := by
  have z := block_cost T hd j s
  have p := cut_size T H j 0 s
  rw [pow_zero,one_mul,zero_add] at p
  have e : 0 ≤ fraction H j := by unfold fraction; positivity
  have a := mul_le_mul_of_nonneg_left z e
  rw [mul_add,← mul_assoc] at a
  have l := scale_move H j 0
  rw [pow_zero,mul_one,add_zero] at l
  rw [l] at a
  rw [← cap_shift]
  have u := bits_nonneg (letters_pos X).ne'
  have w : 0 ≤ (Nat.card X:ℝ)^(j+c) * bits (letters X) := by positivity
  linarith only [a,p,mul_le_mul_of_nonneg_right (fraction_le H j) w]

end BranchCode
end

#print axioms BranchCode.cut_size
#print axioms BranchCode.cut_lower
