import BqLogs
noncomputable section
open scoped Classical
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {M P I : Type} [Group M] [Group P]

def ln (V : Subgroup M) : ℝ := bits (Nat.card V)
def ab (V : Subgroup M) : ℝ := ln V - ln ⁅V,V⁆

theorem ln_mono [Finite M] {U V : Subgroup M} (h : U ≤ V) : ln U ≤ ln V :=
  bits_mono Nat.card_pos.ne' (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h))

theorem ln_pos [Finite M] (V : Subgroup M) : 0 ≤ ln V := bits_nonneg Nat.card_pos.ne'

theorem ab_pos [Finite M] (V : Subgroup M) : 0 ≤ ab V := by
  apply sub_nonneg.mpr
  apply ln_mono
  rw [← Subgroup.map_subtype_commutator]
  exact Subgroup.map_subtype_le _

theorem ln_cut [Finite M] [Finite P] (f : M →* P) (V : Subgroup M) :
    ln V = ln (f.ker ⊓ V) + ln (V.map f) := by
  have h := Subgroup.relindex_inf_mul_relindex ⊥ f.ker V
  rw [bot_inf_eq,Subgroup.relindex_bot_left,Subgroup.relindex_bot_left,
    Subgroup.relindex_ker] at h
  unfold ln
  rw [← h,bits_times Nat.card_pos.ne' Nat.card_pos.ne']

theorem ab_cut [Finite M] [Finite P] (f : M →* P) (V : Subgroup M) :
    ab V ≤ ab (f.ker ⊓ V) + ab (V.map f) := by
  let U := f.ker ⊓ V
  have h : ⁅U,U⁆ ≤ f.ker ⊓ ⁅V,V⁆ := by
    refine le_inf (le_trans ?_ (show U ≤ f.ker from inf_le_left))
      (Subgroup.commutator_mono inf_le_right inf_le_right)
    rw [← Subgroup.map_subtype_commutator]
    exact Subgroup.map_subtype_le _
  have w := ln_cut f ⁅V,V⁆
  rw [Subgroup.map_commutator] at w
  unfold ab
  change ln V - ln ⁅V,V⁆ ≤ ln U - ln ⁅U,U⁆ + _
  have p : ln V = ln U + ln (V.map f) := ln_cut f V
  linarith only [ln_mono h,w,p]

def width (P : Type) [Group P] := ln (⊤ : Subgroup P)
def loss (P : Type) [Group P] := ab (⊤ : Subgroup P)

theorem gap [Finite P] {V : Subgroup P} (h : V ≠ ⊤) :
    bits 2 ≤ width P - ln V := by
  have hh : V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have n : V.index ≠ 1 := mt Subgroup.index_eq_one.mp h
  have e := bits_times (show Nat.card V ≠ 0 from Nat.card_pos.ne') hh
  rw [V.card_mul_index] at e
  have a : width P = bits (Nat.card P) := by simp [width,ln]
  unfold ln
  rw [a,e,add_sub_cancel_left]
  exact bits_mono (by decide) (by omega)

theorem ab_one [Finite P] (V : Subgroup P) :
    ab V * bits 2 ≤ loss P * bits 2 + (width P - ln V) * width P := by
  by_cases h : V = ⊤
  · simp [h,loss,width]
  have t : 0 ≤ bits 2 := bits_nonneg (by decide)
  have q : ab V ≤ width P := (sub_le_self _ (ln_pos _)).trans (ln_mono le_top)
  have u : 0 ≤ loss P := ab_pos _
  have v : 0 ≤ width P := ln_pos _
  nlinarith only [mul_le_mul_of_nonneg_right q t,
    mul_le_mul_of_nonneg_right (gap h) v,mul_nonneg u t]

/-- Logarithmic derived loss from a separating family of homomorphisms.
The successive coordinate images are taken after killing the previous coordinates. -/
theorem triangle [Finite M] [Finite P] (π : I → M →* P) (s : Finset I)
    (V : Subgroup M) (sep : ∀ x ∈ V, (∀ i ∈ s, π i x = 1) → x = 1) :
    ab V * bits 2 ≤ s.card * loss P * bits 2 +
      (s.card * width P - ln V) * width P := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    have e : V = ⊥ := eq_bot_iff.mpr (fun x hx =>
      Subgroup.mem_bot.mpr (sep x hx (by simp)))
    simp [e,ab,ln,bits]
  | @insert i s hi ih =>
    have b : 0 ≤ bits 2 := bits_nonneg (by decide)
    have f := mul_le_mul_of_nonneg_right (ab_cut (π i) V) b
    have p := ih ((π i).ker ⊓ V) (by
      intro x hx q
      exact sep x hx.2 (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|u
        · exact hx.1
        · exact q _ u))
    rw [Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    rw [ln_cut (π i) V]
    linarith only [p,f,ab_one (V.map (π i))]

end BranchCode
end

#print axioms BranchCode.ln_mono
#print axioms BranchCode.ln_pos
#print axioms BranchCode.ab_pos
#print axioms BranchCode.ln_cut
#print axioms BranchCode.ab_cut
#print axioms BranchCode.gap
#print axioms BranchCode.ab_one
#print axioms BranchCode.triangle
