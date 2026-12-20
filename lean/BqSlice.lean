import BqActive
noncomputable section
open scoped Classical
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode
variable {I M P : Type} [Group M] [Group P] [Finite P] [Finite I]

theorem ln_inj {M' : Type} [Group M'] (f : M →* M') (hi : Function.Injective f)
    (U : Subgroup M) : ln (U.map f) = ln U := by
  unfold ln
  rw [Nat.card_congr (U.equivMapOfInjective f hi).toEquiv.symm]

theorem ln_full (P : Type) [Group P] : width P = bits (Nat.card P) := by
  simp [width,ln]

theorem ln_pi (P I : Type) [Group P] [Finite P] [Finite I] :
    width (I → P) = (Nat.card I:ℝ) * width P := by
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite I
  rw [ln_full,ln_full,Nat.card_eq_fintype_card,Fintype.card_fun,bits_pow,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem ln_region (f : (I → P) →* M) (hi : Function.Injective f) :
    ln f.range = (Nat.card I:ℝ) * width P := by
  rw [MonoidHom.range_eq_map,ln_inj f hi]
  exact ln_pi P I

theorem bits_two : 0 < bits 2 := Real.log_pos (by norm_num)

theorem loss_slice (f : (I → P) →* M) (hi : Function.Injective f)
    (U : Subgroup M) {δ : ℝ} (hd : ln f.range - ln (f.range ⊓ U) ≤ δ) :
    Nat.card I * (width P - loss P) - δ * (1 + width P / bits 2) ≤
      ln ⁅f.range ⊓ U,f.range ⊓ U⁆ := by
  letI := Fintype.ofFinite I
  let V := U.comap f
  have e : V.map f = f.range ⊓ U := by
    rw [Subgroup.map_comap_eq]
  have q : ln V = ln (f.range ⊓ U) := (ln_inj f hi V).symm.trans (congrArg ln e)
  have p : ln ⁅V,V⁆ = ln ⁅f.range ⊓ U,f.range ⊓ U⁆ := by
    rw [← ln_inj f hi,Subgroup.map_commutator,e]
  have a := triangle (fun i : I => Pi.evalMonoidHom (fun _ : I => P) i) Finset.univ V
    (fun x _ h => funext fun i => h i (Finset.mem_univ _))
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,ab,q,p] at a
  rw [ln_region f hi] at hd
  have b : 0 ≤ width P := ln_pos _
  apply le_of_mul_le_mul_right _ bits_two
  rw [sub_mul, mul_assoc δ,add_mul,div_mul_cancel₀ _ bits_two.ne']
  linarith only [a,mul_le_mul_of_nonneg_right hd b,mul_le_mul_of_nonneg_right hd bits_two.le]

end BranchCode
end

#print axioms BranchCode.ln_inj
#print axioms BranchCode.ln_full
#print axioms BranchCode.ln_pi
#print axioms BranchCode.ln_region
#print axioms BranchCode.bits_two
#print axioms BranchCode.loss_slice
