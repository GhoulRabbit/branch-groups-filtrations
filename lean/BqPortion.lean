import BqTriangle
noncomputable section
open scoped Classical
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode
variable {M I : Type} [Group M]

theorem rel_pos [Finite M] (U V : Subgroup M) : U.relindex V ≠ 0 := by
  unfold Subgroup.relindex
  exact Subgroup.index_ne_zero_of_finite

theorem ln_rel [Finite M] (U V : Subgroup M) :
    bits (U.relindex V) = ln V - ln (U ⊓ V) := by
  have h := Subgroup.relindex_inf_mul_relindex ⊥ U V
  rw [bot_inf_eq,Subgroup.relindex_bot_left,Subgroup.relindex_bot_left] at h
  unfold ln
  rw [← h,bits_times Nat.card_pos.ne' (rel_pos U V)]
  ring

theorem ln_pair [Finite M] {U V R : Subgroup M}
    (h : U ≤ R) (k : V ≤ R) : ln U + ln V ≤ ln (U ⊓ V) + ln R := by
  have h1 : U.relindex V ≠ 0 := rel_pos U V
  have q := bits_mono h1 (Subgroup.relindex_le_of_le_right k
    (show U.relindex R ≠ 0 from rel_pos U R))
  rw [ln_rel,ln_rel,inf_of_le_left h] at q
  linarith


def part (D : Subgroup (Equiv.Perm I)) (s : Finset I) : Subgroup (Equiv.Perm I) where
  carrier := {g | g ∈ D ∧ ∀ i ∉ s, g i = i}
  one_mem' := ⟨D.one_mem,fun _ _ => rfl⟩
  mul_mem' := by
    intro g h a b
    exact ⟨D.mul_mem a.1 b.1,fun i hi => by rw [Equiv.Perm.mul_apply,b.2 i hi,a.2 i hi]⟩
  inv_mem' := by
    intro g a
    exact ⟨D.inv_mem a.1,fun i hi => Equiv.Perm.inv_eq_iff_eq.mpr (a.2 i hi).symm⟩

theorem part_le (D : Subgroup (Equiv.Perm I)) {s t : Finset I} (u : s ⊆ t) :
    part D s ≤ part D t :=
  fun _ hx => ⟨hx.1,fun i hi => hx.2 i (fun h => hi (u h))⟩

theorem part_empty (D : Subgroup (Equiv.Perm I)) : part D ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro a ha
  apply Subgroup.mem_bot.mpr
  exact Equiv.ext (fun i => ha.2 i (Finset.not_mem_empty _))

theorem part_inter (D : Subgroup (Equiv.Perm I)) (s t : Finset I) :
    part D (s ∩ t) = part D s ⊓ part D t := by
  apply le_antisymm (le_inf (part_le _ Finset.inter_subset_left)
    (part_le _ Finset.inter_subset_right))
  intro a ha
  refine ⟨ha.1.1,fun i h => ?_⟩
  by_cases u : i ∈ s
  · exact ha.2.2 i (fun v => h (Finset.mem_inter.mpr ⟨u,v⟩))
  · exact ha.1.2 i u

variable [Fintype I]

theorem part_rotate (D : Subgroup (Equiv.Perm I)) (s : Finset I) {g : Equiv.Perm I}
    (hg : g ∈ D) : ln (part D s) ≤ ln (part D (s.map g.toEmbedding)) := by
  let f : part D s → part D (s.map g.toEmbedding) := fun a =>
    ⟨g*a.val*g⁻¹,D.mul_mem (D.mul_mem hg a.property.1) (D.inv_mem hg),by
      intro i hi
      have u : g⁻¹ i ∉ s := fun h => hi (Finset.mem_map.mpr
        ⟨_,h,g.apply_symm_apply _⟩)
      rw [Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,a.property.2 _ u,
        Equiv.Perm.apply_inv_self]⟩
  have inj : Function.Injective f := by
    intro a b e
    have x : g*a.val*g⁻¹ = g*b.val*g⁻¹ := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel (mul_right_cancel x))
  exact bits_mono Nat.card_pos.ne' (Nat.card_le_card_of_injective f inj)

end BranchCode
end

#print axioms BranchCode.rel_pos
#print axioms BranchCode.ln_rel
#print axioms BranchCode.ln_pair
#print axioms BranchCode.part_le
#print axioms BranchCode.part_empty
#print axioms BranchCode.part_inter
#print axioms BranchCode.part_rotate
