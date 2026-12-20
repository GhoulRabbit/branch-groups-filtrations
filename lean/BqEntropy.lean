import BqPortion
noncomputable section
open scoped Classical
namespace BranchCode

variable {I : Type} [Fintype I] {D H : Subgroup (Equiv.Perm I)}

def defect (D : Subgroup (Equiv.Perm I)) (s : Finset I) : ℝ :=
  Fintype.card I * ln (part D s) - s.card * ln D

theorem supermodular (D : Subgroup (Equiv.Perm I)) (s t : Finset I) :
    defect D s + defect D t ≤ defect D (s ∩ t) + defect D (s ∪ t) := by
  have q := ln_pair (part_le D (show s ⊆ s ∪ t from Finset.subset_union_left))
    (part_le D Finset.subset_union_right)
  have e : ((s ∪ t).card : ℝ) + (s ∩ t).card = (s.card : ℝ) + t.card := by
    exact_mod_cast Finset.card_union_add_card_inter s t
  have a : (((s ∪ t).card : ℝ) + (s ∩ t).card) * ln D = ((s.card : ℝ) + t.card) * ln D := by rw [e]
  unfold defect
  rw [part_inter]
  linarith only [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α := ℝ) (Fintype.card I)),
    a]

/-- The largest maximizer of the defect of a transitive permutation group
is the full set. Its defect is zero. -/
theorem transitive_bound (action : ∀ x y : I, ∃ g ∈ D, g x = y) (u : Finset I) :
    defect D u ≤ 0 := by
  obtain ⟨a,_,ma⟩ := Finset.exists_max_image Finset.univ (defect D)
    (Finset.univ_nonempty)
  let T := Finset.univ.filter fun s => defect D s = defect D a
  have ne : T.Nonempty := ⟨a,by simp [T]⟩
  obtain ⟨s,hs,mc⟩ := Finset.exists_max_image T Finset.card ne
  have e := (Finset.mem_filter.mp hs).2
  have high (b) : defect D b ≤ defect D s := e.symm ▸ ma b (Finset.mem_univ _)
  apply le_trans (high u)
  by_cases h : s.Nonempty
  · obtain ⟨x,hx⟩ := h
    have univ : s = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro y
      obtain ⟨g,hg,rfl⟩ := action x y
      let t := s.map g.toEmbedding
      have gt : defect D s ≤ defect D t := by
        unfold defect t
        rw [Finset.card_map]
        exact sub_le_sub (mul_le_mul_of_nonneg_left (part_rotate D s hg) (Nat.cast_nonneg _)) le_rfl
      have good : s ∪ t ∈ T := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        linarith only [e,gt,supermodular D s t,high (s ∩ t),high (s ∪ t)]
      have j := Finset.eq_of_subset_of_card_le Finset.subset_union_left (mc _ good)
      have z : g x ∈ t := Finset.mem_map.mpr ⟨_,hx,rfl⟩
      exact j.symm ▸ Finset.mem_union_right s z
    have pu : part D Finset.univ = D := le_antisymm (fun _ b => b.1)
      (fun _ b => ⟨b,by simp⟩)
    simp [univ,defect,pu]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h,defect,part_empty,ln,
      PatternCharacters.RegularTree.Branch.bits]

theorem moved_bound (action : ∀ x y : I, ∃ g ∈ D, g x = y)
    (sub : H ≤ D) (s : Finset I) (supp : ∀ g ∈ H, ∀ i ∉ s, g i = i) :
    Fintype.card I * ln H ≤ s.card * ln D :=
  le_trans (mul_le_mul_of_nonneg_left
    (ln_mono (show H ≤ part D s from fun g h => ⟨sub h,supp g h⟩))
      (Nat.cast_nonneg _)) (sub_nonpos.mp (transitive_bound action s))

end BranchCode
end

#print axioms BranchCode.supermodular
#print axioms BranchCode.transitive_bound
#print axioms BranchCode.moved_bound
