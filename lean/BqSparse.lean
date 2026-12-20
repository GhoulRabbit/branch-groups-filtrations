import BqErase
noncomputable section
open scoped Classical
open Group
namespace BranchCode

variable {I P : Type} [Group P]

variable {s t : Finset I} {f g : Finset I → P}

theorem single_gate (x : P) (i : I) : gate {i} x ∈ gates P ∅ := by
  exact Subgroup.subset_closure ⟨{i},x,0,Finset.empty_subset _,by simp,Subgroup.mem_top x,rfl⟩

theorem constant_gate (x : P) : (fun _ : Finset I => x) ∈ gates P ∅ := by
  exact Subgroup.subset_closure ⟨∅,x,0,Finset.empty_subset _,by simp,
    Subgroup.mem_top x,by funext u;simp [gate]⟩

theorem many_off [IsNilpotent P] (h : 2 ^ nilpotencyClass P < t.card)
    (hf : f ∈ gates P t) : f = 1 := by
  have a : gates P t ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u,x,l,s,b,c,rfl⟩
    have q : nilpotencyClass P ≤ l := by
      by_contra! e
      exact (not_le.mpr h) ((Finset.card_le_card s).trans
        (b.trans (Nat.pow_le_pow_right (by decide : 0 < 2) e.le)))
    rw [lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr q,Subgroup.mem_bot] at c
    change gate u x ∈ (⊥ : Subgroup (Finset I → P))
    rw [Subgroup.mem_bot,c]
    funext v
    simp [gate]
  exact Subgroup.mem_bot.mp (a hf)

theorem sparse [IsNilpotent P] (hf : f ∈ gates P ∅) (hs : f s ≠ 1) :
    ∃ t ⊆ s, t.card ≤ 2 ^ nilpotencyClass P ∧ f t ≠ 1 := by
  have h : ∃ n : ℕ, ∃ t ⊆ s, t.card = n ∧ f t ≠ 1 := ⟨_,s,by exact fun _ z => z,rfl,hs⟩
  obtain ⟨t,sub,ct,ht⟩ := Nat.find_spec h
  refine ⟨t,sub,?_,ht⟩
  by_contra! e
  have off : ∀ i ∈ t, dropOne i (restrictTo t f) = 1 := by
    intro i hi
    funext u
    change f (u.erase i ∩ t) = 1
    by_contra p
    have a : u.erase i ∩ t ⊆ t.erase i := by
      intro j hj
      obtain ⟨v,k⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp v).1,k⟩
    have b := Nat.find_min' h ⟨_,Finset.inter_subset_right.trans sub,rfl,p⟩
    have := (Finset.card_le_card a).trans_lt (Finset.card_erase_lt_of_mem hi)
    exact (Nat.not_le.mpr this) (ct.symm ▸ b)
  have err := congrFun (many_off e (enlarge (gate_restrict hf t) off)) t
  exact ht (by simpa [restrictTo] using err)

theorem detect [Finite P] {p : ℕ} [Fact (Nat.Prime p)] (a : IsPGroup p P)
    (hf : f ∈ gates P ∅)
    (clear : ∀ u ⊆ s, u.card ≤ 2 ^ @nilpotencyClass P _ a.isNilpotent → f u = 1) :
    f s = 1 := by
  letI := a.isNilpotent
  by_contra h
  obtain ⟨u,e,b,v⟩ := sparse hf h
  exact v (clear u e b)

end BranchCode
end

#print axioms BranchCode.single_gate
#print axioms BranchCode.constant_gate
#print axioms BranchCode.many_off
#print axioms BranchCode.sparse
#print axioms BranchCode.detect
