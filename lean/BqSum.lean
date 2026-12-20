import BqActive
noncomputable section
open scoped Classical
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode
variable {I P : Type} [Finite P]

theorem sum_parts (D : Subgroup (Equiv.Perm P)) (ρ : P → I)
    (S : Finset I) {a : ℝ} (h : ∀ i ∈ S, ∃ V ≤ D,
      a ≤ ln V ∧ ∀ g ∈ V, ∀ x, ρ x ≠ i → g x = x) :
    S.card * a ≤ ln D := by
  letI := Fintype.ofFinite P
  let B := fun t : Finset I => Finset.univ.filter fun x => ρ x ∈ t
  suffices S.card * a ≤ ln (part D (B S)) from this.trans (ln_mono fun _ e => e.1)
  induction S using Finset.induction_on with
  | empty => simp only [Finset.card_empty,Nat.cast_zero,zero_mul]; exact ln_pos _
  | @insert i s hi ih =>
    obtain ⟨V,hv,u,v⟩ := h i (Finset.mem_insert_self _ _)
    have y := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have p : part D (B s) ≤ part D (B (insert i s)) := by
      apply part_le
      intro x hx
      simp only [B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert] at hx ⊢
      exact Or.inr hx
    have q : V ≤ part D (B (insert i s)) := by
      refine fun g hg => ⟨hv hg,fun x hx => v g hg x ?_⟩
      intro e
      exact hx (by simp [B,e])
    have b : (part D (B s)) ⊓ V = ⊥ := by
      apply eq_bot_iff.mpr
      intro g hg
      apply Subgroup.mem_bot.mpr
      apply Equiv.ext
      intro x
      by_cases hx : ρ x = i
      · exact hg.1.2 x (by simp [B,hx,hi])
      · exact v _ hg.2 x hx
    have z := ln_pair p q
    rw [b] at z
    have zz : ln (⊥ : Subgroup (Equiv.Perm P)) = 0 := by simp [ln,bits]
    rw [zz] at z
    rw [Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    linarith only [y,u,z]

end BranchCode
end

#print axioms BranchCode.sum_parts
