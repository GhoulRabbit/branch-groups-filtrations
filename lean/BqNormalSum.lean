import BqSlice
import BqSum
import BqInside
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable [Finite X] [Nonempty X] {b s : ℕ}

omit [Nonempty X] in
theorem parts_together (W : Sg X) (j m : ℕ) {a : ℝ}
    (h : ∀ v ∈ active W j, ∃ V ≤ picture W (j+m),
      a ≤ ln V ∧ ∀ g ∈ V, ∀ x, parent j x ≠ v → g x = x) :
    (Nat.card (active W j) : ℝ) * a ≤ ln (picture W (j+m)) := by
  letI := Fintype.ofFinite (Row X j)
  have z := sum_parts (picture W (j+m)) (parent j) (active W j).toFinset
    (a := a) (fun i hi => h i (by simpa using hi))
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card] at z
  exact z

theorem from_slots (T : System G K c) (u : H ≤ G) (w : W ≤ H) (h : Stable H W)
    (j b s : ℕ) :
    (Nat.card (active W j):ℝ) *
      ((Nat.card X:ℝ)^b * (width (picture K s) - loss (picture K s)) -
        err G H (j+(b+s)) * (1 + width (picture K s) / bits 2)) ≤
      ln (picture W (j+(b+s))) := by
  apply parts_together
  intro v hv
  refine ⟨_,takes_derived (K := K) (b := b) (s := s) h hv,?_,portion_off v⟩
  have sub := plant_roof (b := b) (s := s) T (active_mono w j hv)
  have q := loss_slice _ (plant_inj v) _ (local_err T u sub)
  rw [row_card,Nat.cast_pow] at q
  exact q

theorem drop_loss {P : Type} [Group P] (V : Subgroup P) :
    width V - loss V = ln ⁅V,V⁆ := by
  rw [loss,ab, width,sub_sub_cancel,← Subgroup.map_subtype_commutator V]
  exact (ln_inj V.subtype V.subtype_injective _).symm

end BranchCode
end

#print axioms BranchCode.parts_together
#print axioms BranchCode.from_slots
#print axioms BranchCode.drop_loss
