import BqForestCard
import BqChainDepth
import BqOpenSeries
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Finite X]

/-- The proportion of the level moved by W inside a selected forest. -/
def onForest (W : Sg X) (P : Set (Row X j)) : ℝ :=
  (Nat.card ↥(active W j ∩ P):ℝ)/(Nat.card X:ℝ)^j

/-- At depth j the projected action of H contains independent copies of K
except on a set of cylinders of exponentially small measure. -/
def Retains (H K : Sg X) (A ρ : ℝ) : Prop :=
  ∀ j : ℕ, ∃ P : Set (Row X j), PreservesRows H P ∧
    (∀ v ∈ P, K ≤ (reproduced H P).comap (putAt v.val)) ∧
    fraction H j - onForest H P ≤ A*ρ^j

theorem onForest_le (W : Sg X) (P : Set (Row X j)) : onForest W P ≤ fraction W j := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion
    (show active W j ∩ P ⊆ active W j from Set.inter_subset_left)) (Set.inclusion_injective _)

theorem omitted (W : Sg X) (P : Set (Row X j)) :
    fraction W j - onForest W P = (Nat.card ↥(active W j \ P):ℝ)/(Nat.card X:ℝ)^j := by
  have q : (active W j ∩ P) ∪ (active W j \ P) = active W j := by
    ext
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_diff]
    tauto
  have d : Disjoint (active W j ∩ P) (active W j \ P) :=
    Set.disjoint_left.mpr fun _ h e => e.2 h.2
  have h := Set.ncard_union_eq d
  rw [q] at h
  simp only [← Set.Nat.card_coe_set_eq] at h
  rw [fraction,onForest,← sub_div]
  congr 1
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast h.trans (add_comm _ _)

theorem loss_mono {P : Set (Row X j)} (u : W ≤ H) :
    fraction W j - onForest W P ≤ fraction H j - onForest H P := by
  rw [omitted,omitted]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion
    (show active W j \ P ⊆ active H j \ P from fun _ h => ⟨active_mono u _ h.1,h.2⟩))
    (Set.inclusion_injective _)

end BranchCode
end

#print axioms BranchCode.onForest_le
#print axioms BranchCode.omitted
#print axioms BranchCode.loss_mono
