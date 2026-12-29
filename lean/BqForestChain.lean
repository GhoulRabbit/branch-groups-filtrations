import BqForest
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable {P S : Set (Row X j)} {v : Row X j}

theorem stable_comm {x y : Aut X} (st : Stable H W) (hx : x ∈ W) (hy : y ∈ H) :
    ⁅x,y⁆ ∈ W := by
  rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc y]
  exact W.mul_mem hx (st hy (W.inv_mem hx))

theorem reproduced_step (st : Stable H W) (keep : PreservesRows W P)
    (move : v ∈ active W j) (a : K ≤ (reproduced H P).comap (putAt v.val)) :
    ⁅K,K⁆ ≤ (reproduced W P).comap (putAt v.val) := by
  obtain ⟨x,hx,e⟩ := move
  apply Subgroup.commutator_le.mpr
  intro u hu w hw
  obtain ⟨y,hy,ay⟩ := a hu
  obtain ⟨f,hf,af⟩ := a hw
  have b : RestrictsAs P x x := ⟨keep x hx,fun _ _ _ => rfl⟩
  have q := (b.comm ay.inv).comm af
  change RestrictsAs P ⁅⁅x,(place v.val u)⁻¹⁆,place v.val w⁆ _ at q
  rw [strike e] at q
  exact ⟨_,stable_comm st (stable_comm st hx (H.inv_mem hy)) hf,q⟩

theorem Steps.forest (ch : Steps H r W) (keep : PreservesRows H P)
    (move : v ∈ active W j) (a : K ≤ (reproduced H P).comap (putAt v.val)) :
    tower r K ≤ (reproduced W P).comap (putAt v.val) := by
  induction ch with
  | base => exact a
  | @next V U r ch sub st ih =>
    exact reproduced_step st (fun x h => keep x (ch.le (sub h))) move
      (ih (active_mono sub j move))

theorem reproduced_series (a : K ≤ reproduced W P) (z : ℕ) :
    tower z K ≤ reproduced (tower z W) P := by
  induction z with
  | zero => exact a
  | succ z ih => exact (Subgroup.commutator_mono ih ih).trans reproduced_derived

/-- An independent copy in the projected action remains available after
r normal inclusions and z derived steps at a cost of r+z derived steps on K. -/
theorem Steps.retained (ch : Steps H r W) (keep : PreservesRows H P)
    (move : v ∈ active W j) (a : K ≤ (reproduced H P).comap (putAt v.val)) (z : ℕ) :
    tower (r+z) K ≤ (reproduced (tower z W) P).comap (putAt v.val) := by
  rw [tower_add,← Subgroup.map_le_iff_le_comap,tower_map]
  exact reproduced_series (Subgroup.map_le_iff_le_comap.mpr (ch.forest keep move a)) _

end BranchCode
end

#print axioms BranchCode.stable_comm
#print axioms BranchCode.reproduced_step
#print axioms BranchCode.Steps.forest
#print axioms BranchCode.reproduced_series
#print axioms BranchCode.Steps.retained
