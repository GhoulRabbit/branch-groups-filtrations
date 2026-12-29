import BqHit
import BqBlock
noncomputable section
open scoped commutatorElement
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

theorem normal_step (h : Stable H W) {y z : Equiv.Perm (Row X m)}
    (a : y ∈ picture W m) (e : z ∈ picture H m) : ⁅y,z⁆ ∈ picture W m := by
  obtain ⟨a,ha,rfl⟩ := a
  obtain ⟨b,hb,rfl⟩ := e
  rw [← map_commutatorElement]
  refine ⟨_,?_,rfl⟩
  rw [commutatorElement_def,mul_assoc,mul_assoc,← mul_assoc b]
  exact W.mul_mem ha (h hb (W.inv_mem ha))

variable [Finite X] {b s : ℕ}

def portion (K H : Sg X) (v : Row X j) (b s : ℕ) :=
  (plant (K := K) (s := s) (b := b) v).range ⊓ picture H (j+(b+s))

theorem takes_derived (h : Stable H W) {v : Row X j} (a : v ∈ active W j) :
    ⁅portion K H v b s,portion K H v b s⁆ ≤ picture W (j+(b+s)) := by
  obtain ⟨w,hw,moved⟩ := a
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have z : onRow X (j+(b+s)) w ∈ picture W (j+(b+s)) := ⟨_,hw,rfl⟩
  have d := normal_step h (normal_step h z
    ((picture H _).inv_mem hx.2)) hy.2
  obtain ⟨f,rfl⟩ := hx.1
  obtain ⟨g,rfl⟩ := hy.1
  let p := onRow X (j+(b+s))
  change ⁅⁅p w,(p (planted v f))⁻¹⁆,p (planted v g)⁆ ∈ _ at d
  rw [← map_inv,← map_commutatorElement,← map_commutatorElement,planted,planted,
    strike moved,place_commutator,map_commutatorElement] at d
  exact d

theorem portion_off (v : Row X j) (x : Equiv.Perm (Row X (j+(b+s))))
    (hx : x ∈ ⁅portion K H v b s,portion K H v b s⁆)
    (u : Row X (j+(b+s))) (e : parent j u ≠ v) : x u = u := by
  have h : ⁅portion K H v b s,portion K H v b s⁆ ≤ portion K H v b s := by
    rw [← Subgroup.map_subtype_commutator]
    exact Subgroup.map_subtype_le _
  obtain ⟨f,rfl⟩ := (h hx).1
  obtain ⟨z,hz⟩ := parent_eq u
  calc
    panel v f u = panel v f (join (parent j u) z) := congrArg _ hz
    _ = join (parent j u) z := panel_off (Ne.symm e) f z
    _ = u := hz.symm

end BranchCode
end

#print axioms BranchCode.normal_step
#print axioms BranchCode.takes_derived
#print axioms BranchCode.portion_off
