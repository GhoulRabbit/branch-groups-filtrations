import BqChainRows
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable {P : Set (Row X j)} {x y f g : Aut X}

/-- The chosen forest is invariant on level j. -/
def PreservesRows (H : Sg X) (P : Set (Row X j)) : Prop :=
  ∀ x ∈ H, ∀ v, atRow x v ∈ P ↔ v ∈ P

/-- The second automorphism realizes the action of the first on all the
retained subtrees. Off this forest no agreement is required. -/
structure RestrictsAs (P : Set (Row X j)) (x y : Aut X) : Prop where
  keeps : ∀ v, atRow y v ∈ P ↔ v ∈ P
  agrees : ∀ v ∈ P, ∀ u : List X, act x (v.val ++ u) = act y (v.val ++ u)

theorem RestrictsAs.mul (a : RestrictsAs P x y) (b : RestrictsAs P f g) :
    RestrictsAs P (x*f) (y*g) where
  keeps v := (a.keeps _).trans (b.keeps v)
  agrees v hv u := by
    rw [act_mul,act_mul,b.agrees v hv,below_act g]
    exact a.agrees (atRow g v) ((b.keeps v).2 hv) _

theorem RestrictsAs.inv (a : RestrictsAs P x y) : RestrictsAs P x⁻¹ y⁻¹ := by
  have p (v : Row X j) : atRow y⁻¹ v ∈ P ↔ v ∈ P := by
    have h := (a.keeps (atRow y⁻¹ v)).symm
    rwa [← at_mul,mul_inv_cancel,at_one] at h
  refine ⟨p,?_⟩
  intro v hv u
  have h : act x (act y⁻¹ (v.val ++ u)) = act y (act y⁻¹ (v.val ++ u)) := by
    rw [below_act y⁻¹]
    exact a.agrees (atRow y⁻¹ v) ((p v).2 hv) _
  rw [← act_mul y,mul_inv_cancel,act_one] at h
  rw [act_inv,Equiv.Perm.inv_eq_iff_eq]
  exact h.symm

theorem RestrictsAs.comm (a : RestrictsAs P x y) (b : RestrictsAs P f g) :
    RestrictsAs P ⁅x,f⁆ ⁅y,g⁆ := by
  rw [commutatorElement_def,commutatorElement_def]
  exact ((a.mul b).mul a.inv).mul b.inv

def reproduced (H : Sg X) (P : Set (Row X j)) : Sg X where
  carrier := {x | ∃ y ∈ H, RestrictsAs P x y}
  one_mem' := ⟨1,H.one_mem,fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
    exact ⟨_,H.mul_mem ha hb,ea.mul eb⟩
  inv_mem' := by
    rintro _ ⟨a,ha,ea⟩
    exact ⟨_,H.inv_mem ha,ea.inv⟩

theorem reproduced_mono (e : H ≤ V) : reproduced H P ≤ reproduced V P := by
  rintro _ ⟨a,ha,q⟩
  exact ⟨a,e ha,q⟩

theorem reproduced_derived : ⁅reproduced H P,reproduced H P⁆ ≤ reproduced ⁅H,H⁆ P := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨a,ha,ea⟩ _ ⟨b,hb,eb⟩
  exact ⟨_,Subgroup.commutator_mem_commutator ha hb,ea.comm eb⟩

end BranchCode
end

#print axioms BranchCode.RestrictsAs.mul
#print axioms BranchCode.RestrictsAs.inv
#print axioms BranchCode.RestrictsAs.comm
#print axioms BranchCode.reproduced_mono
#print axioms BranchCode.reproduced_derived
