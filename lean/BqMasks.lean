import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Finset.Card
noncomputable section
open scoped Classical commutatorElement
open Group
namespace BranchCode

variable {I P : Type} [Group P]

/-- Switch x on only when the support a is present. -/
def gate (a : Finset I) (x : P) (s : Finset I) : P :=
  if a ⊆ s then x else 1

theorem gate_inv (a : Finset I) (x : P) : (gate a x)⁻¹ = gate a x⁻¹ := by
  funext s
  by_cases h : a ⊆ s <;> simp [gate,h]

theorem gate_comm (a b : Finset I) (x y : P) :
    ⁅gate a x,gate b y⁆ = gate (a ∪ b) ⁅x,y⁆ := by
  funext s
  by_cases h : a ⊆ s <;> by_cases g : b ⊆ s <;>
    simp [commutatorElement_def,gate,Finset.union_subset_iff,h,g]

def atoms (P : Type) [Group P] (t : Finset I) : Set (Finset I → P) :=
  {f | ∃ (a : Finset I) (x : P) (r : ℕ), t ⊆ a ∧ a.card ≤ 2^r ∧
     x ∈ (⊤ : Subgroup P).lowerCentralSeries r ∧ f = gate a x}

def gates (P : Type) [Group P] (t : Finset I) := Subgroup.closure (atoms P t)

variable {s t : Finset I} {f g : Finset I → P}

theorem atom_inv (hf : f ∈ atoms P s) : f⁻¹ ∈ atoms P s := by
  obtain ⟨a,x,r,h,e,b,rfl⟩ := hf
  exact ⟨a,x⁻¹,r,h,e,Subgroup.inv_mem _ b,gate_inv _ _⟩

theorem atom_comm (hf : f ∈ atoms P s) (hg : g ∈ atoms P t) :
    ⁅f,g⁆ ∈ atoms P t := by
  obtain ⟨a,x,r,_,e,b,rfl⟩ := hf
  obtain ⟨u,y,l,h,v,m,rfl⟩ := hg
  refine ⟨a ∪ u,⁅x,y⁆,max r l + 1,h.trans Finset.subset_union_right,?_,?_,gate_comm ..⟩
  · have e' := e.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left r l))
    have v' := v.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right r l))
    have := Finset.card_union_le a u
    rw [pow_succ]
    omega
  · rcases le_total r l with e|e
    · rw [max_eq_right e,← commutatorElement_inv]
      exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator m (Subgroup.mem_top x))
    · rw [max_eq_left e]
      exact Subgroup.commutator_mem_commutator b (Subgroup.mem_top y)

theorem atom_turn (hf : f ∈ atoms P s) (hg : g ∈ gates P t) :
    f*g*f⁻¹ ∈ gates P t := by
  let a := (MulAut.conj f).toMonoidHom
  have h : gates P t ≤ (gates P t).comap a := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    have b : ⁅f,y⁆ ∈ gates P t := Subgroup.subset_closure (atom_comm hf hy)
    have v := (gates P t).mul_mem b (Subgroup.subset_closure hy)
    change f*y*f⁻¹ ∈ gates P t
    simpa only [commutatorElement_def,inv_mul_cancel_right] using v
  exact h hg

theorem gate_turn (hf : f ∈ gates P s) (hg : g ∈ gates P t) :
    f*g*f⁻¹ ∈ gates P t := by
  have h : ∀ a ∈ gates P s, ∀ x ∈ gates P t, a*x*a⁻¹ ∈ gates P t ∧ a⁻¹*x*a ∈ gates P t := by
    intro a ha
    change a ∈ Subgroup.closure (atoms P s) at ha
    induction ha using Subgroup.closure_induction with
    | mem a h =>
      intro x hx
      exact ⟨atom_turn h hx,by simpa using atom_turn (atom_inv h) hx⟩
    | one => intro x hx;simpa using hx
    | mul a b _ _ ha hb =>
      intro x hx
      constructor
      · simpa only [mul_inv_rev,mul_assoc] using (ha _ (hb x hx).1).1
      · simpa only [mul_inv_rev,mul_assoc] using (hb _ (ha x hx).2).2
    | inv a _ ih =>
      intro x hx
      simpa only [inv_inv] using And.symm (ih x hx)
  exact (h f hf g hg).1

end BranchCode
end

#print axioms BranchCode.gate_inv
#print axioms BranchCode.gate_comm
#print axioms BranchCode.atom_inv
#print axioms BranchCode.atom_comm
#print axioms BranchCode.atom_turn
#print axioms BranchCode.gate_turn
