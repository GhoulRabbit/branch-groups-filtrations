import BqMasks
noncomputable section
open scoped Classical
open Group
namespace BranchCode

variable {I P : Type} [Group P]

variable {s t : Finset I} {f g : Finset I → P} {i : I}

def restrictTo (s : Finset I) (f : Finset I → P) :=
  fun u => f (u ∩ s)

def dropOne (i : I) (f : Finset I → P) :=
  fun u : Finset I => f (u.erase i)

theorem gate_restrict (hf : f ∈ gates P t) (s : Finset I) :
    restrictTo s f ∈ gates P t := by
  change f ∈ Subgroup.closure (atoms P t) at hf
  induction hf using Subgroup.closure_induction with
  | mem w h =>
    obtain ⟨a,x,r,sub,b,c,rfl⟩ := h
    by_cases e : a ⊆ s
    · have z : restrictTo s (gate a x) = gate a x := by
        funext u
        simp [restrictTo,gate,Finset.subset_inter_iff,e]
      rw [z]
      exact Subgroup.subset_closure ⟨a,x,r,sub,b,c,rfl⟩
    · have z : restrictTo s (gate a x) = 1 := by
        funext u
        simp [restrictTo,gate,Finset.subset_inter_iff,e]
      rw [z]
      exact (gates P t).one_mem
  | one => exact (gates P t).one_mem
  | mul _ _ _ _ hx hy => exact (gates P t).mul_mem hx hy
  | inv _ _ hx => exact (gates P t).inv_mem hx

theorem drop_gate {a : Finset I} (x : P) (i : I) :
    dropOne i (gate a x) = if i ∈ a then 1 else gate a x := by
  split_ifs with h
  · funext s
    have v : ¬ a ⊆ s.erase i := fun z => (Finset.mem_erase.mp (z h)).1 rfl
    simp [dropOne,gate,v]
  · funext s
    have v : a ⊆ s.erase i ↔ a ⊆ s := by
      refine ⟨fun v => v.trans (Finset.erase_subset ..),fun u j hj =>
        Finset.mem_erase.mpr ⟨?_,u hj⟩⟩
      exact fun e => h (e ▸ hj)
    simp [dropOne,gate,v]

theorem drop_closed (hf : f ∈ gates P t) (i : I) : dropOne i f ∈ gates P t := by
  change f ∈ Subgroup.closure (atoms P t) at hf
  induction hf using Subgroup.closure_induction with
  | mem w h =>
    obtain ⟨a,x,r,sub,b,c,rfl⟩ := h
    rw [drop_gate]
    split_ifs
    · exact (gates P t).one_mem
    · exact Subgroup.subset_closure ⟨a,x,r,sub,b,c,rfl⟩
  | one => exact (gates P t).one_mem
  | mul _ _ _ _ hx hy => exact (gates P t).mul_mem hx hy
  | inv _ _ hx => exact (gates P t).inv_mem hx

theorem drop_difference (hf : f ∈ gates P t) (i : I) :
    f * (dropOne i f)⁻¹ ∈ gates P (insert i t) := by
  let J := gates P (insert i t)
  change f ∈ Subgroup.closure (atoms P t) at hf
  induction hf using Subgroup.closure_induction with
  | mem w h =>
    obtain ⟨a,x,r,sub,b,c,rfl⟩ := h
    rw [drop_gate]
    split_ifs with h
    · rw [inv_one,mul_one]
      exact Subgroup.subset_closure ⟨a,x,r,Finset.insert_subset h sub,b,c,rfl⟩
    · rw [mul_inv_cancel]
      exact J.one_mem
  | one => simp only [show dropOne i (1 : Finset I → P) = 1 from rfl,inv_one,mul_one];exact J.one_mem
  | mul x y hx _ dx dy =>
    have p := gate_turn (show x ∈ gates P t from hx) dy
    have a : dropOne i (x*y) = dropOne i x * dropOne i y := rfl
    rw [a,show x*y*(dropOne i x * dropOne i y)⁻¹ =
        (x*(y*(dropOne i y)⁻¹)*x⁻¹) * (x*(dropOne i x)⁻¹) by group]
    exact J.mul_mem p dx
  | inv x hx dx =>
    have p := gate_turn ((gates P t).inv_mem hx) (J.inv_mem dx)
    rw [show dropOne i x⁻¹ = (dropOne i x)⁻¹ from rfl,
      show x⁻¹*(dropOne i x)⁻¹⁻¹ = x⁻¹*(x*(dropOne i x)⁻¹)⁻¹*x⁻¹⁻¹ by group]
    exact p

theorem enlarge (hf : f ∈ gates P ∅)
    (off : ∀ i ∈ t, dropOne i f = 1) : f ∈ gates P t := by
  induction t using Finset.induction_on with
  | empty => exact hf
  | @insert i t _ ih =>
    have h := drop_difference (ih (fun j hj => off j (Finset.mem_insert_of_mem hj))) i
    rwa [off i (Finset.mem_insert_self ..),inv_one,mul_one] at h

end BranchCode
end

#print axioms BranchCode.gate_restrict
#print axioms BranchCode.drop_gate
#print axioms BranchCode.drop_closed
#print axioms BranchCode.drop_difference
#print axioms BranchCode.enlarge
