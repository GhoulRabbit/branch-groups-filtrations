import BqBlock
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

def cutAt (G H : Sg X) (j : ℕ) : Sg X where
  carrier := {x | x ∈ G ∧ ∀ v : Row X j, v ∉ active H j →
    ∀ u, act x (v.val ++ u) = v.val ++ u}
  one_mem' := ⟨G.one_mem,fun _ _ _ => rfl⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨G.mul_mem ha.1 hb.1,fun v e u => ?_⟩
    rw [act_mul,hb.2 _ e,ha.2 _ e]
  inv_mem' := by
    intro a ha
    refine ⟨G.inv_mem ha.1,fun v e u => ?_⟩
    rw [act_inv,Equiv.Perm.inv_eq_iff_eq,ha.2 _ e]

theorem cut_le (G H : Sg X) (j : ℕ) : cutAt G H j ≤ G := fun _ e => e.1

theorem cut_out (G H : Sg X) (j : ℕ) : Supports (active H j) (cutAt G H j) :=
  fun _ e => e.2

theorem cut_in (T : System G K c) (H : Sg X) (j : ℕ) :
    Includes (active H j) K (cutAt G H j) := by
  intro v hv a ha
  exact ⟨T.sub (T.localize _ ha),fun u hu w =>
    place_off _ ((apart_row (show v ≠ u from fun e => hu (e ▸ hv))).below w)⟩

theorem cut_dom [Finite X] (G H : Sg X) {m : ℕ} (u : j ≤ m) :
    picture (cutAt G H j) m ≤ roof G H m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le u
  rintro _ ⟨x,hx,rfl⟩
  rw [roof_iff]
  refine ⟨⟨_,hx.1,rfl⟩,?_⟩
  intro v hv
  obtain ⟨w,r,rfl⟩ := split v
  exact Subtype.ext (hx.2 w (fun e => hv (active_join e r)) r.val)

end BranchCode
end

#print axioms BranchCode.cut_le
#print axioms BranchCode.cut_out
#print axioms BranchCode.cut_in
#print axioms BranchCode.cut_dom
