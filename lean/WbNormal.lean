import WbTree

/-! A finite subnormal chain preserves local branching below any vertex
moved by its bottom group. Neither the intermediate subgroups nor the
bottom one need to be closed for this algebraic step. -/
namespace WeakBranch
variable {G V : Type*} [Group G] [MulAction G V] {p : ℕ}

/-- A finite chain, read downwards. -/
inductive Subnormal : Subgroup G → Prop
  | top : Subnormal ⊤
  | step {H N : Subgroup G} (up : Subnormal H) (le : N ≤ H)
      (normal : ∀ g ∈ H, ∀ a ∈ N, g * a * g⁻¹ ∈ N) : Subnormal N

namespace Tree
variable (T : Tree p G V) {H N : Subgroup G} {x w y : V} {g b : G}

def BranchesBelow (H : Subgroup G) (x : V) : Prop :=
  ∀ w, T.below x w → ∃ b ∈ H, b ∈ T.rigid w ∧ ∃ y, T.below w y ∧ b • y ≠ y

theorem comm_mem (h : ∀ t ∈ H, ∀ a ∈ N, t * a * t⁻¹ ∈ N) (hg : g ∈ N) (hb : b ∈ H) :
    g * b * g⁻¹ * b⁻¹ ∈ N := by
  simpa only [mul_assoc] using N.mul_mem hg (h b hb _ (N.inv_mem hg))

/-- The commutator of a displacing element and a rigid element still
moves each point of the original subtree moved by that rigid element. -/
theorem comm_moves (hg : g • w ≠ w) (hb : b ∈ T.rigid w)
    (hy : T.below w y) (hm : b • y ≠ y) : (g * b * g⁻¹ * b⁻¹) • y ≠ y := by
  have he := T.rigid_outside (T.conjugate g hb)
    (T.apart_at (T.apart_symm (T.moved_apart hg)) (T.rigid_below ((T.rigid w).inv_mem hb) hy))
  rw [mul_smul, he]
  exact fun e => hm (inv_smul_eq_iff.mp e).symm

theorem normal_below (h : ∀ t ∈ H, ∀ a ∈ N, t * a * t⁻¹ ∈ N)
    (hh : T.BranchesBelow H x) (hg : g ∈ N) (hx : g • x ≠ x) : T.BranchesBelow N x := by
  intro w hw
  have hn : g • w ≠ w := fun e => hx (T.above_fixed hw e)
  obtain ⟨b, hb, rb, y, hy, my⟩ := hh w hw
  let a := g * b * g⁻¹ * b⁻¹
  have ha : a ∈ N := comm_mem h hg hb
  have ma : a • y ≠ y := T.comm_moves hn rb hy my
  have fa : a • w = w := by
    have he := T.rigid_outside (T.conjugate g rb)
      (T.apart_at (T.apart_symm (T.moved_apart hn)) (T.refl w))
    unfold a
    rw [mul_smul, T.rigid_fix ((T.rigid w).inv_mem rb), he]
  obtain ⟨c, hc, rc, z, hz, mz⟩ := hh y (T.trans hw hy)
  have hd : T.below w (a • y) := by simpa only [fa] using T.move a hy
  exact ⟨_, comm_mem h ha hc, (T.rigid w).mul_mem
    (T.rigid_le hd (T.conjugate a rc)) ((T.rigid w).inv_mem (T.rigid_le hy rc)),
    z, T.trans hy hz, T.comm_moves ma rc hz mz⟩

theorem subnormal_below (h : Subnormal N) (hg : g ∈ N) (hx : g • x ≠ x) :
    T.BranchesBelow N x := by
  induction h with
  | top =>
    intro w _
    obtain ⟨y, b, hy, hb, hm⟩ := T.split_at w
    exact ⟨b, Subgroup.mem_top _, hb, y, hy, hm⟩
  | step _ le h ih => exact T.normal_below h (ih (le hg)) hg hx

#print axioms comm_mem
#print axioms comm_moves
#print axioms normal_below
#print axioms subnormal_below

end Tree
end WeakBranch
