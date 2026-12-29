import WbObserve

/-! Residual finite p-quotients and convergence of the marking. -/
namespace WeakBranch
open MulAction
universe v
variable {G I : Type*} {V : Type v} [Group G] [MulAction G V] {p : ℕ}
variable [TopologicalSpace G]

/-- Continuous maps to discrete finite p-groups separate points. -/
def ResidualP (p : ℕ) (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∀ g h : H, g ≠ h → ∃ (P : Type v) (_ : Group P) (_ : Finite P), IsPGroup p P ∧
    ∃ f : H →* P, OpenFibres f ∧ f g ≠ f h

/-- Neighbourhood form of convergence to 1 along the cofinite filter. -/
def NullAtOne (a : I → G) : Prop :=
  ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ s : Finset I, ∀ i ∉ s, a i ∈ U

namespace Tree
variable (T : Tree p G V) (closed : ∀ y w : V, IsClosed {g : G | g • y = w})
include T closed

theorem orbit_open (x : V) : OpenFibres (toPermHom G (orbit G x)) := by
  intro g
  have : Finite (orbit G x) := T.finite x
  have e : {h : G | toPermHom G (orbit G x) h = toPermHom G (orbit G x) g} =
      ⋂ t : orbit G x, {h : G | h • t.val = g • t.val} := by
    ext h
    rw [Set.mem_iInter]
    constructor
    · intro he t
      exact congrArg (fun a : Equiv.Perm (orbit G x) => (a t).val) he
    · intro he
      exact Equiv.ext fun t => Subtype.ext (he t)
  rw [e]
  exact isOpen_iInter_of_finite fun _ => T.point_open closed _ g

variable [FaithfulSMul G V]

theorem residual (H : Subgroup G) : ResidualP.{v} p H := by
  intro g h hne
  obtain ⟨x, hx⟩ : ∃ x : V, g.val • x ≠ h.val • x := by
    by_contra! e
    exact hne (Subtype.ext (eq_of_smul_eq_smul e))
  let π := toPermHom G (orbit G x)
  let f := π.rangeRestrict.comp H.subtype
  have : Finite (orbit G x) := T.finite x
  have hp : IsPGroup p π.range := by
    intro b
    obtain ⟨a, rfl⟩ := π.rangeRestrict_surjective b
    obtain ⟨k, hk⟩ := T.period a x
    refine ⟨k, ?_⟩
    rw [← map_pow]
    apply Subtype.ext
    change π (a ^ (p^k)) = 1
    apply Equiv.ext
    intro t
    apply Subtype.ext
    change (a ^ (p^k)) • t.val = t.val
    obtain ⟨b, hb⟩ := t.property
    rw [← hb]
    exact hk _
  refine ⟨π.range, inferInstance, inferInstance, hp, f, ?_, ?_⟩
  · intro z
    have e : {b : H | f b = f z} = Subtype.val ⁻¹' {b : G | π b = π z.val} := by
      ext b
      exact Subtype.ext_iff
    rw [e]
    exact (T.orbit_open closed _ _).preimage continuous_subtypeVal
  · intro he
    let x' : orbit G x := ⟨x, mem_orbit_self _⟩
    exact hx (congrArg (fun a : π.range => (a.val x').val) he)

omit T in
theorem null_at_one [CompactSpace G] {a : I → G} (ha : PointNull V a) :
    NullAtOne a := by
  classical
  intro U ho hu
  let F (x : V) := {g : G | g • x = x}
  have empty : (Uᶜ ∩ ⋂ x, F x) = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _ )
    rintro g ⟨hn, h⟩
    have e : g = (1 : G) := eq_of_smul_eq_smul fun x : V => by
      rw [one_smul]
      exact Set.mem_iInter.mp h x
    exact (hn (e.symm ▸ hu)).elim
  obtain ⟨s, hs⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed F
    (fun x => closed x x) (Set.disjoint_iff_inter_eq_empty.mpr empty)
  unfold PointNull at ha
  choose r hr using ha
  refine ⟨s.biUnion r, ?_⟩
  intro i hi
  apply Classical.byContradiction
  intro h
  have e : a i ∈ Uᶜ ∩ ⋂ x ∈ s, F x :=
    ⟨h, Set.mem_iInter₂.mpr fun x hx => hr x i fun h' =>
      hi (Finset.mem_biUnion.mpr ⟨x, hx, h'⟩)⟩
  exact Set.disjoint_left.mp hs e.1 e.2

#print axioms orbit_open
#print axioms residual
#print axioms null_at_one

end Tree
end WeakBranch
