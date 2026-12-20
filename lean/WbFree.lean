import WbGraph

/-! The local free subgroup theorem. The test group may have arbitrary
cardinality. Its finite quotients and the vertex set may live in different
universes. The basis is finite or converges to the identity. -/
namespace WeakBranch
universe v t u
variable {G I : Type*} {V : Type v} [Group G] {p : ℕ}
variable [TopologicalSpace G] [IsTopologicalGroup G]

def FreeBasis (p : ℕ) (a : I → G) : Prop :=
  IsClosed (generated a : Set G) ∧ ResidualP.{v} p (generated a) ∧
    NullAtOne (generator a) ∧
    ∀ (Q : Type u) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
      [CompactSpace Q] [T2Space Q], ResidualP.{t} p Q →
      ∀ b : I → Q, NullAtOne b →
        ∃! f : generated a →* Q, Continuous f ∧ ∀ i, f (generator a i) = b i

theorem null_generator {a : I → G} (h : NullAtOne a) : NullAtOne (generator a) := by
  intro U ho h1
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp ho
  exact h W hw h1

omit [IsTopologicalGroup G] in
theorem null_finite [Finite I] (a : I → G) : NullAtOne a := by
  letI := Fintype.ofFinite I
  exact fun _ _ _ => ⟨Finset.univ, fun i hi => (hi (Finset.mem_univ i)).elim⟩

namespace Tree
variable [MulAction G V] (T : Tree p G V)
variable (closed : ∀ y w : V, IsClosed {g : G | g • y = w})
include closed

omit [IsTopologicalGroup G] in
theorem rigid_closed (x : V) : IsClosed (T.rigid x : Set G) := by
  have e : (T.rigid x : Set G) = ⋂ y, ⋂ (_ : ¬T.below x y), {g : G | g • y = y} := by
    ext g
    rw [Set.mem_iInter₂]
    rfl
  rw [e]
  exact isClosed_iInter (fun y => isClosed_iInter (fun _ => closed y y))

variable [Fact p.Prime] [CompactSpace G] [T2Space G] [FaithfulSMul G V]

/-- Each rigid subgroup contains a closed free pro-p subgroup with the given
finite or countably infinite basis, with continuous extensions to all
compact Hausdorff pro-p targets. -/
theorem free_basis (I : Type*) [Countable I] (x : V) :
    ∃ a : I → G, generated a ≤ T.rigid x ∧ FreeBasis.{v,t,u} p a := by
  obtain ⟨a, ha, hn, h⟩ := universal.{t} T closed I x
  have he : FiniteExtension.{t} p a := fun P _ _ hp b hb =>
    T.extend closed (h P hp b hb)
  exact ⟨a, generated_minimal _ (T.rigid_closed closed x) ha, generated_closed a,
    T.residual closed _, null_generator (Tree.null_at_one closed hn),
    fun _ _ _ _ _ _ hq _ hb => compact_extension he hq hb⟩

theorem free_finite (I : Type*) [Finite I] (x : V) :
    ∃ a : I → G, generated a ≤ T.rigid x ∧ IsClosed (generated a : Set G) ∧
      ResidualP.{v} p (generated a) ∧
      ∀ (Q : Type u) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
        [CompactSpace Q] [T2Space Q], ResidualP.{t} p Q →
        ∀ b : I → Q, ∃! f : generated a →* Q, Continuous f ∧ ∀ i, f (generator a i) = b i := by
  obtain ⟨a, ha, hc, hr, _, he⟩ := free_basis.{v,t,u} T closed I x
  exact ⟨a, ha, hc, hr, fun Q _ _ _ _ _ hq b => he Q hq b (null_finite b)⟩

#print axioms null_generator
#print axioms rigid_closed
#print axioms free_basis
#print axioms free_finite

end Tree
end WeakBranch
