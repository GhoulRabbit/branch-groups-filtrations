import WbUniversal
import WbFactor

/-! Finite permutations, continuity of the extended maps, and residual p. -/
namespace WeakBranch
open MulAction
variable {G V I Q : Type*} [Group G] [MulAction G V] [Group Q] {p : ℕ}

def observe (G : Type*) [Group G] [MulAction G V] (s : Finset V) :
    G →* ((x : ↥s) → Equiv.Perm (orbit G x.val)) where
  toFun g x := toPermHom G (orbit G x.val) g
  map_one' := funext fun _ => map_one _
  map_mul' g h := funext fun _ => map_mul _ g h

theorem observe_eq {s : Finset V} {g h : G} (he : observe G s g = observe G s h)
    (x : V) (hx : x ∈ s) : g • x = h • x := by
  let t : ↥s := ⟨x, hx⟩
  let y : orbit G t.val := ⟨x, mem_orbit_self _⟩
  exact congrArg (fun a : Equiv.Perm (orbit G t.val) => (a y).val) (congrFun he t)

namespace Tree
variable (T : Tree p G V) [TopologicalSpace G]
variable (closed : ∀ y w : V, IsClosed {g : G | g • y = w})
include T closed

theorem point_open (x : V) (g : G) : IsOpen {h : G | h • x = g • x} := by
  classical
  haveI : Finite (orbit G x) := T.finite _
  have e : {h : G | h • x = g • x} =
      ⋂ t : orbit G x, ⋂ (_ : t.val ≠ g • x), {h : G | h • x = t.val}ᶜ := by
    ext h
    rw [Set.mem_iInter₂]
    constructor
    · intro he t ht he'
      exact ht (Eq.trans (Eq.symm he') he)
    · intro he
      exact Classical.byContradiction fun ne =>
        he ⟨h • x, mem_orbit _ h⟩ ne rfl
  rw [e]
  exact isOpen_iInter_of_finite fun t =>
    isOpen_iInter_of_finite fun _ => (closed _ _).isOpen_compl

theorem observation_open (s : Finset V) : OpenFibres (observe G s) := by
  intro g
  haveI (x : ↥s) : Finite (orbit G x.val) := T.finite _
  have e : {h : G | observe G s h = observe G s g} =
      ⋂ x : ↥s, ⋂ t : orbit G x.val, {h : G | h • t.val = g • t.val} := by
    ext h
    rw [Set.mem_iInter₂]
    constructor
    · intro he x t
      exact congrArg (fun a : Equiv.Perm (orbit G x.val) => (a t).val)
        (congrFun (show observe G s h = observe G s g from he) x)
    · intro he
      apply funext
      intro x
      exact Equiv.ext fun t => Subtype.ext (he x t)
  rw [e]
  exact isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => T.point_open closed _ g

variable [IsTopologicalGroup G]

theorem extend {a : I → G} {b : I → Q} (h : Detected V a b) :
    ∃ f : generated a →* Q, OpenFibres f ∧ ∀ i, f (generator a i) = b i := by
  obtain ⟨s, hs⟩ := h
  haveI (x : ↥s) : Finite (orbit G x.val) := T.finite _
  apply word_factor a b (observe G s) (T.observation_open closed _)
  exact fun u v e => hs u v (observe_eq e)

theorem extend_unique [TopologicalSpace Q] [T2Space Q] {a : I → G} {b : I → Q}
    (h : Detected V a b) :
    ∃! f : generated a →* Q, Continuous f ∧ ∀ i, f (generator a i) = b i := by
  obtain ⟨f, hf, he⟩ := T.extend closed h
  refine ⟨f, ⟨hf.continuous, he⟩, ?_⟩
  intro g hg
  exact generator_ext hg.1 hf.continuous fun i => (hg.2 i).trans (he i).symm

#print axioms observe_eq
#print axioms point_open
#print axioms observation_open
#print axioms extend_unique

end Tree
end WeakBranch
