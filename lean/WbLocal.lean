import WbNormal
import WbFree

/-! Restrict the action to the descendants of a displaced vertex, then
view the resulting free marking in the original compact group. -/
namespace WeakBranch.Tree
open MulAction
universe v t u
variable {G I : Type*} {V : Type v} [Group G] [MulAction G V] {p : ℕ}
variable (T : Tree p G V) {x : V} {N : Subgroup G}

def localGroup (N : Subgroup G) (x : V) : Subgroup G := N ⊓ T.rigid x

def descendants (N : Subgroup G) (x : V) : SubMulAction (T.localGroup N x) V where
  carrier := {y | T.below x y}
  smul_mem' g _ hy := T.rigid_below g.property.2 hy

def restrict (h : T.BranchesBelow N x) :
    Tree p (T.localGroup N x) (T.descendants N x) where
  below a b := T.below a.val b.val
  refl a := T.refl a.val
  trans := T.trans
  chain := T.chain
  move g _ _ he := T.move g.val he
  level g _ he := Subtype.ext (T.level g.val he)
  finite y := by
    have hfin : (Subtype.val ⁻¹' (orbit G y.val) : Set (T.descendants N x)).Finite :=
      (T.finite _).preimage Subtype.val_injective.injOn
    apply hfin.subset
    rintro _ ⟨g, rfl⟩
    exact ⟨g.val, rfl⟩
  period g y := by
    obtain ⟨k, hk⟩ := T.period g.val y.val
    exact ⟨k, fun b => Subtype.ext (hk b.val)⟩
  weak w := by
    obtain ⟨b, hb, rb, y, hy, my⟩ := h w.val w.property
    have he : b ∈ T.localGroup N x := ⟨hb, T.rigid_le w.property rb⟩
    refine ⟨⟨b, he⟩, ⟨y, T.trans w.property hy⟩, ?_, ?_⟩
    · exact fun z hz => Subtype.ext (T.rigid_outside rb hz)
    · exact fun e => my (congrArg Subtype.val e)

theorem local_word (a : I → T.localGroup N x) (w : List I) :
    (ev a w).val = ev (fun i => (a i).val) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [ev, ev, Subgroup.coe_mul, ih]

theorem local_null {a : I → T.localGroup N x} (ha : PointNull (T.descendants N x) a) :
    PointNull V (fun i => (a i).val) := by
  intro y
  by_cases hy : T.below x y
  · obtain ⟨s, hs⟩ := ha ⟨y, hy⟩
    exact ⟨s, fun i hi => congrArg Subtype.val (hs i hi)⟩
  · exact ⟨∅, fun i _ => T.rigid_outside (a i).property.2 hy⟩

theorem local_detected {Q : Type*} [Group Q] {a : I → T.localGroup N x} {b : I → Q}
    (h : Detected (T.descendants N x) a b) : Detected V (fun i => (a i).val) b := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image Subtype.val, ?_⟩
  intro r t he
  apply hs
  intro y hy
  apply Subtype.ext
  change (ev a r).val • y.val = (ev a t).val • y.val
  rw [T.local_word, T.local_word]
  exact he _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable (closed : ∀ y w : V, IsClosed {g : G | g • y = w})
include closed

omit [IsTopologicalGroup G] in
theorem local_closed (a b : T.descendants N x) :
    IsClosed {g : T.localGroup N x | g • a = b} := by
  have e : {g : T.localGroup N x | g • a = b} =
      Subtype.val ⁻¹' {g : G | g • a.val = b.val} := by
    ext g
    exact Subtype.ext_iff
  rw [e]
  exact (closed _ _).preimage continuous_subtype_val

variable [Fact p.Prime] [CompactSpace G] [T2Space G] [FaithfulSMul G V]

theorem free_below (hc : IsClosed (N : Set G)) (h : T.BranchesBelow N x)
    (I : Type*) [Countable I] :
    ∃ a : I → G, generated a ≤ N ⊓ T.rigid x ∧ FreeBasis.{v,t,u} p a := by
  have hk : IsClosed (T.localGroup N x : Set G) := hc.inter (T.rigid_closed closed x)
  haveI : CompactSpace (T.localGroup N x) := isCompact_iff_compactSpace.mp hk.isCompact
  obtain ⟨a, _, hn, he⟩ := universal.{t} (T.restrict h) (T.local_closed closed) I ⟨x, T.refl x⟩
  let d (i : I) : G := (a i).val
  have hf : FiniteExtension.{t} p d := fun P _ _ hp b hb =>
    T.extend closed (T.local_detected (he P hp b hb))
  exact ⟨d, generated_minimal _ hk (fun i => (a i).property), generated_closed d,
    T.residual closed _, null_generator (Tree.null_at_one closed (T.local_null hn)),
    fun _ _ _ _ _ _ hq _ hb => compact_extension hf hq hb⟩

include T in
theorem subnormal_free (hc : IsClosed (N : Set G)) (hs : Subnormal N) (hn : N ≠ ⊥)
    (I : Type*) [Countable I] :
    ∃ a : I → G, generated a ≤ N ∧ FreeBasis.{v,t,u} p a := by
  obtain ⟨g, hg, hne⟩ : ∃ g ∈ N, g ≠ (1 : G) := by
    by_contra! h
    exact hn (le_bot_iff.mp (fun g hg => Subgroup.mem_bot.mpr (h g hg)))
  obtain ⟨x, hm⟩ : ∃ x : V, g • x ≠ x := by
    by_contra! e
    exact hne (eq_of_smul_eq_smul fun x : V => (e x).trans (one_smul G x).symm)
  obtain ⟨a, ha, he⟩ := free_below.{v,t,u} T closed hc (T.subnormal_below hs hg hm) I
  exact ⟨a, ha.trans inf_le_left, he⟩

#print axioms local_word
#print axioms local_null
#print axioms local_detected
#print axioms local_closed
#print axioms free_below
#print axioms subnormal_free

end WeakBranch.Tree
