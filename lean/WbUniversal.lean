import WbPacket
import WbCompact

/-! A single marking separating all marked finite p-group quotients. -/
namespace WeakBranch
universe t
variable {G V I Q : Type*} [Group G] [MulAction G V] [Group Q] {p : ℕ}

/-- For every vertex, all but finitely many letters fix it. -/
def PointNull (V : Type*) [MulAction G V] (a : I → G) : Prop :=
  ∀ x : V, ∃ s : Finset I, ∀ i ∉ s, a i • x = x

/-- Finite observations of positive words determine the target marking. -/
def Detected (V : Type*) [MulAction G V] (a : I → G) (b : I → Q) : Prop :=
  ∃ s : Finset V, ∀ u v : List I,
    (∀ x ∈ s, ev a u • x = ev a v • x) → ev b u = ev b v

namespace Tree
variable (T : Tree p G V) [Fact p.Prime] [TopologicalSpace G] [CompactSpace G]
variable (closed : ∀ y w : V, IsClosed {g : G | g • y = w})
include closed

theorem simultaneous (I : Type*) [Countable I] [DecidableEq I] (u : V) :
    ∃ a : I → G, (∀ i, a i ∈ T.rigid u) ∧ PointNull V a ∧
      ∀ w : List I, ∃ s : Finset V, ∀ v v' : List I,
        (∀ t ∈ s, ev a v • t = ev a v' • t) → count p w v = count p w v' := by
  obtain ⟨r, hr, hs⟩ := T.antichain (List I) u
  choose b s hb hid hd he using fun w => T.packet (r w) w
  choose a ha hin hout using fun i => T.glue closed r (fun w => b w i) hr hs (fun w => hb w i)
  refine ⟨a, ha, ?_, ?_⟩
  · intro t
    by_cases e : ∃ w, T.below (r w) t
    · obtain ⟨w, ht⟩ := e
      refine ⟨w.toFinset, ?_⟩
      intro i hi
      rw [hin i w t ht, hid w i (fun h => hi (List.mem_toFinset.mpr h)), one_smul]
    · exact ⟨∅, fun i _ => hout i t fun w h => e ⟨w, h⟩⟩
  · intro w
    refine ⟨s w, ?_⟩
    intro v v' h
    apply he w
    intro t ht
    have hw := T.word_local (hb w) (fun i => hin i w) (hd w t ht)
    rw [← hw, ← hw]
    exact h t ht

/-- The same marking works for all finite p-groups and all finitely
supported assignments, including a countable basis converging to 1. -/
theorem universal (I : Type*) [Countable I] (u : V) :
    ∃ a : I → G, (∀ i, a i ∈ T.rigid u) ∧ PointNull V a ∧
      ∀ (Q : Type t) [Group Q] [Finite Q], IsPGroup p Q →
        ∀ b : I → Q, (∃ s : Finset I, ∀ i ∉ s, b i = 1) → Detected V a b := by
  classical
  obtain ⟨a, ha, hn, h⟩ := T.simultaneous closed I u
  refine ⟨a, ha, hn, ?_⟩
  intro Q _ _ hp b hb
  obtain ⟨s, hs⟩ := hb
  obtain ⟨f, hf⟩ := support_separation hp b hs
  choose obs hobs using h
  refine ⟨f.biUnion obs, ?_⟩
  intro v w eq
  apply hf
  intro j hj
  exact hobs j v w (fun t ht => eq t (Finset.mem_biUnion.mpr ⟨j, hj, ht⟩))

theorem universal_finite (I : Type*) [Finite I] (u : V) :
    ∃ a : I → G, (∀ i, a i ∈ T.rigid u) ∧
      ∀ (Q : Type t) [Group Q] [Finite Q], IsPGroup p Q →
        ∀ b : I → Q, Detected V a b := by
  obtain ⟨a, ha, _, h⟩ := universal.{t} T closed I u
  letI : Fintype I := Fintype.ofFinite I
  exact ⟨a, ha, fun Q _ _ hp b => h Q hp b
    ⟨Finset.univ, fun i hi => (hi (Finset.mem_univ i)).elim⟩⟩

#print axioms simultaneous
#print axioms universal
#print axioms universal_finite

end Tree
end WeakBranch
