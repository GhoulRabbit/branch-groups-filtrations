import WbTree
import Mathlib.Topology.Compactness.Compact
import Mathlib.Logic.Equiv.List

/-! A countable antichain below any vertex and compact patching on disjoint
subtrees. The topology is used only via compactness and closed point conditions. -/
namespace WeakBranch.Tree
variable {G V J : Type*} [Group G] [MulAction G V] {p : ℕ} (T : Tree p G V)

theorem antichain_nat (u : V) :
    ∃ r : ℕ → V, (∀ i, T.below u (r i)) ∧ (∀ i j, i ≠ j → T.Apart (r i) (r j)) := by
  choose s g hd hg hm using T.split_at
  let c : ℕ → V := Nat.rec u (fun _ y => s y)
  let r (i : ℕ) := g (c i) • s (c i)
  have dn (i j : ℕ) (h : i ≤ j) : T.below (c i) (c j) := by
    induction j, h using Nat.le_induction with
    | base => exact T.refl _
    | succ j _ ih => exact T.trans ih (hd (c j))
  have dr (j : ℕ) : T.below (c j) (r j) := T.rigid_below (hg _) (hd _)
  have apart (i j : ℕ) (h : i < j) : T.Apart (r i) (r j) :=
    T.apart_down (T.moved_apart (hm (c i))) (T.refl _) (T.trans (dn (i+1) j h) (dr j))
  refine ⟨r, fun i => T.trans (dn 0 i (Nat.zero_le _)) (dr i), ?_⟩
  intro i j h
  exact (lt_or_gt_of_ne h).elim (apart i j) (fun e => T.apart_symm (apart j i e))

theorem antichain (J : Type*) [Countable J] (u : V) :
    ∃ r : J → V, (∀ i, T.below u (r i)) ∧ (∀ i j, i ≠ j → T.Apart (r i) (r j)) := by
  obtain ⟨f, hf⟩ := exists_injective_nat J
  obtain ⟨r, hr, hs⟩ := T.antichain_nat u
  exact ⟨r ∘ f, fun i => hr _, fun i j h => hs _ _ (hf.ne h)⟩

variable [TopologicalSpace G] [CompactSpace G]

/-- Point conditions are closed, as in every continuous action on discrete vertices. -/
theorem glue (closed : ∀ y w : V, IsClosed {g : G | g • y = w}) {u : V}
    (r : J → V) (a : J → G) (hd : ∀ j, T.below u (r j))
    (hs : ∀ i j, i ≠ j → T.Apart (r i) (r j)) (ha : ∀ j, a j ∈ T.rigid (r j)) :
    ∃ g ∈ T.rigid u, (∀ i y, T.below (r i) y → g • y = a i • y) ∧
      (∀ y, (∀ i, ¬ T.below (r i) y) → g • y = y) := by
  let K := ⋂ y : V, ⋂ (_ : ∀ i, ¬T.below (r i) y), {g : G | g • y = y}
  let F (i : J) := ⋂ y : V, ⋂ (_ : T.below (r i) y), {g : G | g • y = a i • y}
  have hk : IsClosed K := isClosed_iInter (fun y => isClosed_iInter (fun _ => closed y y))
  have hf (i : J) : IsClosed (F i) :=
    isClosed_iInter (fun y => isClosed_iInter (fun _ => closed y _))
  have hfin (s : Finset J) : (K ∩ ⋂ i ∈ s, F i).Nonempty := by
    obtain ⟨g, _, h, haway⟩ := T.patch_strong r a hd hs ha s
    refine ⟨g, ?_, ?_⟩
    · exact Set.mem_iInter.mpr fun y => Set.mem_iInter.mpr fun hy => haway y hy
    · exact Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi =>
        Set.mem_iInter.mpr fun y => Set.mem_iInter.mpr fun hy => h i hi y hy
  obtain ⟨g, hg, hf'⟩ := hk.isCompact.inter_iInter_nonempty F hf hfin
  have he (y : V) (hy : ∀ i, ¬T.below (r i) y) : g • y = y :=
    Set.mem_iInter.mp (Set.mem_iInter.mp hg y) hy
  refine ⟨g, ?_, ?_, he⟩
  · intro y hy
    exact he y (fun i h => hy (T.trans (hd i) h))
  · intro i y hy
    exact Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hf' i) y) hy

#print axioms antichain_nat
#print axioms antichain
#print axioms glue

end WeakBranch.Tree
