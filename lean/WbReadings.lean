import WbLift
import Mathlib.Data.Fintype.BigOperators

/-! At depth k we need at most 2^k copies of a single orbit experiment.
The copy indices are built by iterating a disjoint union. -/
namespace WeakBranch.Tree
variable {G V I J : Type*} [Group G] [MulAction G V] {p : ℕ}
variable (T : Tree p G V)

/-- The index type can be realized by disjoint translates in every subtree. -/
def Room (J : Type*) : Prop :=
  ∀ u : V, ∃ (x : V) (b : J → G), T.below u x ∧ (∀ j, b j ∈ T.rigid u) ∧
    Function.Injective (fun j => b j • x)

theorem room_unit : T.Room Unit := by
  intro u
  exact ⟨u, fun _ => 1, T.refl _, fun _ => (T.rigid _).one_mem,
    fun _ _ _ => Subsingleton.elim _ _⟩

theorem room_double (h : T.Room J) : T.Room (J ⊕ J) := by
  intro u
  obtain ⟨x, b, hd, hb, he⟩ := h u
  obtain ⟨y, g, hy, hg, hne⟩ := T.split_at x
  let r := Sum.elim b (fun i => b i * g)
  have same {i j : J} {s t : V} (hs : T.below x s) (ht : T.below x t)
      (e : b i • s = b j • t) : i = j := by
    by_contra h'
    have h1 := T.move (b i) hs
    have h2 := T.move (b j) ht
    rw [e] at h1
    exact T.apart_at (T.translates_apart (he.ne h')) h1 h2
  have hgy := T.rigid_below hg hy
  refine ⟨y, r, T.trans hd hy, ?_, ?_⟩
  · rintro (i | i)
    · exact hb i
    · exact (T.rigid u).mul_mem (hb i) (T.rigid_le hd hg)
  · rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (same hy hy e)
    · change b i • y = (b j * g) • y at e
      rw [mul_smul] at e
      obtain rfl := same hy hgy e
      exact (hne ((MulAction.injective _) e).symm).elim
    · change (b i * g) • y = b j • y at e
      rw [mul_smul] at e
      obtain rfl := same hgy hy e
      exact (hne ((MulAction.injective _) e)).elim
    · change (b i * g) • y = (b j * g) • y at e
      rw [mul_smul, mul_smul] at e
      exact congrArg Sum.inr (same hgy hgy e)

variable [DecidableEq I]

def Readings (w : List I) (J : Type*) [Fintype J] : Prop :=
  ∀ u : V, ∃ (x : J → V) (a : J → I → G) (f : J → V → ZMod p),
    (∀ j, T.below u (x j)) ∧ (∀ j i, a j i ∈ T.rigid u) ∧
    (∀ j i, i ∉ w → a j i = 1) ∧
    count p w = ∑ j, (fun t => f j (ev (a j) t • x j))

theorem read_empty : T.Readings (I := I) [] Unit := by
  intro u
  refine ⟨fun _ => u, fun _ _ => 1, fun _ _ => 1, fun _ => T.refl _,
    fun _ _ => (T.rigid _).one_mem, fun _ _ _ => rfl, ?_⟩
  simp [count]

variable [Fact p.Prime]

theorem read_step [Fintype J] (i : I) {w : List I} (h : T.Readings w J) :
    T.Readings (i :: w) (J ⊕ J) := by
  intro u
  obtain ⟨x, a, f, hx, ha, he, hw⟩ := h u
  choose y c b hy hb hbi hscan using fun j =>
    lift_reading (hx j) (f j) (a j) (ha j) i
  refine ⟨Sum.elim y y, Sum.elim b a, Sum.elim c (fun j t => -c j t), ?_, ?_, ?_, ?_⟩
  · rintro (j | j) <;> exact hy j
  · rintro (j | j)
    · exact hb j
    · exact ha j
  · rintro (j | j) l hl
    · change b j l = 1
      rw [hbi j l (fun h => hl (List.mem_cons.mpr (Or.inl h.symm)))]
      exact he _ _ (fun h => hl (List.mem_cons.mpr (Or.inr h)))
    · exact he j l (fun h => hl (List.mem_cons.mpr (Or.inr h)))
  · rw [count, hw, scan_sum, Fintype.sum_sum_type]
    simp only [hscan, Finset.sum_add_distrib, Sum.elim_inl, Sum.elim_inr]

theorem readings (w : List I) :
    ∃ (J : Type) (_ : Fintype J), T.Room J ∧ T.Readings w J := by
  induction w with
  | nil => exact ⟨Unit, inferInstance, T.room_unit, T.read_empty⟩
  | cons i w ih =>
    obtain ⟨J, _, hr, ht⟩ := ih
    exact ⟨J ⊕ J, inferInstance, T.room_double hr, T.read_step i ht⟩

#print axioms room_double
#print axioms read_step
#print axioms readings

end WeakBranch.Tree
