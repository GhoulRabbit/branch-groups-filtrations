import WbWords
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! The tree input is stated using just ancestry and the action on finite
orbits. No level transitivity, self-similarity or finite generation is assumed. -/
namespace WeakBranch
open MulAction

structure Tree (p : ℕ) (G V : Type*) [Group G] [MulAction G V] where
  below : V → V → Prop
  refl : ∀ x, below x x
  trans : ∀ {x y z}, below x y → below y z → below x z
  chain : ∀ {x y z}, below x z → below y z → below x y ∨ below y x
  move : ∀ (g : G) {x y}, below x y → below (g • x) (g • y)
  level : ∀ (g : G) {x}, below x (g • x) → g • x = x
  finite : ∀ y : V, (orbit G y).Finite
  period : ∀ (g : G) (y : V), ∃ k : ℕ, ∀ b : G, (g ^ (p^k)) • (b • y) = b • y
  weak : ∀ x, ∃ (z : G) (y : V), (∀ t, ¬below x t → z • t = t) ∧ z • y ≠ y

namespace Tree
variable {G V : Type*} [Group G] [MulAction G V] {p : ℕ} (T : Tree p G V)
variable {u v x y w : V} {g a b : G}

def rigid (x : V) : Subgroup G where
  carrier := {g | ∀ t, ¬T.below x t → g • t = t}
  one_mem' := fun _ _ => one_smul _ _
  mul_mem' := fun hg hh t ht => by rw [mul_smul, hh t ht, hg t ht]
  inv_mem' := fun hg t ht => by rw [inv_smul_eq_iff, hg t ht]

def Apart (x y : V) : Prop := ¬ T.below x y ∧ ¬ T.below y x

theorem apart_symm (h : T.Apart x y) : T.Apart y x := And.symm h

theorem apart_at (h : T.Apart x y) (ht : T.below x w) : ¬ T.below y w := by
  intro hy
  exact (T.chain ht hy).elim h.1 h.2

theorem apart_down (h : T.Apart x y) (hu : T.below x u) (hv : T.below y v) :
    T.Apart u v :=
  ⟨fun e => T.apart_at (T.apart_symm h) hv (T.trans hu e),
   fun e => T.apart_at h hu (T.trans hv e)⟩

theorem cancel_move (g : G) (h : T.below (g • x) (g • y)) : T.below x y := by
  simpa using T.move g⁻¹ h

theorem move_apart (g : G) (h : T.Apart x y) : T.Apart (g • x) (g • y) :=
  ⟨fun e => h.1 (T.cancel_move g e), fun e => h.2 (T.cancel_move g e)⟩

theorem translate_eq (h : T.below (a • x) (b • x)) : b • x = a • x := by
  have e : T.below x ((a⁻¹ * b) • x) := by simpa [mul_smul] using T.move a⁻¹ h
  simpa [mul_smul] using congrArg (fun y => a • y) (T.level (a⁻¹ * b) e)

theorem translates_apart (h : a • x ≠ b • x) : T.Apart (a • x) (b • x) :=
  ⟨fun e => h (T.translate_eq e).symm, fun e => h (T.translate_eq e)⟩

theorem moved_apart (h : g • x ≠ x) : T.Apart (g • x) x := by
  have hg : g • x ≠ (1 : G) • x := by simpa using h
  simpa using T.translates_apart hg

theorem above_fixed (hxy : T.below x y) (hy : g • y = y) : g • x = x := by
  by_contra h
  have h' := T.move g hxy
  rw [hy] at h'
  exact T.apart_at (T.moved_apart h) h' hxy

theorem rigid_fix (h : g ∈ T.rigid x) : g • x = x := by
  by_cases ht : T.below x (g • x)
  · exact T.level g ht
  · exact (MulAction.injective g) (h _ ht)

theorem rigid_below (h : g ∈ T.rigid x) (ht : T.below x y) : T.below x (g • y) := by
  simpa only [T.rigid_fix h] using T.move g ht

theorem rigid_outside (h : g ∈ T.rigid x) (ht : ¬T.below x y) : g • y = y := h _ ht

theorem rigid_le (h : T.below x y) : T.rigid y ≤ T.rigid x :=
  fun _ hg t ht => hg t (fun e => ht (T.trans h e))

theorem conjugate (b : G) (ha : a ∈ T.rigid x) : b * a * b⁻¹ ∈ T.rigid (b • x) := by
  intro t ht
  have e : ¬ T.below x (b⁻¹ • t) := fun h => ht (by simpa using T.move b h)
  rw [mul_smul, mul_smul, T.rigid_outside ha e, smul_inv_smul]

theorem split_at (x : V) : ∃ (y : V) (g : G), T.below x y ∧ g ∈ T.rigid x ∧ g • y ≠ y := by
  obtain ⟨g, y, hg, hy⟩ := T.weak x
  exact ⟨y, g, Classical.byContradiction fun h => hy (hg y h), hg, hy⟩

/-- Independently prescribe actions below a finite set of incomparable roots. -/
theorem patch_strong {J : Type*} (r : J → V) (a : J → G)
    (hd : ∀ i, T.below u (r i))
    (hs : ∀ i j, i ≠ j → T.Apart (r i) (r j))
    (ha : ∀ i, a i ∈ T.rigid (r i)) (s : Finset J) :
    ∃ g ∈ T.rigid u, (∀ i ∈ s, ∀ y, T.below (r i) y → g • y = a i • y) ∧
      (∀ y, (∀ i, ¬ T.below (r i) y) → g • y = y) := by
  classical
  suffices ∃ g ∈ T.rigid u, (∀ i ∈ s, ∀ y, T.below (r i) y → g • y = a i • y) ∧
      (∀ i ∉ s, ∀ y, T.below (r i) y → g • y = y) ∧
      (∀ y, (∀ i, ¬ T.below (r i) y) → g • y = y) by
    obtain ⟨g, hg, h, _, haway⟩ := this
    exact ⟨g, hg, h, haway⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (T.rigid u).one_mem, by simp, fun _ _ _ _ => one_smul _ _,
      fun _ _ => one_smul _ _⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hin, hout, haway⟩ := ih
    refine ⟨a i * g, (T.rigid u).mul_mem (T.rigid_le (hd i) (ha i)) hg, ?_, ?_, ?_⟩
    · intro j hj y hy
      rw [mul_smul]
      rcases Finset.mem_insert.mp hj with rfl | h
      · rw [hout _ hi _ hy]
      · have ne : j ≠ i := fun e => hi (e ▸ h)
        rw [hin _ h _ hy, T.rigid_outside (ha i)
          (T.apart_at (hs _ _ ne) (T.rigid_below (ha j) hy))]
    · intro j hj y hy
      have ne : j ≠ i := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
      have he : j ∉ s := fun e => hj (Finset.mem_insert.mpr (Or.inr e))
      rw [mul_smul, hout _ he _ hy, T.rigid_outside (ha i) (T.apart_at (hs _ _ ne) hy)]
    · intro y hy
      rw [mul_smul, haway y hy, T.rigid_outside (ha i) (hy i)]

theorem patch {J : Type*} (r : J → V) (a : J → G)
    (hd : ∀ i, T.below u (r i))
    (hs : ∀ i j, i ≠ j → T.Apart (r i) (r j))
    (ha : ∀ i, a i ∈ T.rigid (r i)) (s : Finset J) :
    ∃ g ∈ T.rigid u, ∀ i ∈ s, ∀ y, T.below (r i) y → g • y = a i • y := by
  obtain ⟨g, hg, h, _⟩ := T.patch_strong r a hd hs ha s
  exact ⟨g, hg, h⟩

theorem word_rigid {I : Type*} {a : I → G} (ha : ∀ i, a i ∈ T.rigid x) (w : List I) :
    ev a w ∈ T.rigid x := by
  induction w with
  | nil => exact (T.rigid x).one_mem
  | cons i w ih => exact (T.rigid x).mul_mem (ha i) ih

theorem word_local {I : Type*} {a b : I → G} (ha : ∀ i, a i ∈ T.rigid x)
    (hab : ∀ i y, T.below x y → b i • y = a i • y) (h : T.below x y) (w : List I) :
    ev b w • y = ev a w • y := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [ev, ev, mul_smul, mul_smul, ih, hab _ _ (T.rigid_below (T.word_rigid ha w) h)]

#print axioms translate_eq
#print axioms rigid_fix
#print axioms conjugate
#print axioms split_at
#print axioms patch_strong
#print axioms patch
#print axioms word_local

end Tree
end WeakBranch
