import WbColour

/-! A single letter may be changed, simultaneously at all points in a finite
orbit. Reading the colour before and after the change integrates a suffix sum. -/
namespace WeakBranch.Tree
open MulAction
variable {G V I : Type*} [Group G] [MulAction G V] {p : ℕ}
variable {T : Tree p G V} {u x y : V} {z : G}

theorem Cycle.modify (C : T.Cycle x y z) (hd : T.below u x) (f : V → ZMod p) :
    ∃ k ∈ T.rigid u, ∀ b ∈ T.rigid u, ∀ m : ℕ,
      k • (b • (z ^ m • y)) = b • (z ^ ((f (b • x)).val + m) • y) := by
  classical
  let X := ↥(orbit (T.rigid u) x)
  have : Finite X := (T.finite x).subset (orbit_subgroup_subset _ _)
  let : Fintype X := Fintype.ofFinite X
  have reps (v : X) : ∃ g ∈ T.rigid u, g • x = v.val := by
    obtain ⟨a, ha⟩ := v.property
    exact ⟨a.val, a.property, ha⟩
  choose t ht he using reps
  let r (v : X) := t v • x
  let a (v : X) := t v * (z ^ (f v.val).val) * (t v)⁻¹
  have hr (v : X) : T.below u (r v) := T.rigid_below (ht v) hd
  have hs (v w : X) (hne : v ≠ w) : T.Apart (r v) (r w) := by
    apply T.translates_apart
    rw [he, he]
    exact fun e => hne (Subtype.ext e)
  have ha (v : X) : a v ∈ T.rigid (r v) :=
    T.conjugate _ ((T.rigid x).pow_mem C.supported _)
  obtain ⟨k, hk, h⟩ := T.patch r a hr hs ha Finset.univ
  refine ⟨k, hk, ?_⟩
  intro b hb m
  let v : X := ⟨b • x, ⟨⟨b, hb⟩, rfl⟩⟩
  have he' : r v = b • x := he v
  have hz := (T.rigid x).pow_mem C.supported m
  have hd' : T.below (r v) (b • (z ^ m • y)) := by
    rw [he']
    exact T.move b (T.rigid_below hz C.down)
  rw [h v (Finset.mem_univ _) _ hd', pow_add, mul_smul (z ^ (f (b • x)).val)]
  exact C.transport he' (f (b • x)).val _ ⟨z^m, T.rigid_fix hz, rfl⟩

variable [DecidableEq I] [Fact p.Prime]

theorem Cycle.scan_word (C : T.Cycle x y z) (hd : T.below u x) (f : V → ZMod p)
    (a : I → G) (ha : ∀ j, a j ∈ T.rigid u) (i : I) :
    ∃ b : I → G, (∀ j, b j ∈ T.rigid u) ∧ (∀ j, i ≠ j → b j = a j) ∧
      ∀ w : List I, ev b w • y =
        ev a w • (z ^ (scan i (fun t => f (ev a t • x)) w).val • y) := by
  obtain ⟨k, hk, h⟩ := C.modify hd f
  let b (j : I) : G := if i = j then a j * k else a j
  have hb (j : I) : b j ∈ T.rigid u := by
    unfold b
    split
    · exact (T.rigid u).mul_mem (ha j) hk
    · exact ha j
  refine ⟨b, hb, fun j hj => ite_eq_right hj, ?_⟩
  intro w
  induction w with
  | nil => simp [ev, scan]
  | cons j w ih =>
    rw [ev, ev, mul_smul, ih, mul_smul, scan]
    by_cases e : i = j
    · rw [ite_eq_left e, show b j = a j * k from ite_eq_left e, mul_smul,
        h (ev a w) (T.word_rigid ha w)]
      apply congrArg (a j • ·)
      apply congrArg (ev a w • ·)
      rw [C.periodEq, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    · rw [ite_eq_right e, zero_add, show b j = a j from ite_eq_right e]

theorem lift_reading (hd : T.below u x) (f : V → ZMod p) (a : I → G)
    (ha : ∀ j, a j ∈ T.rigid u) (i : I) :
    ∃ (y : V) (c : V → ZMod p) (b : I → G),
      T.below u y ∧ (∀ j, b j ∈ T.rigid u) ∧ (∀ j, i ≠ j → b j = a j) ∧
      scan i (fun t => f (ev a t • x)) =
        (fun t => c (ev b t • y)) + (fun t => -c (ev a t • y)) := by
  obtain ⟨y, z, C⟩ := T.cycle_at x
  obtain ⟨b, hb, hbi, he⟩ := C.scan_word hd f a ha i
  obtain ⟨c, hc⟩ := C.colour
  refine ⟨y, c, b, T.trans hd C.down, hb, hbi, ?_⟩
  funext t
  simp only [Pi.add_apply, he, hc, ZMod.natCast_zmod_val]
  abel

#print axioms Cycle.modify
#print axioms Cycle.scan_word
#print axioms lift_reading

end WeakBranch.Tree
