import WbCentre

/-! Transport of the cyclic coordinate without a global choice of charts.
A colour comparison at the same input cancels the unknown origin. -/
namespace WeakBranch.Tree.Cycle
variable {G V : Type*} [Group G] [MulAction G V] {p : ℕ}
variable {T : Tree p G V} {x y : V} {z a b : G} (C : T.Cycle x y z)

include C

theorem transport (h : a • x = b • x) (n : ℕ) (t : V) (ht : ∃ g : G, g • x = x ∧ g • y = t) :
    (a * z ^ n * a⁻¹) • (b • t) = b • (z ^ n • t) := by
  obtain ⟨g, hg, rfl⟩ := ht
  have h1 : (a⁻¹ * b * g) • x = x := by rw [mul_smul, hg, mul_smul, ← h, inv_smul_smul]
  have h2 := C.central _ h1 n
  simp only [mul_smul] at h2
  simp only [mul_smul]
  rw [h2, smul_inv_smul, C.central g hg n]

theorem unique_translate (h : a • y = b • y) (n : ℕ) :
    a • (z ^ n • y) = b • (z ^ n • y) := by
  have e : (a⁻¹ * b) • y = y := by rw [mul_smul, ← h, inv_smul_smul]
  have e' := C.central _ (T.above_fixed C.down e) n
  rw [e, mul_smul] at e'
  simpa only [smul_inv_smul] using congrArg (a • ·) e'

variable [Fact p.Prime]

theorem colour :
    ∃ c : V → ZMod p, ∀ (b : G) (n : ℕ), c (b • (z ^ n • y)) = c (b • y) + n := by
  classical
  let S (b : G) := Set.range (fun n : ℕ => b • (z ^ n • y))
  have s_eq (a b : G) (h : a • y = b • y) : S a = S b :=
    congrArg Set.range (funext (C.unique_translate h))
  have rotate (b : G) (n : ℕ) : S (b * z ^ n) = S b := by
    ext t
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨n+m, by simp only [pow_add, mul_smul]⟩
    · rintro ⟨m, rfl⟩
      let k := (m : ZMod p) - n
      refine ⟨k.val, ?_⟩
      dsimp only
      rw [mul_smul, ← mul_smul (z ^ n), ← pow_add]
      apply congrArg (b • ·)
      rw [C.periodEq, Nat.cast_add, ZMod.natCast_zmod_val]
      unfold k
      abel
  have pick (A : Set V) : ∃ v : V, A.Nonempty → v ∈ A := by
    by_cases h : A.Nonempty
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨y, fun e => (h e).elim⟩
  choose o ho using pick
  have choose_phase (t : V) :
      ∃ m : ℕ, ∀ b : G, b • y = t → b • (z ^ m • y) = o (S b) := by
    by_cases h : ∃ b : G, b • y = t
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨m, hm⟩ := ho (S a) (Set.range_nonempty _)
      refine ⟨m, fun b hb => ?_⟩
      rw [C.unique_translate hb, s_eq b a hb]
      exact hm
    · exact ⟨0, fun b hb => (h ⟨b, hb⟩).elim⟩
  choose k hk using choose_phase
  refine ⟨fun t => -(k t : ZMod p), ?_⟩
  intro b n
  have e := hk _ (b * z ^ n) (mul_smul b (z ^ n) y)
  rw [rotate, ← hk _ b rfl, mul_smul, ← mul_smul (z ^ n), ← pow_add] at e
  have e' := (C.periodEq _ _).mp ((MulAction.injective b) e)
  rw [Nat.cast_add] at e'
  dsimp only
  rw [← e']
  abel

#print axioms transport
#print axioms unique_translate
#print axioms colour

end WeakBranch.Tree.Cycle
