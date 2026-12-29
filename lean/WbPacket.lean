import WbReadings

/-! Move each reading into its own translate before taking the product. -/
namespace WeakBranch.Tree
variable {G V I J : Type*} [Group G] [MulAction G V] {p : ℕ}
variable (T : Tree p G V)

theorem word_transport {x y : V} {a b : I → G} (g : G)
    (ha : ∀ i, a i ∈ T.rigid x)
    (hab : ∀ i t, T.below (g • x) t → b i • t = (g * a i * g⁻¹) • t)
    (h : T.below x y) (w : List I) :
    ev b w • (g • y) = g • (ev a w • y) := by
  induction w with
  | nil => simp [ev]
  | cons i w ih =>
    rw [ev, ev, mul_smul, ih,
      hab i _ (T.move g (T.rigid_below (T.word_rigid ha w) h)),
      mul_smul, mul_smul, inv_smul_smul, mul_smul]

variable [DecidableEq I] [Fact p.Prime]

/-- For one pattern, one tuple below u and a finite set of observations
determine the count for every word. Unused letters act trivially. -/
theorem packet (u : V) (w : List I) :
    ∃ (b : I → G) (s : Finset V), (∀ i, b i ∈ T.rigid u) ∧
      (∀ i, i ∉ w → b i = 1) ∧ (∀ t ∈ s, T.below u t) ∧
      ∀ v v' : List I, (∀ t ∈ s, ev b v • t = ev b v' • t) →
        count p w v = count p w v' := by
  classical
  obtain ⟨J, _, hroom, hread⟩ := T.readings w
  obtain ⟨x, g, hux, hg, hinj⟩ := hroom u
  obtain ⟨y, a, f, hy, ha, hid, he⟩ := hread x
  let r (j : J) := g j • x
  let c (i : I) (j : J) := g j * a j i * (g j)⁻¹
  have hr (j : J) : T.below u (r j) := T.rigid_below (hg j) hux
  have hs (j k : J) (hn : j ≠ k) : T.Apart (r j) (r k) :=
    T.translates_apart (hinj.ne hn)
  have hc (i : I) (j : J) : c i j ∈ T.rigid (r j) := T.conjugate (g j) (ha j i)
  choose b hb heval using fun i => T.patch r (c i) hr hs (hc i) Finset.univ
  let d (i : I) : G := if i ∈ w then b i else 1
  have hd (j : J) (i : I) (t : V) (ht : T.below (r j) t) :
      d i • t = (g j * a j i * (g j)⁻¹) • t := by
    by_cases hi : i ∈ w
    · rw [show d i = b i from ite_eq_left hi]
      exact heval i j (Finset.mem_univ _) t ht
    · rw [show d i = 1 from ite_eq_right hi, hid j i hi, mul_one, mul_inv_cancel]
  let pt (j : J) := g j • y j
  refine ⟨d, Finset.univ.image pt, ?_, fun i hi => ite_eq_right hi, ?_, ?_⟩
  · intro i
    unfold d
    split
    · exact hb i
    · exact (T.rigid u).one_mem
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact T.trans (hr j) (T.move (g j) (hy j))
  · intro v v' e
    rw [he, Finset.sum_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    have eq := e (pt j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have loc := T.word_transport (g j) (ha j) (hd j) (hy j)
    unfold pt at eq
    rw [loc, loc] at eq
    exact congrArg (f j) (MulAction.injective (g j) eq)

#print axioms word_transport
#print axioms packet

end WeakBranch.Tree
