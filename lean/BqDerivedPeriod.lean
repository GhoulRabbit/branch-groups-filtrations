import BqDerivedStride
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X] {i p q : ℕ}

theorem positive_stride (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (root : tower j (picture G 1) ≤ ⊥)
    (hp : 0 < p) (b : Stride G i p q) : 0 < q := by
  let n := (track G i + 1)*j
  have e : n ≤ i+n*p := by
    have a : n ≤ n*p := by simpa using Nat.mul_le_mul_left n hp
    omega
  have d := (later_le T.complete e).trans (descend_levels T root (track G i + 1))
  have h := (exact_depth (at_track T hd dt (all_kernel G) (i+n*p)) _).mp d
  rw [b.repeated] at h
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero,mul_zero] at h
  omega

theorem common_stride (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (root : tower j (picture G 1) ≤ ⊥) :
    ∃ i p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ ⦃H : Sg X⦄, Kernel G H → Stride H i p q := by
  obtain ⟨i,p,hp,recur⟩ := cycle_increases T hd dt
  have a := recurrent_stride T hd dt (all_kernel G) (recur (all_kernel G))
  refine ⟨i,p,_,hp,positive_stride T hd dt root hp a,?_⟩
  intro H R
  obtain ⟨m,hm⟩ := reaches_kernel T root R
  have b := recurrent_stride T hd dt R (recur R)
  have u := compare_stride T hd dt R (all_kernel G) hp b a hm
  have v := compare_stride T hd dt (all_kernel G) R hp a b (m:=0) R.sub
  rw [le_antisymm v u]
  exact b

/-- Eventual affine periodicity, with the same transient, period and advance for
the entire family of open normal subgroups. -/
theorem periodic_depth {p₀ : ℕ} [Fact p₀.Prime] (T : System G K c)
    (hd : 2 ≤ Nat.card X) {r : ℕ} (f : Fin r → K) (gen : Generates f)
    (root : IsPGroup p₀ (picture G 1)) :
    ∃ i p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ ⦃H : Sg X⦄, Kernel G H →
      ∀ z : ℕ, i ≤ z → dval (derivedAt H (z+p)) = dval (derivedAt H z) + q := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  obtain ⟨j,hj⟩ := roots_prime root
  exact common_stride T hd dt hj

end BranchCode
end

#print axioms BranchCode.positive_stride
#print axioms BranchCode.common_stride
#print axioms BranchCode.periodic_depth
