import BqDerivedWindow
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

def Descends (H : Sg X) : Prop := ∀ n, ∃ i, derivedAt H i ≤ level X n

def Stops (H : Sg X) : Prop := ∃ i, derivedAt H (i+1) = derivedAt H i

variable [Finite X] [Nonempty X] {i p q : ℕ}

theorem stride_test (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H)
    (hp : 0 < p) (a : Stride H i p q) : Descends H ↔ 0 < q := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := h (track H i+1)
    have h0 : m ≤ m*p := by simpa using Nat.mul_le_mul_left m hp
    have b := (later_le (R.closed T.complete) (show m ≤ i+m*p by omega)).trans hm
    have r := (exact_depth (at_track T hd dt R _) _).mp b
    rw [a.repeated] at r
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at r
    omega
  · intro h n
    refine ⟨i+n*p,(exact_depth (at_track T hd dt R _) _).mpr ?_⟩
    rw [a.repeated]
    have u : n ≤ n*q := by simpa using Nat.mul_le_mul_left n h
    omega

omit [Finite X] [Nonempty X] in
theorem reach_open (cl : hull G ≤ G) (sub : H ≤ G)
    (d : Descends H) (S : Kernel G W) : ∃ m : ℕ, derivedAt H m ≤ W := by
  obtain ⟨n,h⟩ := S.deep
  obtain ⟨m,b⟩ := d n
  exact ⟨m,(le_inf ((derived_mono sub m).trans (derivedAt_le G cl _)) b).trans h⟩

theorem all_speeds (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) :
    ∃ i p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ ⦃H : Sg X⦄, Kernel G H →
      (Descends H → Stride H i p q) ∧ (¬ Descends H → Stride H i p 0) := by
  obtain ⟨i,p,hp,f⟩ := cycle_increases T hd dt
  have stride := fun (H : Sg X) (R : Kernel G H) => recurrent_stride T hd dt R (f R)
  have witness : ∃ q : ℕ, 0 < q ∧ ∀ ⦃H : Sg X⦄, Kernel G H → Descends H → Stride H i p q := by
    by_cases hy : ∃ W : Sg X, Kernel G W ∧ Descends W
    · obtain ⟨W,S,d⟩ := hy
      have a := stride W S
      refine ⟨_,(stride_test T hd dt S hp a).mp d,?_⟩
      intro H R h
      obtain ⟨m,hm⟩ := reach_open T.complete S.sub d R
      obtain ⟨l,hl⟩ := reach_open T.complete R.sub h S
      have b := stride H R
      have u := compare_stride T hd dt R S hp b a hm
      have v := compare_stride T hd dt S R hp a b hl
      rw [le_antisymm v u]
      exact b
    exact ⟨1,by decide,fun H R d => False.elim (hy ⟨H,R,d⟩)⟩
  obtain ⟨q,hq,eq⟩ := witness
  refine ⟨i,p,q,hp,hq,?_⟩
  intro H R
  refine ⟨eq R,?_⟩
  intro no
  have b := stride H R
  have z := mt (stride_test T hd dt R hp b).mpr no
  rwa [Nat.eq_zero_of_not_pos z] at b

end BranchCode
end

#print axioms BranchCode.stride_test
#print axioms BranchCode.reach_open
#print axioms BranchCode.all_speeds
