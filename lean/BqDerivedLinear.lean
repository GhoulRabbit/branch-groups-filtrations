import BqDerivedPeriod
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X] {i p q : ℕ}

theorem track_mono (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) : Monotone (track H) :=
  fun j k e => depth_mono (later_le (R.closed T.complete) e)
    (at_track T hd dt R k) (at_track T hd dt R j)

theorem fixed_increase (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (n : ℕ) :
    ∃ M : ℕ, ∀ ⦃H : Sg X⦄, Kernel G H → increase H n ≤ M := by
  let mark := fun (A : {U : Sg X // Kernel G U}) => profile t (at_dval T hd A.property)
  let rep := fun w : Set.range mark => w.property.choose
  have eq (w : Set.range mark) : mark (rep w) = w.val := w.property.choose_spec
  let size := fun w : Set.range mark => increase (rep w).val n
  obtain ⟨M,hM⟩ := (Set.finite_range size).bddAbove
  refine ⟨M,?_⟩
  intro H R
  let w : Set.range mark := ⟨mark ⟨H,R⟩,_,rfl⟩
  rw [← equal_increase T hd dt (rep w).property R (eq w)]
  exact hM (show size w ∈ Set.range size from ⟨_,rfl⟩)

omit [Finite X] [Nonempty X] in
theorem stride_control (hp : 0 < p) (h : Stride H i p q)
    (u : Monotone (track H)) (a : increase H (i+p) ≤ m) (z : ℕ) :
    q*z ≤ p*increase H z + q*(i+p) ∧
    p*increase H z ≤ q*z + p*m := by
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    by_cases e : z < i+p
    · have b : increase H z ≤ m := (Nat.sub_le_sub_right (u e.le) _).trans a
      exact ⟨(Nat.mul_le_mul_left q e.le).trans (Nat.le_add_left _ _),
        (Nat.mul_le_mul_left p b).trans (Nat.le_add_left _ _)⟩
    · have hh := ih (z-p) (by omega)
      have r := h (z-p) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at r
      have f : dval H ≤ track H (z-p) := u (Nat.zero_le _)
      have eq : increase H z = increase H (z-p)+q := by unfold increase;omega
      have g : q*z = q*(z-p) + p*q := by
        rw [mul_comm p q,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
      rw [eq,Nat.mul_add p (increase H (z-p)),g]
      omega

theorem uniform_tracks (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (hp : 0 < p) (st : ∀ ⦃H : Sg X⦄, Kernel G H → Stride H i p q) :
    ∃ C : ℕ, ∀ ⦃H : Sg X⦄, Kernel G H → ∀ z : ℕ,
      q*z ≤ p*increase H z + C ∧ p*increase H z ≤ q*z + C := by
  obtain ⟨M,hM⟩ := fixed_increase T hd dt (i+p)
  refine ⟨q*(i+p)+p*M,?_⟩
  intro H R z
  have h := stride_control hp (st R) (track_mono T hd dt R) (hM R) z
  omega

end BranchCode
end

#print axioms BranchCode.track_mono
#print axioms BranchCode.fixed_increase
#print axioms BranchCode.stride_control
#print axioms BranchCode.uniform_tracks
