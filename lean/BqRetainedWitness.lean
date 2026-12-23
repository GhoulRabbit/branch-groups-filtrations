import BqRemaining
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable {A ρ : ℝ} {m a : ℕ}

theorem choose_forest_level {d : ℕ} (hd : 2 ≤ d) (hA : 0 < A) (hp : 0 < ρ) (hu : ρ < 1) :
    ∃ a : ℕ, 0 < a ∧ ∀ m : ℕ, A * ρ^(a*(m+1)) < 1 / (d:ℝ)^m := by
  have dp := zero_lt_one.trans_le (base_unit hd)
  obtain ⟨i,h⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one (add_pos hA dp)) hu
  let a := i+1
  have q : ρ^a < 1/(A+(d:ℝ)) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hu.le (Nat.le_succ _)) h
  have e := (lt_div_iff₀ (add_pos hA dp)).mp q
  have pa := pow_pos hp a
  have f : A*ρ^a < 1 := by nlinarith
  have r : ρ^a*d < 1 := by nlinarith
  refine ⟨a,Nat.succ_pos _,fun m => (lt_div_iff₀ (pow_pos dp m)).mpr ?_⟩
  have w := pow_le_one₀ (mul_nonneg pa.le dp.le) r.le (n := m)
  rw [pow_mul,pow_succ]
  calc
    _ = A*ρ^a * (ρ^a * (d:ℝ))^m := by rw [mul_pow];ring
    _ ≤ A*ρ^a := mul_le_of_le_one_right (mul_nonneg hA.le pa.le) w
    _ < 1 := f

variable [Finite X] [Nonempty X]

omit [Nonempty X] in
theorem moved_share (e : (active W m).Nonempty) :
    1 / (Nat.card X:ℝ)^m ≤ fraction W m := by
  haveI : Nonempty ↥(active W m) := e.to_subtype
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_pos (α := ↥(active W m))

theorem retained_witness (u : W ≤ H) (f : Retains H K A ρ)
    (move : (active W m).Nonempty) (mj : m ≤ j) (loss : A * ρ^j < 1/(Nat.card X:ℝ)^m) :
    ∃ P : Set (Row X j), PreservesRows H P ∧
      ∃ v ∈ P, v ∈ active W j ∧ K ≤ (reproduced H P).comap (putAt v.val) := by
  obtain ⟨P,hP,hK,q⟩ := f j
  have w := lt_of_le_of_lt ((loss_mono u (P := P)).trans q)
    (loss.trans_le ((moved_share move).trans (fraction_mono W mj)))
  have b : onForest W P > 0 := by linarith only [w]
  have n : (active W j ∩ P).Nonempty := by
    by_contra! g
    simp [onForest,g] at b
  obtain ⟨v,hv,h⟩ := n
  exact ⟨P,hP,v,h,hv,hK v h⟩

end BranchCode
end

#print axioms BranchCode.choose_forest_level
#print axioms BranchCode.moved_share
#print axioms BranchCode.retained_witness
