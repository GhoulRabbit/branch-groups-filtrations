import BqChainRates
import BqChainCut
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

def FastDefect (G H : Sg X) (A ρ : ℝ) : Prop :=
  ∀ m : ℕ, err G H m ≤ A * ρ^m * (Nat.card X:ℝ)^m

def FastSupport (W : Sg X) (A ρ : ℝ) : Prop :=
  ∀ m : ℕ, supportMass W - fraction W m ≤ A * ρ^m

def rowCoeff (X : Type) (c : ℕ) (A : ℝ) :=
  (Nat.card X:ℝ)^c * unitCost X + liftCoeff X * A + A * unitCost X

variable [Finite X] {A ρ σ p : ℝ} {a z : ℕ}

theorem rowCoeff_le (X : Type) [Finite X] (c : ℕ) (hA : 0 < A) :
    (Nat.card X:ℝ)^c * unitCost X + liftCoeff X * A ≤ rowCoeff X c A ∧
    A * unitCost X ≤ rowCoeff X c A ∧ 0 ≤ rowCoeff X c A := by
  have h := unitCost_nonneg X
  have hp := liftCoeff_pos X
  unfold rowCoeff
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity),
    by positivity⟩

theorem lift_small [Nonempty X] (hd : 2 ≤ Nat.card X)
    (T : System G K c) (u : H ≤ G) (hA : 0 < A)
    (hh : FastDefect G H A ρ)
    (fade : (Nat.card X:ℝ)^(a+s) * ρ^m ≤ σ^a) :
    liftRate W K a s * err G H m ≤
      liftCoeff X * A * σ^a * (Nat.card X:ℝ)^m := by
  have pos := liftCoeff_pos X
  refine (mul_le_mul (lift_at_le hd W K a s) (hh m) (err_pos T u _) (by positivity)).trans ?_
  calc
    _ = liftCoeff X * A * ((Nat.card X:ℝ)^(a+s) * ρ^m) * (Nat.card X:ℝ)^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left fade (by positivity)) (by positivity)

theorem chain_small [Nonempty X] (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : System G (derivedAt K (r+z)) (c+t)) (u : H ≤ G) (ch : Steps H r W)
    (hA : 0 < A) (hh : FastDefect G H A ρ) (hσ : (Nat.card X:ℝ)⁻¹ ≤ σ)
    (s : ℕ) (h : a+s ≤ m) (cut : t+a ≤ s)
    (fade : (Nat.card X:ℝ)^(a+s) * ρ^m ≤ σ^a) :
    fraction W a * ln (picture G m) - ln (picture (derivedAt W z) m) ≤
      rowCoeff X c A * σ^a * (Nat.card X:ℝ)^m := by
  have q := chain_rows T hd a s m z dt u ch h
  have ps : 0 ≤ σ := le_trans (by positivity) hσ
  have dn : 0 ≤ (Nat.card X:ℝ)^m := by positivity
  have C := mul_le_mul_of_nonneg_right (cut_at_le hd cut c hσ) dn
  have eq := lift_small (W := W) hd T u hA hh fade
  refine q.trans ((add_le_add C eq).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (rowCoeff_le X c hA).1 (by positivity)) dn

end BranchCode
end

#print axioms BranchCode.rowCoeff_le
#print axioms BranchCode.lift_small
#print axioms BranchCode.chain_small
