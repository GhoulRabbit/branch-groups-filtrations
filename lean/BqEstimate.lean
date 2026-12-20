import BqNormalSum
import BqLevel
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable [Finite X] [Nonempty X]

def cutRate (X : Type) (t s : ℕ) : ℝ :=
  (Nat.card X:ℝ)^t * bits (letters X) / (Nat.card X:ℝ)^s

def liftRate (W K : Sg X) (j s : ℕ) : ℝ :=
  (Nat.card (active W j):ℝ) * (1 + width (picture K s) / bits 2)

theorem scale_move (W : Sg X) (j b : ℕ) :
    fraction W j * (Nat.card X:ℝ)^(j+b) =
      (Nat.card (active W j):ℝ) * (Nat.card X:ℝ)^b := by
  have p : 0 < (Nat.card X:ℝ) := by exact_mod_cast Nat.card_pos
  rw [fraction,pow_add,← mul_assoc,div_mul_cancel₀ _ (pow_pos p _).ne']

theorem cap_shift (X : Type) [Finite X] [Nonempty X] (t n s : ℕ) :
    (Nat.card X:ℝ)^(n+t)*bits (letters X) =
      cutRate X t s * (Nat.card X:ℝ)^(n+s) := by
  have p : 0 < (Nat.card X:ℝ) := by exact_mod_cast Nat.card_pos
  rw [cutRate,pow_add,pow_add,mul_left_comm (_ / _) _ _,div_mul_cancel₀ _ (pow_pos p _).ne']
  ring

theorem row_estimate (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (u : H ≤ G) (w : W ≤ H)
    (h : Stable H W) (j s m : ℕ) (big : j+s ≤ m) :
    fraction W j * ln (picture G m) - ln (picture W m) ≤
      cutRate X t s * (Nat.card X:ℝ)^m + liftRate W K j s * err G H m := by
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le big
  have eq : m = j+(b+s) := by omega
  rw [eq]
  have q := from_slots T u w h j b s
  rw [drop_loss,show ⁅picture K s,picture K s⁆ = picture (hull ⁅K,K⁆) s by
    rw [pic_closure,picture,picture,Subgroup.map_commutator]] at q
  have z := block_cost (derived_system T dt) hd (j+b) s
  rw [cap_shift,add_assoc] at z
  have e0 : 0 ≤ fraction W j := by unfold fraction; positivity
  have a := mul_le_mul_of_nonneg_left z e0
  rw [mul_add,← mul_assoc,scale_move] at a
  have nn : 0 ≤ cutRate X t s * (Nat.card X:ℝ)^(j+(b+s)) := by
    have h0 := bits_nonneg (letters_pos X).ne'
    unfold cutRate
    positivity
  unfold liftRate
  linarith only [a,q,mul_le_mul_of_nonneg_right (fraction_le W j) nn]

end BranchCode
end

#print axioms BranchCode.scale_move
#print axioms BranchCode.cap_shift
#print axioms BranchCode.row_estimate
