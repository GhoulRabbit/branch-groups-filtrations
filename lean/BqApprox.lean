import BqCutSize
import BqPush
import BqRelative
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable [Finite X] [Nonempty X] {N : Sg X} {l a : ℕ}

theorem cut_cost (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {u : Row X l} {b : Aut X} (hb : b ∈ K) (move : act b u.val ≠ u.val)
    (H : Sg X) (R : Kernel G N) (q : Detected N k) (lk : l ≤ k)
    (en : j + l*a ≤ k) :
    let e := coeff (Nat.card X) l c t (bits (letters X)) *
      factor (Nat.card X) l ^ a * mass N G
    fraction H j * mass N G - e ≤ mass N (cutAt G H j) ∧
    mass N (cutAt G H j) ≤ fraction H j * mass N G + e := by
  obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
  rw [h] at lk q
  have p : 0 < (Nat.card X:ℝ) := by exact_mod_cast Nat.card_pos
  have e : 0 ≤ factor (Nat.card X) l ^ a * (Nat.card X:ℝ)^j :=
    mul_nonneg (pow_nonneg (factor_pos hd (moved_length move)).le _) (by positivity)
  have g : fraction H j * (Nat.card X:ℝ)^j = (Nat.card (active H j):ℝ) :=
    div_mul_cancel₀ _ (pow_pos p _).ne'
  have inc : Includes (active H j) (hull ⁅K,K⁆) (cutAt G H j) :=
    fun v hv x hx => cut_in T H j _ hv _ (T.closed (hull_mono (der_le K) hx))
  exact cylinder_error T R hd dt hb move q (cut_le G H j) (cut_le G H j) (seed X j)
    inc (cut_out G H j) lk (a := a) (by omega)
    (α := fraction H j) (by unfold fraction;positivity) (fraction_le _ _)
    (by rw [sub_mul,g];exact sub_le_self _ e)
    (by rw [add_mul,g];exact le_add_of_nonneg_right e)

theorem cut_precise (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (H : Sg X) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N : Sg X, Kernel G N → Detected N k →
      fraction H j * mass N G - ε * mass N G ≤ mass N (cutAt G H j) ∧
      mass N (cutAt G H j) ≤ fraction H j * mass N G + ε * mass N G := by
  obtain ⟨l,u,b,hb,move⟩ := T.mover hd
  have ht := factor_range hd (moved_length move)
  let C := coeff (Nat.card X) l c t (bits (letters X))
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one
    (coeff_one hd _ _ _ (bits_nonneg (letters_pos X).ne'))
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) ht.2
  have small : C * factor (Nat.card X) l ^ a ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hc).mp ha).le
  refine ⟨j+l*a+l,?_⟩
  intro k hk N R q
  have r := cut_cost T hd dt hb move H R q (by omega) (j := j) (a := a) (by omega)
  have e := mul_le_mul_of_nonneg_right small (mass_ge R le_rfl)
  exact ⟨(sub_le_sub_left e _).trans r.1,r.2.trans (add_le_add_right e _)⟩

end BranchCode
end

#print axioms BranchCode.cut_cost
#print axioms BranchCode.cut_precise
