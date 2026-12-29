import BqRetained
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Finite X] [Nonempty X] {P : Set (Row X j)} {A ρ : ℝ}

theorem tight_system (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (r : ℕ) :
    System G (derivedAt K r) (c+1+t+track K r) := by
  have R : Kernel G K := ⟨T.sub,T.stable,c,T.deep⟩
  have h := sandwich T (series_kernel T dt R r) (at_track T hd dt R r) dt
  exact { derived_depth T dt r with
    deep := (inf_le_inf_left G (level_le (show track K r+1+t ≤ c+1+t+track K r by omega))).trans h }

theorem counted_share (ch : Steps H r W) (keep : PreservesRows H P)
    (available : ∀ v ∈ P, K ≤ (reproduced H P).comap (putAt v.val)) (z n : ℕ) :
    onForest W P * ((Nat.card X:ℝ)^j * ln (picture (derivedAt K (r+z)) n)) ≤
      ln (picture (derivedAt W z) (j+n)) := by
  have h : 0 < (Nat.card X:ℝ) := by exact_mod_cast Nat.card_pos
  rw [onForest,← mul_assoc,div_mul_cancel₀ _ (pow_pos h _).ne']
  exact retained_count ch keep available z n

/-- Loss of the missing cylinders plus the index of the surviving copies. -/
theorem retained_level (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (ch : Steps H r W) (f : Retains H K A ρ) (j n z : ℕ) :
    fraction W j * ln (picture G (j+n)) - ln (picture (derivedAt W z) (j+n)) ≤
      (cutRate X (c+1+t+track K (r+z)) n + A*ρ^j*unitCost X) * (Nat.card X:ℝ)^(j+n) := by
  obtain ⟨P,hP,hK,loss⟩ := f j
  have b := block_cost (tight_system T hd dt (r+z)) hd j n
  rw [cap_shift] at b
  have a := counted_share ch hP hK z n
  have h := onForest_le W P
  have q := (loss_mono ch.le (P := P)).trans loss
  have green : 0 ≤ onForest W P := by unfold onForest; positivity
  have one := h.trans (fraction_le W j)
  have cut : 0 ≤ cutRate X (c+1+t+track K (r+z)) n * (Nat.card X:ℝ)^(j+n) := by
    have pos := bits_nonneg (letters_pos X).ne'
    unfold cutRate
    positivity
  have u := mul_le_mul_of_nonneg_left b green
  have v := mul_le_mul_of_nonneg_right one cut
  have w := mul_le_mul q (row_cost hd G (j+n)) (ln_pos _) ((sub_nonneg.mpr h).trans q)
  unfold unitCost
  linarith only [u,v,w,a]

end BranchCode
end

#print axioms BranchCode.tight_system
#print axioms BranchCode.counted_share
#print axioms BranchCode.retained_level
