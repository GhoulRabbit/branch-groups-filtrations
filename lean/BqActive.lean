import BqRowImage
import BqEntropy
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable [Finite X] [Nonempty X]

def roof (G H : Sg X) (n : ℕ) : Subgroup (Equiv.Perm (Row X n)) :=
  letI := Fintype.ofFinite (Row X n)
  part (picture G n) (active H n).toFinset

def err (G H : Sg X) (n : ℕ) :=
  fraction H n * ln (picture G n) - ln (picture H n)

omit [Nonempty X] in
theorem roof_iff {g : Equiv.Perm (Row X n)} :
    g ∈ roof G H n ↔ g ∈ picture G n ∧ ∀ v ∉ active H n, g v = v := by
  letI := Fintype.ofFinite (Row X n)
  change (_ ∧ ∀ i ∉ (active H n).toFinset, g i = i) ↔ _
  simp

omit [Nonempty X] in
theorem roof_inc (u : H ≤ G) (n : ℕ) : picture H n ≤ roof G H n := by
  rintro _ ⟨g,h,rfl⟩
  rw [roof_iff]
  refine ⟨⟨_,u h,rfl⟩,fun v hv => Subtype.ext (by_contra fun e => hv ⟨_,h,e⟩)⟩

theorem roof_max (T : System G K c) (H : Sg X) (n : ℕ) :
    ln (roof G H n) ≤ fraction H n * ln (picture G n) := by
  letI := Fintype.ofFinite (Row X n)
  have q := moved_bound (row_transitive (n := n) T)
    (show roof G H n ≤ picture G n from fun _ e => (roof_iff.mp e).1)
    (active H n).toFinset (fun _ h i hi =>
      (roof_iff.mp h).2 i (by simpa using hi))
  rw [← Nat.card_eq_fintype_card,row_card,Set.toFinset_card,
    ← Nat.card_eq_fintype_card,Nat.cast_pow] at q
  have pos : 0 < (Nat.card X : ℝ) := by exact_mod_cast Nat.card_pos
  rw [fraction,div_mul_eq_mul_div,le_div_iff₀ (pow_pos pos _),mul_comm]
  exact q

theorem err_pos (T : System G K c) (u : H ≤ G) (n : ℕ) :
    0 ≤ err G H n :=
  sub_nonneg.mpr ((ln_mono (roof_inc u n)).trans (roof_max T H n))

theorem local_err (T : System G K c) (u : H ≤ G)
    {D : Subgroup (Equiv.Perm (Row X n))} (h : D ≤ roof G H n) :
    ln D - ln (D ⊓ picture H n) ≤ err G H n := by
  unfold err
  linarith only [ln_pair h (roof_inc u n),roof_max T H n]

end BranchCode
end

#print axioms BranchCode.roof_iff
#print axioms BranchCode.roof_inc
#print axioms BranchCode.roof_max
#print axioms BranchCode.err_pos
#print axioms BranchCode.local_err
