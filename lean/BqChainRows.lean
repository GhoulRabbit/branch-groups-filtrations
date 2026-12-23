import BqDerivedDepth
import BqEstimate
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

/-- A subnormal chain with a specified number of inclusions, allowing equality. -/
inductive Steps (H : Sg X) : ℕ → Sg X → Prop
  | base : Steps H 0 H
  | next {W V : Sg X} {r : ℕ} (up : Steps H r V) (incl : W ≤ V)
      (stable : Stable V W) : Steps H (r+1) W

theorem Steps.le (q : Steps H r W) : W ≤ H := by
  induction q with
  | base => exact le_rfl
  | next _ h _ ih => exact h.trans ih

variable [Finite X]

/-- Each commutator uses the same witness at the bottom of the chain. -/
theorem Steps.take (ch : Steps H r W) {v : Row X j} (a : v ∈ active W j) :
    tower r (portion K H v b s) ≤ picture W (j+(b+s)) := by
  induction ch with
  | base => exact inf_le_right
  | @next W V r q h stable ih =>
    have sub : tower r (portion K H v b s) ≤ portion K V v b s :=
      le_inf ((tower_le _ _).trans inf_le_left) (ih (active_mono h j a))
    exact (Subgroup.commutator_mono sub sub).trans (takes_derived stable a)

theorem tower_off (v : Row X j) (x : Equiv.Perm (Row X (j+(b+s))))
    (hx : x ∈ tower r (portion K H v b s))
    (u : Row X (j+(b+s))) (e : parent j u ≠ v) : x u = u := by
  obtain ⟨f,rfl⟩ := ((tower_le _ _) hx).1
  obtain ⟨z,hz⟩ := parent_eq u
  calc
    panel v f u = panel v f (join (parent j u) z) := congrArg _ hz
    _ = join (parent j u) z := panel_off (Ne.symm e) f z
    _ = u := hz.symm

variable [Nonempty X]

omit [Nonempty X] in
theorem tower_parts (W : Sg X) (j m z : ℕ) {p : ℝ}
    (h : ∀ v ∈ active W j, ∃ V ≤ tower z (picture W (j+m)),
      p ≤ ln V ∧ ∀ g ∈ V, ∀ x, parent j x ≠ v → g x = x) :
    (Nat.card (active W j) : ℝ) * p ≤ ln (tower z (picture W (j+m))) := by
  letI := Fintype.ofFinite (Row X j)
  have a := sum_parts (tower z (picture W (j+m))) (parent j) (active W j).toFinset
    (a := p) (fun i hi => h i (by simpa using hi))
  rw [Set.toFinset_card,← Nat.card_eq_fintype_card] at a
  exact a

theorem slots_series (T : System G K c) (u : H ≤ G) (ch : Steps H r W) (j b s z : ℕ) :
    (Nat.card (active W j):ℝ) *
      ((Nat.card X:ℝ)^b * ln (picture (derivedAt K (r+z)) s) -
        err G H (j+(b+s)) * (1 + width (picture K s) / bits 2)) ≤
      ln (tower z (picture W (j+(b+s)))) := by
  apply tower_parts
  intro v hv
  refine ⟨tower (r+z) (portion K H v b s),?_,?_,tower_off v⟩
  · rw [tower_add]
    exact tower_mono _ (ch.take hv)
  have sub := plant_roof (b := b) (s := s) T (active_mono ch.le j hv)
  have q := slice_tower (r+z) _ (plant_inj v) _ (local_err T u sub)
  rw [row_card,Nat.cast_pow,tower_width,tower_picture] at q
  exact q

/-- Finite-level bound with no support or saturation parameters for the intermediate groups. -/
theorem chain_rows (T : System G K c) (hd : 2 ≤ Nat.card X)
    (j s m z : ℕ) (dt : System G (derivedAt K (r+z)) (c+t)) (u : H ≤ G) (ch : Steps H r W) (big : j+s ≤ m) :
    fraction W j * ln (picture G m) - ln (picture (derivedAt W z) m) ≤
      cutRate X (c+t) s * (Nat.card X:ℝ)^m + liftRate W K j s * err G H m := by
  obtain ⟨b,e⟩ := Nat.exists_eq_add_of_le big
  have eq : m = j+(b+s) := by omega
  rw [eq]
  have q := slots_series T u ch j b s z
  rw [tower_picture] at q
  have cost := block_cost dt hd (j+b) s
  rw [cap_shift,add_assoc] at cost
  have e0 : 0 ≤ fraction W j := by unfold fraction; positivity
  have a := mul_le_mul_of_nonneg_left cost e0
  rw [mul_add,← mul_assoc,scale_move] at a
  have nn : 0 ≤ cutRate X (c+t) s * (Nat.card X:ℝ)^(j+(b+s)) := by
    have h0 := bits_nonneg (letters_pos X).ne'
    unfold cutRate
    positivity
  unfold liftRate
  linarith only [a,q,mul_le_mul_of_nonneg_right (fraction_le W j) nn]

end BranchCode
end

#print axioms BranchCode.Steps.le
#print axioms BranchCode.Steps.take
#print axioms BranchCode.tower_off
#print axioms BranchCode.tower_parts
#print axioms BranchCode.slots_series
#print axioms BranchCode.chain_rows
