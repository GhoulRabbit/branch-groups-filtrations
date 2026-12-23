import BqSlice
noncomputable section
open scoped Classical
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {M P I : Type} [Group M] [Group P]

/-- The derived series taken in the original ambient group. -/
def tower : ℕ → Subgroup M → Subgroup M
  | 0, V => V
  | r+1, V => ⁅tower r V,tower r V⁆

theorem tower_le (r : ℕ) (V : Subgroup M) : tower r V ≤ V := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [tower,← Subgroup.map_subtype_commutator]
    exact (Subgroup.map_subtype_le _).trans ih

theorem tower_mono (r : ℕ) {U V : Subgroup M} (h : U ≤ V) : tower r U ≤ tower r V := by
  induction r with
  | zero => exact h
  | succ r ih => exact Subgroup.commutator_mono ih ih

theorem tower_map (f : M →* P) (r : ℕ) (V : Subgroup M) :
    (tower r V).map f = tower r (V.map f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [tower,Subgroup.map_commutator,ih,tower]

theorem tower_add (a b : ℕ) (V : Subgroup M) :
    tower (a+b) V = tower b (tower a V) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,tower,ih,tower]

def deficit (r : ℕ) (V : Subgroup M) := ln V - ln (tower r V)

variable (r : ℕ)

theorem deficit_nonneg [Finite M] (V : Subgroup M) : 0 ≤ deficit r V :=
  sub_nonneg.mpr (ln_mono (tower_le r V))

theorem deficit_cut [Finite M] [Finite P] (f : M →* P) (V : Subgroup M) :
    deficit r V ≤ deficit r (f.ker ⊓ V) + deficit r (V.map f) := by
  have h : tower r (f.ker ⊓ V) ≤ f.ker ⊓ tower r V :=
    le_inf ((tower_le _ _).trans inf_le_left) (tower_mono _ inf_le_right)
  have w := ln_cut f (tower r V)
  rw [tower_map] at w
  unfold deficit
  linarith only [ln_mono h,w,ln_cut f V]

theorem deficit_one [Finite P] (V : Subgroup P) :
    deficit r V * bits 2 ≤ deficit r (⊤ : Subgroup P) * bits 2 + (width P - ln V) * width P := by
  by_cases h : V = ⊤
  · simp [h,width]
  have q : deficit r V ≤ width P := (sub_le_self _ (ln_pos _)).trans (ln_mono le_top)
  have wu : 0 ≤ width P := ln_pos _
  linarith only [mul_le_mul_of_nonneg_right q bits_two.le,
    mul_le_mul_of_nonneg_right (gap h) wu,
    mul_nonneg (deficit_nonneg r (⊤ : Subgroup P)) bits_two.le]

/-- The coefficient of the initial logarithmic index is independent of the
number of iterations. The depth occurs only in the loss for a full coordinate. -/
theorem tower_cost [Finite M] [Finite P] (π : I → M →* P) (s : Finset I)
    (V : Subgroup M) (sep : ∀ x ∈ V, (∀ i ∈ s, π i x = 1) → x = 1) :
    deficit r V * bits 2 ≤ s.card * deficit r (⊤ : Subgroup P) * bits 2 +
      (s.card * width P - ln V) * width P := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    have e : V = ⊥ := eq_bot_iff.mpr (fun x hx =>
      Subgroup.mem_bot.mpr (sep x hx (by simp)))
    have z : tower r (⊥ : Subgroup M) = ⊥ := eq_bot_iff.mpr (tower_le _ _)
    simp [e,deficit,z,ln,bits]
  | @insert i s hi ih =>
    have b : 0 ≤ bits 2 := bits_nonneg (by decide)
    have f := mul_le_mul_of_nonneg_right (deficit_cut r (π i) V) b
    have p := ih ((π i).ker ⊓ V) (by
      intro x hx q
      exact sep x hx.2 (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|u
        · exact hx.1
        · exact q _ u))
    rw [Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    rw [ln_cut (π i) V]
    linarith only [p,f,deficit_one r (V.map (π i))]

theorem slice_tower [Finite P] [Finite I] (f : (I → P) →* M) (hi : Function.Injective f)
    (U : Subgroup M) {δ : ℝ} (hd : ln f.range - ln (f.range ⊓ U) ≤ δ) :
    Nat.card I * ln (tower r (⊤ : Subgroup P)) - δ * (1 + width P / bits 2) ≤
      ln (tower r (f.range ⊓ U)) := by
  letI := Fintype.ofFinite I
  let V := U.comap f
  have e : V.map f = f.range ⊓ U := by rw [Subgroup.map_comap_eq]
  have q : ln V = ln (f.range ⊓ U) := (ln_inj f hi V).symm.trans (congrArg ln e)
  have p : ln (tower r V) = ln (tower r (f.range ⊓ U)) := by
    rw [← ln_inj f hi,tower_map,e]
  have a := tower_cost r (fun i : I => Pi.evalMonoidHom (fun _ : I => P) i) Finset.univ V
    (fun x _ h => funext fun i => h i (Finset.mem_univ _))
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,deficit,deficit,q,p] at a
  rw [ln_region f hi] at hd
  change (_ : ℝ) ≤ (Nat.card I : ℝ) * (width P - _) * _ + _ at a
  have b : 0 ≤ width P := ln_pos _
  apply le_of_mul_le_mul_right _ bits_two
  rw [sub_mul, mul_assoc δ,add_mul,div_mul_cancel₀ _ bits_two.ne']
  linarith only [a,mul_le_mul_of_nonneg_right hd b,mul_le_mul_of_nonneg_right hd bits_two.le]

end BranchCode
end

#print axioms BranchCode.tower_le
#print axioms BranchCode.tower_mono
#print axioms BranchCode.tower_map
#print axioms BranchCode.tower_add
#print axioms BranchCode.deficit_nonneg
#print axioms BranchCode.deficit_cut
#print axioms BranchCode.deficit_one
#print axioms BranchCode.tower_cost
#print axioms BranchCode.slice_tower
