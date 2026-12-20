import BqEstimate
import BqRate
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

open Filter Topology

def supportMass (H : Sg X) : ℝ := ⨆ n, fraction H n

def Saturated (G H : Sg X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    err G H m ≤ ε * (Nat.card X:ℝ)^m

variable [Finite X] [Nonempty X]

theorem fraction_cap (H : Sg X) (n : ℕ) : fraction H n ≤ supportMass H :=
  le_ciSup (f := fraction H) ⟨1,by rintro _ ⟨k,rfl⟩; exact fraction_le H k⟩ n

theorem approx (H : Sg X) :
    Tendsto (fraction H) atTop (𝓝 (supportMass H)) :=
  tendsto_atTop_ciSup (fraction_mono H) ⟨1,by rintro _ ⟨k,rfl⟩; exact fraction_le H k⟩

theorem sup_gap (H : Sg X) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (supportMass H - fraction H j) * A ≤ ε := by
  have z := ((tendsto_const_nhds (x := supportMass H)).sub (approx H)).mul_const A
  rw [sub_self,zero_mul] at z
  exact (z.eventually (gt_mem_nhds hε)).mono (fun _ h => le_of_lt h)

omit [Nonempty X] [Finite X] in
theorem cut_small (hd : 2 ≤ Nat.card X) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in atTop, cutRate X t s ≤ ε := by
  have h : 1 < (Nat.card X:ℝ) := lt_of_lt_of_le one_lt_two (real_base hd)
  have a := tendsto_pow_atTop_atTop_of_one_lt h
  have f := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (Nat.card X:ℝ)^t * bits (letters X))
  exact ((f.div_atTop a).eventually (gt_mem_nhds hε)).mono fun _ e => le_of_lt e

omit [Nonempty X] [Finite X] in
theorem Saturated.scale {Y : Type} {G H : Sg Y} (q : Saturated G H) {ε : ℝ}
    (hε : 0 < ε) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ m in atTop, A * err G H m ≤ ε * (Nat.card Y:ℝ)^m := by
  have p : 0 < A+1 := by linarith
  apply (q _ (div_pos hε p)).mono
  intro m hm
  have e := mul_le_mul_of_nonneg_left hm hA
  rw [← mul_assoc] at e
  refine e.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ (A+1)*(ε/(A+1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ _ p.ne'

theorem Saturated.down (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (u : H ≤ G) (w : W ≤ H)
    (h : Stable H W) (z : Saturated G H) : Saturated G W := by
  intro ε hε
  have ep : 0 < ε/3 := by positivity
  obtain ⟨j,hj⟩ := (sup_gap W (bits (letters X)) ep).exists
  obtain ⟨s,hs⟩ := (cut_small hd t ep).exists
  have a : 0 ≤ liftRate W K j s := by
    have p : 0 ≤ width (picture K s) := ln_pos _
    have t := bits_two
    unfold liftRate
    positivity
  filter_upwards [z.scale ep a,eventually_ge_atTop (j+s)] with m hm big
  have q := row_estimate T hd dt u w h j s m big
  have b := row_cost hd G m
  have d := pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.card X)) m
  have bc : (supportMass W - fraction W j) * ln (picture G m) ≤ ε/3 * (Nat.card X:ℝ)^m := by
    refine (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (fraction_cap _ _))).trans ?_
    rw [mul_comm ((Nat.card X:ℝ)^m),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hj d
  unfold err
  linarith only [q,hm,bc,mul_le_mul_of_nonneg_right hs d,
    mul_le_mul_of_nonneg_right (fraction_cap W m) (ln_pos (picture G m))]

theorem root_sat (G : Sg X) : Saturated G G := by
  intro ε he
  refine Eventually.of_forall fun m => ?_
  unfold err
  have u := mul_le_mul_of_nonneg_right (fraction_le G m) (ln_pos (picture G m))
  rw [one_mul] at u
  exact (sub_nonpos.mpr u).trans (by positivity)

end BranchCode
end

#print axioms BranchCode.fraction_cap
#print axioms BranchCode.approx
#print axioms BranchCode.sup_gap
#print axioms BranchCode.cut_small
#print axioms BranchCode.Saturated.scale
#print axioms BranchCode.Saturated.down
#print axioms BranchCode.root_sat
