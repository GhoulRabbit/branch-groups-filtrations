import BqUniformCut
import BqLimits
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

open Filter Topology

inductive Below (H : Sg X) : Sg X → Prop
  | refl : Below H H
  | step {V W : Sg X} (up : Below H V) (incl : W ≤ V) (stable : Stable V W) : Below H W

variable [Finite X] [Nonempty X]

theorem by_steps (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (u : H ≤ G) (z : Saturated G H)
    (ch : Below H W) : W ≤ G ∧ Saturated G W := by
  induction ch with
  | refl => exact ⟨u,z⟩
  | step _ j h ih => exact ⟨j.trans ih.1,ih.2.down T hd dt ih.1 j h⟩

theorem deep_of_big (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : Sg X, Kernel G N → B ≤ mass N G →
      ∃ k ≥ r, Detected N k := by
  let A := (Nat.card X:ℝ)^(t+1)*bits (letters X)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (bits_nonneg (letters_pos X).ne')
  refine ⟨A*(Nat.card X:ℝ)^r+1,by positivity,?_⟩
  intro N R hi
  obtain ⟨k,h⟩ := R.detected T hd
  refine ⟨k,?_,h⟩
  by_contra! e
  have q := (upper_growth T R hd dt h).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (base_unit hd) e.le) hA)
  unfold A at hi
  linarith only [hi,q]

/-- A single threshold works for all open normal quotients, not just a chosen chain. -/
def UniformAt (G H : Sg X) (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ N : Sg X, Kernel G N → B ≤ mass N G →
    |mass N H / mass N G - α| < ε

theorem support_formula (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (u : H ≤ G) (z : Saturated G H)
    (ch : Below H W) : UniformAt G W (supportMass W) := by
  intro ε he
  obtain ⟨i,p⟩ := by_steps T hd dt u z ch
  obtain ⟨r,hr⟩ := uniform_depth_sat T hd dt i p (half_pos he)
  obtain ⟨B,hB,d⟩ := deep_of_big T hd dt r
  refine ⟨B,hB,?_⟩
  intro N R h
  obtain ⟨k,hk,q⟩ := d N R h
  obtain ⟨a,b⟩ := hr k hk N R q
  have t := lt_of_lt_of_le hB h
  rw [abs_lt]
  constructor
  · linarith only [he,(le_div_iff₀ t).mpr a]
  · linarith only [he,(div_le_iff₀ t).mpr b]

theorem UniformAt.strong (T : System G K c) (hd : 2 ≤ Nat.card X) {N : ℕ → Sg X}
    (f : Filtration G N) {α : ℝ} (u : UniformAt G W α) : Strong N G W α := by
  have grow : Tendsto (fun i => mass (N i) G) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (index_growth T hd f))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨B,_,e⟩ := u _ he
  filter_upwards [tendsto_atTop.mp grow B] with i hi
  rw [Real.dist_eq]
  exact e _ (f.normal i) hi

/-- Subnormal support theorem for a regular branch system with finitely generated K. -/
theorem support_subnormal (T : System G K c) (hd : 2 ≤ Nat.card X)
    {r : ℕ} (f : Fin r → K) (gen : Generates f) (u : H ≤ G) (z : Saturated G H)
    (ch : Below H W) :
    UniformAt G W (supportMass W) ∧
    ∀ N : ℕ → Sg X, Filtration G N → Strong N G W (supportMass W) := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  have a := support_formula T hd dt u z ch
  exact ⟨a,fun _ e => a.strong T hd e⟩

end BranchCode
end

#print axioms BranchCode.by_steps
#print axioms BranchCode.deep_of_big
#print axioms BranchCode.support_formula
#print axioms BranchCode.UniformAt.strong
#print axioms BranchCode.support_subnormal
