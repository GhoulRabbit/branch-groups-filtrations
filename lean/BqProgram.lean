import BqLimits
noncomputable section
open scoped Classical
open Filter Topology
namespace BranchCode

abbrev Tape := ℕ → Bool

def quiet (n : ℕ) (u : Tape) : Prop := ∀ i < n, u i = false

def sameTape (n : ℕ) (u v : Tape) : Prop := ∀ i < n, u i = v i

/-- m is the total remaining mass and t bounds the remaining mass of tests.
At a test, an earlier selection may cause activity even when the new bit is false. -/
structure Scheme (m t w : ℕ → ℝ) (F : ℕ → Tape → ℝ) : Prop where
  init : ∀ u, F 0 u = 0
  causal : ∀ n u v, sameTape n u v → F n u = F n v
  nonneg : ∀ n, 0 ≤ t n
  split : ∀ n, m n = w n + m (n+1)
  slack : ∀ n, w n + t (n+1) ≤ m (n+1)
  on : ∀ n u, u n = true → F (n+1) u = F n u + w n
  off : ∀ n u, u n = false → F n u ≤ F (n+1) u ∧
    F (n+1) u ≤ F n u + (t n - t (n+1))
  still : ∀ n u, quiet n u → F n u = 0
  small : Tendsto m atTop (𝓝 0)

variable {m t w : ℕ → ℝ} {F : ℕ → Tape → ℝ} {α : ℝ}

def Within (m t : ℕ → ℝ) (F : ℕ → Tape → ℝ) (α : ℝ) (n : ℕ) (u : Tape) :=
  F n u ≤ α ∧ α ≤ F n u + m n ∧ (quiet n u ∨ F n u + t n ≤ α)

theorem step (S : Scheme m t w F) (n : ℕ) {u : Tape}
    (h : Within m t F α n u) :
    ∃ v, sameTape n u v ∧ Within m t F α (n+1) v := by
  let v : Tape := Function.update u n (decide (F n u + w n + t (n+1) ≤ α))
  have e : sameTape n u v := by
    intro i hi
    simp [v, hi.ne]
  refine ⟨v,e,?_⟩
  have z := S.causal n u v e
  obtain ⟨a,b,c⟩ := h
  by_cases g : F n u + w n + t (n+1) ≤ α
  · have p : v n = true := by simp [v,g]
    unfold Within
    rw [S.on n v p,← z]
    exact ⟨by linarith [S.nonneg (n+1)],by linarith [S.split n],Or.inr g⟩
  · have p : v n = false := by simp [v,g]
    obtain ⟨l,r⟩ := S.off n v p
    have high : α ≤ F (n+1) v + m (n+1) := by linarith [S.slack n]
    rcases c with c|c
    · have d : quiet (n+1) v := by
        intro i hi
        by_cases s : i = n
        · exact s.symm ▸ p
        · have o : i < n := by omega
          exact (e i o).symm.trans (c i o)
      exact ⟨by rw [S.still _ _ d];rwa [S.still _ _ c] at a,high,Or.inl d⟩
    · exact ⟨by linarith [S.nonneg (n+1)],high,Or.inr (by linarith)⟩

theorem program (S : Scheme m t w F) (a : 0 ≤ α) (b : α ≤ m 0) :
    ∃ u, ∀ n, Within m t F α n u := by
  let D := fun n : ℕ => {u : Tape // Within m t F α n u}
  let init : D 0 := ⟨fun _ => false,by
    unfold Within
    rw [S.init]
    exact ⟨a,by simpa using b,Or.inl (by intro i hi;omega)⟩⟩
  let next : ∀ n, D n → D (n+1) := fun n p =>
    ⟨(step S n p.property).choose,(step S n p.property).choose_spec.2⟩
  let g : ∀ n, D n := Nat.rec (motive := D) init next
  have stable (n : ℕ) : sameTape n (g n).val (g (n+1)).val := by
    rw [show g (n+1) = next n (g n) from rfl]
    exact (step S n (g n).property).choose_spec.1
  let u : Tape := fun i => (g (i+1)).val i
  refine ⟨u,fun n => ?_⟩
  have q : sameTape n u (g n).val := by
    intro i hi
    show (g (i+1)).val i = (g n).val i
    induction n,hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (stable n i hn)
  obtain ⟨a',b',c'⟩ := (g n).property
  unfold Within
  rw [S.causal _ _ _ q]
  exact ⟨a',b',c'.imp_left fun h i hi => (q i hi).trans (h i hi)⟩

theorem every_target (S : Scheme m t w F) (a : 0 ≤ α) (b : α ≤ m 0) :
    ∃ u, Tendsto (fun n => F n u) atTop (𝓝 α) := by
  obtain ⟨u,h⟩ := program S a b
  refine ⟨u,?_⟩
  have l : Tendsto (fun n => α - m n) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α) (f := (atTop : Filter ℕ))).sub S.small
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun n => by linarith [(h n).2.1]) (fun n => (h n).1)

end BranchCode
end

#print axioms BranchCode.step
#print axioms BranchCode.program
#print axioms BranchCode.every_target
