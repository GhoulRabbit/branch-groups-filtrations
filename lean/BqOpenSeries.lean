import BqDerivedStop
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

/-- The length assertion restricted to open normal subgroups with soluble
finite images. The quotient kernel is arbitrary. -/
def OnDescending (G : Sg X) (p q : ℕ) (C : ℝ) : Prop :=
  ∀ ⦃H N : Sg X⦄, Kernel G H → Descends H → Kernel G N →
    ∃ r : ℕ, FirstKill H N r ∧
    (∀ ⦃P : Type⦄ [Group P] (φ : H →* P), Realizes N φ → ExactLength P r) ∧
    |(q:ℝ)*r - (p:ℝ) * max (gauge G N - gauge G H) 0| ≤ C

variable [Finite X] [Nonempty X]

theorem open_series_at (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) :
    ∃ (i p q : ℕ) (C : ℝ), 0 < p ∧ 0 < q ∧ 0 ≤ C ∧
    (∀ ⦃H : Sg X⦄, Kernel G H →
      (Stops H ↔ ¬ Descends H) ∧
      (Descends H → Stride H i p q) ∧ (Stops H → Stride H i p 0)) ∧
    OnDescending G p q C := by
  obtain ⟨i,p,q,hp,hq,st⟩ := all_speeds T hd dt
  obtain ⟨B,f⟩ := fixed_increase T hd dt (i+p)
  obtain ⟨A,hA,sc⟩ := read_scale T hd dt
  let L := q*(i+p)+p*B
  let M := L+p*(1+t)+q
  refine ⟨i,p,q,(M:ℝ)+p*(2*A),hp,hq,by positivity,?_,?_⟩
  · intro H R
    have eq := stops_iff T hd dt R
    exact ⟨eq,(st R).1,fun z => (st R).2 (eq.mp z)⟩
  intro H N R h S
  have lin (z : ℕ) : q*z ≤ p*increase H z+L ∧ p*increase H z ≤ q*z+L := by
    have m := stride_control hp ((st R).1 h) (track_mono T hd dt R) (f R) z
    unfold L
    omega
  have a := reach_open T.complete R.sub h S
  let r := Nat.find a
  have hr : FirstKill H N r := ⟨Nat.find_spec a,fun _ h' => Nat.find_min a h'⟩
  have b := kill_bounds T hd dt R S hr lin
  refine ⟨r,hr,fun _ _ _ e => first_length R.sub T.complete S e hr,?_⟩
  exact measured_gap (sc S) (sc R) (by unfold M;omega) (by unfold M;omega)

theorem open_series (T : System G K c) (hd : 2 ≤ Nat.card X)
    {l : ℕ} (f : Fin l → K) (gen : Generates f) :
    ∃ (i p q : ℕ) (C : ℝ), 0 < p ∧ 0 < q ∧ 0 ≤ C ∧
    (∀ ⦃H : Sg X⦄, Kernel G H →
      (Stops H ↔ ¬ Descends H) ∧
      (Descends H → Stride H i p q) ∧ (Stops H → Stride H i p 0)) ∧
    OnDescending G p q C := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  exact open_series_at T hd dt

end BranchCode
end

#print axioms BranchCode.open_series_at
#print axioms BranchCode.open_series
