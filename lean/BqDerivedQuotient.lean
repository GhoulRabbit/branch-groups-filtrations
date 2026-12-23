import BqDerivedLinear
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable {N : Sg X} {p q C : ℕ}

/-- Least step at which all commutators land in the kernel. -/
def FirstKill (H N : Sg X) (r : ℕ) : Prop :=
  derivedAt H r ≤ N ∧ ∀ j < r, ¬ derivedAt H j ≤ N

theorem exists_kill [Nonempty X] (T : System G K c)
    (root : tower j (picture G 1) ≤ ⊥)
    (R : Kernel G H) (S : Kernel G N) :
    ∃ r, FirstKill H N r := by
  obtain ⟨m,hm⟩ := reaches_kernel T root S
  have a : ∃ r, derivedAt H r ≤ N := ⟨m,(derived_mono R.sub m).trans hm⟩
  exact ⟨Nat.find a,Nat.find_spec a,fun _ h => Nat.find_min a h⟩

variable [Finite X] [Nonempty X]

theorem kill_bounds (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (R : Kernel G H) (S : Kernel G N) (e : FirstKill H N r)
    (lin : ∀ z : ℕ, q*z ≤ p*increase H z + C ∧ p*increase H z ≤ q*z + C) :
    p*(dval N-dval H) ≤ q*r+C ∧ q*r ≤ p*(dval N-dval H)+C+p*(1+t)+q := by
  have sn := at_dval T hd S
  have a := depth_mono e.1 (at_track T hd dt R r) sn
  have d : dval N - dval H ≤ increase H r := Nat.sub_le_sub_right a _
  refine ⟨(Nat.mul_le_mul_left p d).trans (lin r).2,?_⟩
  cases r with
  | zero => simp
  | succ z =>
    have no : track H z < dval N + 1 + t := by
      by_contra! b
      apply e.2 z (by omega)
      exact (le_inf (series_kernel T dt R z).sub
        ((at_track T hd dt R z).fixes.trans (level_le b))).trans (sandwich T S sn dt)
    have b : increase H z ≤ dval N - dval H + (1+t) := by unfold increase;omega
    have d := (lin z).1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left p b) _)
    rw [Nat.mul_add] at d
    rw [Nat.mul_succ]
    omega

theorem quotient_steps (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (root : tower j (picture G 1) ≤ ⊥) :
    ∃ p q M : ℕ, 0 < p ∧ 0 < q ∧ ∀ ⦃H N : Sg X⦄, Kernel G H → Kernel G N →
      ∃ r, FirstKill H N r ∧ p*(dval N-dval H) ≤ q*r+M ∧ q*r ≤ p*(dval N-dval H)+M := by
  obtain ⟨i,p,q,hp,hq,st⟩ := common_stride T hd dt root
  obtain ⟨C,f⟩ := uniform_tracks T hd dt hp st
  refine ⟨p,q,C+p*(1+t)+q,hp,hq,?_⟩
  intro H N R S
  obtain ⟨r,hr⟩ := exists_kill T root R S
  have b := kill_bounds T hd dt R S hr (f R)
  exact ⟨r,hr,by omega,by omega⟩

end BranchCode
end

#print axioms BranchCode.exists_kill
#print axioms BranchCode.kill_bounds
#print axioms BranchCode.quotient_steps
