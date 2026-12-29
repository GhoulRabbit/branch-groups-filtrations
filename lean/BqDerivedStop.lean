import BqDerivedAlternative
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X]

theorem bounded_stop (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H)
    (no : ¬ Descends H) : Stops H := by
  unfold Descends at no
  push Not at no
  obtain ⟨m,h⟩ := no
  have low (z : ℕ) : G ⊓ level X (m+t) ≤ derivedAt H z := by
    have q := at_track T hd dt R z
    have lt : track H z < m := lt_of_not_ge (mt (exact_depth q m).mpr (h z))
    exact (inf_le_inf_left G (level_le (by omega))).trans
      (sandwich T (series_kernel T dt R z) q dt)
  let f := fun z => (picture (derivedAt H z) (m+t) : Set (Equiv.Perm (Row X (m+t))))
  obtain ⟨i,p,hp,eq⟩ := two_stages f
  have e : picture (derivedAt H i) (m+t) = picture (derivedAt H (i+p)) (m+t) :=
    SetLike.coe_injective eq
  have u := determined_by_row (series_kernel T dt R i).sub
    (series_kernel T dt R (i+p)).sub (low (i+p)) e.le
  have cl := R.closed T.complete
  exact ⟨i,le_antisymm (later_le cl (by omega)) (u.trans (later_le cl (by omega)))⟩

theorem stops_iff (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) :
    Stops H ↔ ¬ Descends H := by
  refine ⟨?_,bounded_stop T hd dt R⟩
  rintro ⟨i,hs⟩ d
  have eq (m : ℕ) : derivedAt H (i+m) = derivedAt H i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.add_succ,derivedAt,ih]
      exact hs
  have q := at_track T hd dt R i
  have no := (exact_depth q (track H i + 1)).not.mpr (by omega)
  obtain ⟨m,b⟩ := d (track H i + 1)
  apply no
  rw [← eq m]
  exact (later_le (R.closed T.complete) (Nat.le_add_left m i)).trans b

end BranchCode
end

#print axioms BranchCode.bounded_stop
#print axioms BranchCode.stops_iff
