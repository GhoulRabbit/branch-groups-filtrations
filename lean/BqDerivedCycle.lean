import BqDerivedTracks
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable [Finite X] [Nonempty X]

theorem translate_increase (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (R : Kernel G H) (S : Kernel G W) (h : increase H = increase W) (i : ℕ) :
    increase (derivedAt H i) = increase (derivedAt W i) := by
  funext j
  have x := congrFun h i
  have y := congrFun h (i+j)
  have a := depth_rises T hd dt R i
  have b := depth_rises T hd dt S i
  simp only [increase] at x y
  rw [track_shift T hd dt R, track_shift T hd dt S] at y
  omega

theorem two_stages {Y : Type} [Finite Y] (f : ℕ → Y) :
    ∃ i p : ℕ, 0 < p ∧ f i = f (i+p) := by
  obtain ⟨a,b,h,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with v|v
  · exact ⟨a,b-a,by omega, by rwa [Nat.add_sub_of_le v.le]⟩
  · exact ⟨b,a-b,by omega, by rw [Nat.add_sub_of_le v.le,e]⟩

/-- All open normal subgroups share a common transient and period. -/
theorem cycle_increases (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) :
    ∃ i p : ℕ, 0 < p ∧ ∀ ⦃H : Sg X⦄, Kernel G H →
      increase (derivedAt H i) = increase (derivedAt H (i+p)) := by
  let mark := fun (A : {U : Sg X // Kernel G U}) => profile t (at_dval T hd A.property)
  let rep := fun w : Set.range mark => w.property.choose
  have eq (w : Set.range mark) : mark (rep w) = w.val := w.property.choose_spec
  let table := fun (n : ℕ) (w : Set.range mark) =>
    profile t (at_track T hd dt (rep w).property n)
  obtain ⟨i,p,hp,h⟩ := two_stages table
  refine ⟨i,p,hp,?_⟩
  intro H R
  let w : Set.range mark := ⟨mark ⟨H,R⟩,_,rfl⟩
  have a := equal_increase T hd dt (rep w).property R (eq w)
  have b := fun n => translate_increase T hd dt (rep w).property R a n
  rw [← b i,← b (i+p)]
  exact equal_increase T hd dt (series_kernel T dt (rep w).property i)
    (series_kernel T dt (rep w).property (i+p)) (congrFun h w)

end BranchCode
end

#print axioms BranchCode.translate_increase
#print axioms BranchCode.two_stages
#print axioms BranchCode.cycle_increases
