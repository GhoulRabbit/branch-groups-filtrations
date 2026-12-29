import BqDerivedTracks
import Mathlib.GroupTheory.Nilpotent
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

theorem tower_top {M : Type} [Group M] (i : ℕ) :
    tower i (⊤ : Subgroup M) = Subgroup.derivedSeries M i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tower,ih,Subgroup.derivedSeries_succ]

theorem solvable_picture {M : Type} [Group M] (U : Subgroup M) [Group.IsSolvable U] :
    ∃ i, tower i U ≤ ⊥ := by
  obtain ⟨i,h⟩ := Group.IsSolvable.solvable (G:=U)
  refine ⟨i,?_⟩
  have f := tower_map U.subtype i ⊤
  rw [← MonoidHom.range_eq_map,U.range_subtype,tower_top,h,Subgroup.map_bot] at f
  exact f.ge

theorem roots_prime [Finite X] {p : ℕ} [Fact (Nat.Prime p)]
    (root : IsPGroup p (picture G 1)) : ∃ i, tower i (picture G 1) ≤ ⊥ := by
  have := root.isNilpotent
  exact solvable_picture _

variable [Nonempty X]

theorem one_more_level (T : System G K c) (sub : H ≤ G) (u : H ≤ level X k)
    (e : tower j (picture G 1) ≤ ⊥) :
    derivedAt H j ≤ level X (k+1) := by
  rw [tower_fixes,remains u]
  intro v
  refine (tower_mono j (reading_small T sub u v)).trans ?_
  rw [same_picture_fix,picture,tower_map]
  exact e

theorem descend_levels (T : System G K c) (e : tower j (picture G 1) ≤ ⊥)
    (n : ℕ) : derivedAt G (n*j) ≤ level X n := by
  induction n with
  | zero =>
    intro g hg w hw
    rw [List.length_eq_zero_iff.mp (by omega : w.length = 0),act_nil]
  | succ n ih =>
    rw [Nat.succ_mul,derived_add]
    exact one_more_level T (derivedAt_le G T.complete _) ih e

omit [Nonempty X] in
theorem later_le (g : hull G ≤ G) (e : m ≤ n) : derivedAt G n ≤ derivedAt G m := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [add_comm,derived_add]
  exact derived_mono (derivedAt_le G g z) _

theorem reaches_kernel (T : System G K c) (e : tower j (picture G 1) ≤ ⊥)
    (R : Kernel G H) : ∃ m : ℕ, derivedAt G m ≤ H := by
  obtain ⟨n,h⟩ := R.deep
  exact ⟨n*j,(le_inf (derivedAt_le G T.complete _) (descend_levels T e n)).trans h⟩

end BranchCode
end

#print axioms BranchCode.tower_top
#print axioms BranchCode.solvable_picture
#print axioms BranchCode.roots_prime
#print axioms BranchCode.one_more_level
#print axioms BranchCode.descend_levels
#print axioms BranchCode.later_le
#print axioms BranchCode.reaches_kernel
