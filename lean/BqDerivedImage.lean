import BqDerivedQuotient
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable {N : Sg X}

theorem closed_kernel_iff [Nonempty X] (sub : H ≤ G) (cl : hull G ≤ G)
    (S : Kernel G N) (z : ℕ) :
    derivedAt H z ≤ N ↔ tower z H ≤ N := by
  obtain ⟨m,e⟩ := S.deep
  have f : picture (tower z H) m = picture (derivedAt H z) m := by
    rw [← tower_picture,picture,tower_map]
    rfl
  constructor
  · intro a
    apply determined_by_row ((tower_le _ _).trans sub) S.sub e
    rw [f]
    exact picture_mono a m
  · intro a
    apply determined_by_row ((derived_mono sub z).trans (derivedAt_le G cl z)) S.sub e
    rw [← f]
    exact picture_mono a m

/-- A quotient with underlying map from H. This formulation also applies to
images of H under G → G/N when N need not be contained in H. -/
def Realizes {P : Type} [Group P] (N : Sg X) (φ : H →* P) : Prop :=
  Function.Surjective φ ∧ ∀ x : H, φ x = 1 ↔ x.val ∈ N

def ExactLength (P : Type) [Group P] (r : ℕ) : Prop :=
  Subgroup.derivedSeries P r = ⊥ ∧ ∀ j < r, Subgroup.derivedSeries P j ≠ ⊥

theorem abstract_steps {P : Type} [Group P] {φ : H →* P} (e : Realizes N φ)
    (z : ℕ) : tower z H ≤ N ↔ Subgroup.derivedSeries P z = ⊥ := by
  have a := tower_map H.subtype z ⊤
  rw [← MonoidHom.range_eq_map,H.range_subtype] at a
  have f := tower_map φ z ⊤
  rw [← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr e.1,tower_top (M:=P)] at f
  rw [← a,← f,← le_bot_iff]
  constructor
  · intro h
    rintro _ ⟨x,hx,rfl⟩
    exact (e.2 x).mpr (h ⟨_,hx,rfl⟩)
  · intro h
    rintro _ ⟨x,hx,rfl⟩
    exact (e.2 x).mp (h ⟨_,hx,rfl⟩)

theorem first_length [Nonempty X] {P : Type} [Group P] {φ : H →* P}
    (sub : H ≤ G) (cl : hull G ≤ G) (S : Kernel G N)
    (e : Realizes N φ) (h : FirstKill H N r) : ExactLength P r := by
  have d := fun z => (closed_kernel_iff sub cl S z).trans (abstract_steps e z)
  exact ⟨(d r).mp h.1,fun j hj he => h.2 j hj ((d j).mpr he)⟩

end BranchCode
end

#print axioms BranchCode.closed_kernel_iff
#print axioms BranchCode.abstract_steps
#print axioms BranchCode.first_length
