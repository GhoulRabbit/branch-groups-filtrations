import BqSeries
import BqLevel
import BqPatch
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

/-- Closed derived series in the ambient group of rooted tree automorphisms. -/
def derivedAt (K : Sg X) : ℕ → Sg X
  | 0 => K
  | n+1 => hull ⁅derivedAt K n,derivedAt K n⁆

/-- Moving down one step of the series has a bounded additive cost in depth. -/
theorem derived_step (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (h : G ⊓ level X n ≤ V) [Finite X] :
    G ⊓ level X (n+t) ≤ hull ⁅V,V⁆ := by
  intro g hg
  obtain ⟨hn,hsec⟩ := level_add.mp hg.2
  apply level_in hn
  intro i
  have a : K.map (putAt i.val) ≤ V := by
    rintro _ ⟨x,hx,rfl⟩
    apply h
    refine ⟨T.sub (T.localize _ hx),?_⟩
    simpa only [i.property] using! place_st i.val x
  have d := Subgroup.commutator_mono a a
  rw [← Subgroup.map_commutator] at d
  exact hull_place (H := ⁅K,K⁆) (J := ⁅V,V⁆)
    (fun a ha => d ⟨a,ha,rfl⟩) (dt ⟨T.read hg.1 i.val,hsec i⟩)

theorem derived_depth [Finite X] (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (r : ℕ) : System G (derivedAt K r) (c+r*t) := by
  induction r with
  | zero => simpa [derivedAt] using T
  | succ r ih =>
    rw [Nat.succ_mul,← add_assoc,derivedAt]
    exact derived_system ih (derived_step T dt ih.deep)

theorem tower_picture [Nonempty X] (K : Sg X) (r s : ℕ) :
    tower r (picture K s) = picture (derivedAt K r) s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [tower,ih,derivedAt,pic_closure,picture,picture,Subgroup.map_commutator]

theorem tower_width {P : Type} [Group P] (U : Subgroup P) (r : ℕ) :
    ln (tower r (⊤ : Subgroup U)) = ln (tower r U) := by
  rw [← ln_inj U.subtype U.subtype_injective,tower_map,← MonoidHom.range_eq_map,
    U.range_subtype]

end BranchCode
end

#print axioms BranchCode.derived_step
#print axioms BranchCode.derived_depth
#print axioms BranchCode.tower_picture
#print axioms BranchCode.tower_width
