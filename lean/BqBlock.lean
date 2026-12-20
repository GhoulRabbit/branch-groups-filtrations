import BqActive
import BqOrbits
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable {b s : ℕ}

def pre (f : picture K s) : Aut X := (show ∃ g ∈ K, onRow X s g = f.val from f.2).choose

theorem pre_data (f : picture K s) : pre f ∈ K ∧ onRow X s (pre f) = f.val :=
  (show ∃ g ∈ K, onRow X s g = f.val from f.2).choose_spec

variable [Finite X]

def planted (v : Row X j) (f : Row X b → picture K s) : Aut X :=
  place v.val (layer (fun i => pre (f i)))

theorem planted_in (T : System G K c) (v : Row X j) (f : Row X b → picture K s) :
    planted v f ∈ K :=
  T.localize _ (layer_in _ fun i => T.localize _ (pre_data (f i)).1)

def panel (v : Row X j) (f : Row X b → picture K s) :=
  onRow X (j+(b+s)) (planted v f)

theorem panel_on (v : Row X j) (f : Row X b → picture K s)
    (u : Row X b) (w : Row X s) :
    panel v f (join v (join u w)) = join v (join u ((f u).val w)) := by
  apply Subtype.ext
  change act (place v.val (layer (fun i => pre (f i)))) (v.val ++ (u.val ++ w.val)) =
    v.val ++ (u.val ++ ((f u).val w).val)
  rw [place_on,layer_on,← (pre_data (f u)).2]
  rfl

theorem panel_off {v z : Row X j} (e : v ≠ z) (f : Row X b → picture K s)
    (u : Row X (b+s)) : panel v f (join z u) = join z u :=
  Subtype.ext (place_off _ ((apart_row e).below u.val))

def plant (v : Row X j) :
    (Row X b → picture K s) →* Equiv.Perm (Row X (j+(b+s))) :=
  MonoidHom.mk' (panel v) (by
    intro f g
    apply Equiv.ext
    intro z
    obtain ⟨y,u,rfl⟩ := split z
    rw [Equiv.Perm.mul_apply]
    by_cases e : v = y
    · subst y
      obtain ⟨u,w,rfl⟩ := split u
      rw [panel_on,panel_on,panel_on]
      rfl
    · rw [panel_off e,panel_off e,panel_off e])

theorem plant_inj (v : Row X j) :
    Function.Injective (plant (K := K) (s := s) (b := b) v) := by
  intro f g h
  funext u
  apply Subtype.ext
  apply Equiv.ext
  intro w
  have q : panel v f (join v (join u w)) = panel v g (join v (join u w)) :=
    congrArg (fun a : Equiv.Perm (Row X (j+(b+s))) => a (join v (join u w))) h
  rw [panel_on,panel_on] at q
  exact (join_inj (join_inj q).2).2

theorem plant_roof (T : System G K c) {v : Row X j} (hv : v ∈ active H j) :
    (plant (K := K) (s := s) (b := b) v).range ≤ roof G H (j+(b+s)) := by
  rintro _ ⟨f,rfl⟩
  rw [roof_iff]
  refine ⟨⟨_,T.sub (planted_in T v f),rfl⟩,?_⟩
  intro z h
  obtain ⟨y,u,rfl⟩ := split z
  exact panel_off (fun e => h (active_join (e ▸ hv) u)) f u

end BranchCode
end

#print axioms BranchCode.pre_data
#print axioms BranchCode.planted_in
#print axioms BranchCode.panel_on
#print axioms BranchCode.panel_off
#print axioms BranchCode.plant_inj
#print axioms BranchCode.plant_roof
