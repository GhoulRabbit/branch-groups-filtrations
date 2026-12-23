import BqDerivedAxis
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

def reading (u : H ≤ level X k) (v : Row X k) : H →* Aut X :=
  MonoidHom.mk' (fun x => readSection x.val v.val) (by
    intro a b
    change readSection (a.val*b.val) v.val = _
    rw [read_mul,u b.property _ v.property.le])

theorem remains (u : H ≤ level X k) (z m : ℕ) :
    tower z H ≤ level X (k+m) ↔
      ∀ v : Row X k, tower z (reading u v).range ≤ level X m := by
  have sub : (tower z (⊤ : Subgroup H)).map H.subtype = tower z H := by
    rw [tower_map,← MonoidHom.range_eq_map,H.range_subtype]
  have hp (v : Row X k) :
      (tower z (⊤ : Subgroup H)).map (reading u v) =
      tower z (reading u v).range := by rw [tower_map,← MonoidHom.range_eq_map]
  constructor
  · intro h v
    rw [← hp]
    rintro _ ⟨a,ha,rfl⟩
    rw [← sub] at h
    exact (level_add.mp (h (show a.val ∈ (tower z (⊤ : Subgroup H)).map H.subtype
      from ⟨_,ha,rfl⟩))).2 v
  · intro h
    rw [← sub]
    rintro _ ⟨a,ha,rfl⟩
    refine level_add.mpr ⟨u a.property,?_⟩
    intro v
    have d := h v
    rw [← hp] at d
    exact d ⟨_,ha,rfl⟩

theorem reading_small (T : System G K c) (sub : H ≤ G) (u : H ≤ level X k)
    (v : Row X k) : (reading u v).range ≤ G := by
  rintro _ ⟨a,rfl⟩
  exact T.read (sub a.property) _

theorem reading_large [Finite X] (T : System G K c)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (q : Detected H k)
    (v : Row X k) : G ⊓ level X (1+t) ≤ (reading q.fixes v).range := by
  rintro g ⟨hg,hl⟩
  have b := dt (show g ∈ G ⊓ level X t from ⟨hg,level_le (by omega) hl⟩)
  have hk := (hull_mono (der_le _)).trans T.closed b
  have hv : place v.val g ∈ H := by
    apply sandwich T R q dt
    rw [add_assoc]
    exact ⟨T.sub (T.localize _ hk),place_level v.property hl⟩
  exact ⟨⟨_,hv⟩,place_sec v.val g⟩

end BranchCode
end

#print axioms BranchCode.remains
#print axioms BranchCode.reading_small
#print axioms BranchCode.reading_large
