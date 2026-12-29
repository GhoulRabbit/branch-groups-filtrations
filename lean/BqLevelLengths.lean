import BqOpenSeries
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

def rowMap (H : Sg X) (n : ℕ) : H →* picture H n :=
  MonoidHom.mk' (fun x => ⟨onRow X n x.val,x.val,x.property,rfl⟩)
    (by intro a b;exact Subtype.ext (map_mul (onRow X n) a.val b.val))

theorem rows_realize [Nonempty X] (H : Sg X) (n : ℕ) :
    Realizes (level X n) (rowMap H n) := by
  constructor
  · rintro ⟨g,a,h,e⟩
    exact ⟨⟨a,h⟩,Subtype.ext e⟩
  intro x
  rw [← onRow_ker,MonoidHom.mem_ker]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

theorem descends_iff [Nonempty X] (H : Sg X) :
    Descends H ↔ ∀ n, Group.IsSolvable (picture H n) := by
  have step (n j : ℕ) : derivedAt H j ≤ level X n ↔
      Subgroup.derivedSeries (picture H n) j = ⊥ :=
    (tower_fixes _ _ _).trans (abstract_steps (rows_realize H n) j)
  constructor
  · intro h n
    obtain ⟨j,a⟩ := h n
    exact ⟨⟨j,(step n j).mp a⟩⟩
  · intro h n
    obtain ⟨j,a⟩ := (h n).solvable
    exact ⟨j,(step n j).mpr a⟩

variable [Finite X] [Nonempty X] {i p q : ℕ}

theorem reading_length (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (n j : ℕ) :
    Subgroup.derivedSeries (picture H n) j = ⊥ ↔ n ≤ track H j := by
  rw [← abstract_steps (rows_realize H n),← tower_fixes]
  exact exact_depth (at_track T hd dt R j) _

/-- In terms of the ordinary derived lengths of level images, the two
positive steps exchange roles. -/
theorem invert_stride (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H)
    (st : Stride H i p q) (hn : track H i < n)
    (a : ExactLength (picture H n) r) : ExactLength (picture H (n+q)) (r+p) := by
  have ord := track_mono T hd dt R
  have b := (reading_length T hd dt R n r).mp a.1
  have ir : i < r := lt_of_not_ge (fun e => not_le.mpr hn (b.trans (ord e)))
  constructor
  · rw [reading_length T hd dt R,st _ ir.le]
    omega
  intro j hj h
  have u := (reading_length T hd dt R _ _).mp h
  by_cases e : j ≤ i+p
  · have v := u.trans (ord e)
    rw [st i le_rfl] at v
    omega
  · have v := st (j-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at v
    exact a.2 (j-p) (by omega) ((reading_length T hd dt R _ _).mpr (by omega))

end BranchCode
end

#print axioms BranchCode.rows_realize
#print axioms BranchCode.descends_iff
#print axioms BranchCode.reading_length
#print axioms BranchCode.invert_stride
