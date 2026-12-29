import BqForestChain
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Finite X] {P S : Set (Row X j)}

/-- Every assignment of sections can be realized by one lift. Its action
outside the retained region may depend on the whole assignment. -/
theorem forest_lift (sub : S ⊆ P)
    (available : ∀ v ∈ S, K ≤ (reproduced H P).comap (putAt v.val))
    (f : S → picture K n) :
    ∃ b : picture H (j+n), ∀ v : S, ∀ u : Row X n,
      b.val (join v.val u) = join v.val ((f v).val u) := by
  let b : Row X j → Aut X := fun v => if hv : v ∈ S then pre (f ⟨v,hv⟩) else 1
  have h : layer b ∈ reproduced H P := by
    apply layer_in
    intro v
    by_cases e : v ∈ S
    · simp only [b,dite_eq_left e]
      exact available v e (pre_data (f ⟨v,e⟩)).1
    · simp only [b,dite_eq_right e]
      change putAt v.val 1 ∈ _
      rw [map_one]
      exact Subgroup.one_mem _
  obtain ⟨a,ha,q⟩ := h
  refine ⟨⟨_,a,ha,rfl⟩,?_⟩
  intro v u
  apply Subtype.ext
  change act a (v.val.val ++ u.val) = v.val.val ++ ((f v).val u).val
  rw [← q.agrees v.val (sub v.property),layer_on]
  simp only [b,dite_eq_left v.property,← (pre_data (f v)).2]
  rfl

theorem forest_count (sub : S ⊆ P)
    (available : ∀ v ∈ S, K ≤ (reproduced H P).comap (putAt v.val)) (n : ℕ) :
    (Nat.card S:ℝ) * ln (picture K n) ≤ ln (picture H (j+n)) := by
  choose b hb using fun f : S → picture K n => forest_lift sub available f
  have key : Function.Injective b := by
    intro f g e
    funext v
    apply Subtype.ext
    apply Equiv.ext
    intro u
    have d := hb f v u
    rw [e,hb] at d
    exact (join_inj d.symm).2
  have size := Nat.card_le_card_of_injective b key
  rw [Nat.card_fun] at size
  have a := bits_mono (pow_ne_zero _ Nat.card_pos.ne') size
  rw [bits_pow] at a
  exact a

variable [Nonempty X]

theorem retained_count (ch : Steps H r W) (keep : PreservesRows H P)
    (available : ∀ v ∈ P, K ≤ (reproduced H P).comap (putAt v.val)) (z n : ℕ) :
    (Nat.card ↥(active W j ∩ P) : ℝ) * ln (picture (derivedAt K (r+z)) n) ≤
      ln (picture (derivedAt W z) (j+n)) := by
  have e := forest_count (S := active W j ∩ P) (P := P)
    (fun _ h => h.2) (fun v h => ch.retained keep h.1 (available v h.2) z) n
  unfold picture at e
  rw [tower_map,tower_map] at e
  rw [← tower_picture,← tower_picture]
  exact e

end BranchCode
end

#print axioms BranchCode.forest_lift
#print axioms BranchCode.forest_count
#print axioms BranchCode.retained_count
