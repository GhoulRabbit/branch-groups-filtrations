import BqActive
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

variable [Finite X] [Nonempty X] {D N : Sg X}

omit [Nonempty X] in
theorem pass_index (R : Kernel G N) (d : D ≤ G)
    (cov : ∀ x ∈ H, ∃ y ∈ D, y⁻¹ * x ∈ N) :
    N.relindex H ≤ N.relindex D := by
  choose f hf ef using fun u : View N H => cov (sample u) (sample_in u)
  haveI := R.views d
  let F : View N H → View N D := fun u => view N ⟨f u,hf u⟩
  have hi : Function.Injective F := by
    intro a b e
    have q : (f a)⁻¹ * f b ∈ N := view_eq.mp e
    apply sample_eq
    have t := N.mul_mem (N.mul_mem (N.inv_mem (ef a)) q) (ef b)
    simpa [mul_assoc] using t
  exact Nat.card_le_card_of_injective F hi

theorem pushes (R : Kernel G N) (cN : G ⊓ level X m ≤ N)
    (h : H ≤ G) (d : D ≤ G) :
    mass N H ≤ mass N D + (ln (picture H m) - ln (picture D m ⊓ picture H m)) := by
  let U := (picture D m).comap (onRow X m)
  have inc : N.relindex (U ⊓ H) ≤ N.relindex D := by
    apply pass_index R d
    intro x hx
    obtain ⟨y,hy,e⟩ := hx.1
    refine ⟨_,hy,cN ⟨G.mul_mem (G.inv_mem (d hy)) (h hx.2),?_⟩⟩
    change y⁻¹ * x ∈ level X m
    rw [← onRow_ker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    exact e
  have vc : U.relindex H = (picture D m).relindex (picture H m) :=
    Subgroup.relindex_comap _ _ _
  have ne : U.relindex H ≠ 0 := vc.symm ▸ rel_pos _ _
  have t := Subgroup.relindex_inf_mul_relindex N U H
  have p : (N ⊓ U).relindex H ≠ 0 := by
    rw [← t]
    exact mul_ne_zero (R.fin (inf_le_right.trans h)) ne
  have u := (Subgroup.relindex_le_of_le_left inf_le_left p).trans
    (t.ge.trans (Nat.mul_le_mul_right _ inc))
  have q := bits_mono (R.fin h) u
  rw [bits_times (R.fin d) ne,vc,ln_rel (picture D m) (picture H m)] at q
  exact q

theorem dual_push (T : System G K c) (R : Kernel G N) (cN : G ⊓ level X m ≤ N)
    (h : H ≤ G) (d : D ≤ G) (sub : picture D m ≤ roof G H m) :
    mass N D - err G H m ≤ mass N H ∧
    mass N H ≤ mass N D + (fraction H m * ln (picture G m) - ln (picture D m)) := by
  have p := pushes R cN d h
  rw [inf_comm] at p
  have a := local_err T h sub
  constructor
  · linarith only [p,a]
  · unfold err at a
    linarith only [pushes R cN h d,a]

end BranchCode
end

#print axioms BranchCode.pass_index
#print axioms BranchCode.pushes
#print axioms BranchCode.dual_push
