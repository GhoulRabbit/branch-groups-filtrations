import BqActive
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

theorem derived_system (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) :
    System G (hull ⁅K,K⁆) t where
  sub := (hull_mono (der_le K)).trans (T.closed.trans T.sub)
  stable := T.stable.derived.close
  complete := T.complete
  deep := dt
  sections := T.sections
  transitive := T.transitive
  branch := by
    intro x a ha
    have q := hull_place (H := ⁅K,K⁆) (J := ⁅K,K⁆) (v := [x])
      (fun _ e => T.place_derived _ e) ha
    exact q

theorem row_kernel (G : Sg X) (n : ℕ) : Kernel G (G ⊓ level X n) where
  sub := inf_le_left
  stable := by
    intro g hg a ha
    exact ⟨stable_self G hg ha.1,Subgroup.Normal.conj_mem (inferInstance :
      (level X n).Normal) _ ha.2 g⟩
  deep := ⟨n,le_rfl⟩

theorem pic_closure [Nonempty X] (K : Sg X) (n : ℕ) :
    picture (hull K) n = picture K n := by
  refine le_antisymm ?_ (picture_mono (into_hull K) n)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,e⟩ := hx n
  change y⁻¹ * x ∈ level X n at e
  rw [← onRow_ker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one] at e
  exact ⟨_,hy,e⟩

theorem pic_inter [Nonempty X] {V : Sg X} (h : V ≤ G) (n : ℕ) :
    mass (G ⊓ level X n) V = ln (picture V n) := by
  rw [picture_size,mass,mass]
  have e : (G ⊓ level X n) ⊓ V = level X n ⊓ V := by
    rw [inf_right_comm,inf_of_le_right h,inf_comm]
  rw [← Subgroup.inf_relindex_left V (G ⊓ level X n),inf_comm V,e,inf_comm,
    Subgroup.inf_relindex_left]

variable [Finite X] [Nonempty X]

theorem row_cost (hd : 2 ≤ Nat.card X) (G : Sg X) (n : ℕ) :
    ln (picture G n) ≤ (Nat.card X:ℝ)^n * bits (letters X) := by
  have z := bits_mono (cut_fin n G) ((index_bound (level X n) G).trans (cut_bound hd n))
  rw [bits_pow,Nat.cast_pow] at z
  rw [picture_size]
  exact z

theorem block_cost (T : System G K c) (hd : 2 ≤ Nat.card X) (n s : ℕ) :
    ln (picture G (n+s)) ≤ (Nat.card X:ℝ)^n * ln (picture K s) +
      (Nat.card X:ℝ)^(n+c)*bits (letters X) := by
  let R := row_kernel G (n+s)
  let w := seed X n
  have h := cap_upper T R hd le_rfl Supports.trivial w
  rw [count_full,← private_card] at h
  have f : (K ⊓ level X s).relindex K ≠ 0 := by
    rw [Subgroup.inf_relindex_left]
    exact cut_fin _ _
  have i := Subgroup.relindex_le_of_le_left (private_low T w
    (show G ⊓ level X (n+s) ≤ G ⊓ level X (n+s) from le_rfl)) f
  rw [Subgroup.inf_relindex_left] at i
  have q := bits_mono (R.fin le_rfl) (h.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left i _)))
  rw [bits_times (pow_ne_zero _ (cut_fin _ _)) (pow_ne_zero _ (letters_pos X).ne'),
    bits_pow,bits_pow,Nat.cast_pow,Nat.cast_pow] at q
  rw [← pic_inter (G := G) le_rfl,picture_size]
  exact q

end BranchCode
end

#print axioms BranchCode.derived_system
#print axioms BranchCode.row_kernel
#print axioms BranchCode.pic_closure
#print axioms BranchCode.pic_inter
#print axioms BranchCode.row_cost
#print axioms BranchCode.block_cost
