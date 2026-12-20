import BqTriangle
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W : Sg X} {c t k n m j : ℕ}

def onRow (X : Type) (n : ℕ) : Aut X →* Equiv.Perm (Row X n) :=
  MonoidHom.mk'
    (fun a => ⟨atRow a,atRow a⁻¹,
      fun v => by rw [← at_mul,inv_mul_cancel,at_one],
      fun v => by rw [← at_mul,mul_inv_cancel,at_one]⟩)
    (by intro a b;rfl)

def picture (H : Sg X) (n : ℕ) := H.map (onRow X n)

def active (H : Sg X) (n : ℕ) := {v : Row X n | ∃ g ∈ H, act g v.val ≠ v.val}

def fraction (H : Sg X) (n : ℕ) : ℝ :=
  (Nat.card (active H n) : ℝ) / (Nat.card X : ℝ)^n

theorem onRow_apply (g : Aut X) (v : Row X n) :
    (onRow X n g) v = atRow g v := rfl

theorem onRow_ker [Nonempty X] (n : ℕ) : (onRow X n).ker = level X n := by
  ext a
  rw [MonoidHom.mem_ker,level_iff_row]
  exact ⟨fun h v => congrArg Subtype.val (congrFun (congrArg Equiv.toFun h) v),
    fun p => Equiv.ext (fun v => Subtype.ext (p v))⟩

theorem row_transitive (T : System G K c) (v w : Row X n) :
    ∃ g ∈ picture G n, g v = w := by
  obtain ⟨a,ha,e⟩ := T.transitive v w
  exact ⟨_,⟨_,ha,rfl⟩,Subtype.ext e⟩

theorem picture_mono (u : H ≤ G) (n : ℕ) : picture H n ≤ picture G n :=
  Subgroup.map_mono u

theorem active_mono (u : H ≤ G) (n : ℕ) : active H n ⊆ active G n := by
  rintro v ⟨g,h,e⟩
  exact ⟨g,u h,e⟩

theorem active_join {v : Row X n} (a : v ∈ active H n) (u : Row X m) :
    join v u ∈ active H (n+m) := by
  obtain ⟨g,h,e⟩ := a
  refine ⟨g,h,fun q => e ?_⟩
  change act g (v.val ++ u.val) = v.val ++ u.val at q
  rw [below_act] at q
  exact List.append_inj_left q (length_preserved g _)

variable [Finite X] [Nonempty X]

omit [Finite X] in
theorem picture_size (H : Sg X) (n : ℕ) :
    ln (picture H n) = mass (level X n) H := by
  rw [mass,← onRow_ker,Subgroup.relindex_ker]
  rfl

omit [Nonempty X] in
theorem grow_active (H : Sg X) (n m : ℕ) :
    Nat.card (active H n) * Nat.card X ^ m ≤ Nat.card (active H (n+m)) := by
  let f : active H n × Row X m → active H (n+m) :=
    fun v => ⟨_,active_join v.1.property v.2⟩
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨u,v⟩ e
    obtain ⟨x,y⟩ := join_inj (v := a.val) (u := u.val) (w := b) (z := v)
      (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext x) y
  rw [← row_card,← Nat.card_prod]
  exact Nat.card_le_card_of_injective f inj

theorem fraction_le (H : Sg X) (n : ℕ) : fraction H n ≤ 1 := by
  have pos : 0 < (Nat.card X : ℝ) := by exact_mod_cast Nat.card_pos
  rw [fraction,div_le_iff₀ (pow_pos pos _),one_mul]
  have e := Nat.card_le_card_of_injective
    (Subtype.val : active H n → Row X n) Subtype.val_injective
  rw [row_card] at e
  exact_mod_cast e

theorem fraction_mono (H : Sg X) : Monotone (fraction H) := by
  intro n b h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have pos : 0 < (Nat.card X : ℝ) := by exact_mod_cast Nat.card_pos
  have e : (Nat.card (active H n) : ℝ) * Nat.card X ^ m ≤ Nat.card (active H (n+m)) := by
    exact_mod_cast grow_active H n m
  rw [fraction,fraction,pow_add,div_le_div_iff₀ (pow_pos pos _) (by positivity),
    ← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right e (by positivity)

end BranchCode
end

#print axioms BranchCode.onRow_apply
#print axioms BranchCode.onRow_ker
#print axioms BranchCode.row_transitive
#print axioms BranchCode.picture_mono
#print axioms BranchCode.active_mono
#print axioms BranchCode.active_join
#print axioms BranchCode.picture_size
#print axioms BranchCode.grow_active
#print axioms BranchCode.fraction_le
#print axioms BranchCode.fraction_mono
