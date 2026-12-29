import BqSpread
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X M I : Type} [Group M]
variable {G K : Sg X} {c t n m : ℕ}
variable {π : I → M →* Aut X} {i : I} {U V : Set I}

/-- Exact zeros on a set of forbidden coordinates. -/
def mute (π : I → M →* Aut X) (U : Set I) : Subgroup M where
  carrier := {x | ∀ j ∈ U, π j x = 1}
  one_mem' := fun _ _ => map_one _
  mul_mem' := by
    intro x y a b j hj
    rw [map_mul,a j hj,b j hj,one_mul]
  inv_mem' := by
    intro x a j hj
    rw [map_inv,a j hj,inv_one]

theorem mute_bracket {x y : M} (a : x ∈ mute π U) (b : y ∈ mute π V) :
    ⁅x,y⁆ ∈ mute π (U ∪ V) := by
  intro j h
  rw [map_commutatorElement]
  rcases h with h|h
  · rw [a j h]
    simp [commutatorElement_def]
  · rw [b j h]
    simp [commutatorElement_def]

def available (π : I → M →* Aut X) (i : I) (U : Set I) :=
  hull ((mute π U).map (π i))

theorem available_bracket {x y : Aut X} (a : x ∈ available π i U)
    (b : y ∈ available π i V) :
    ⁅x,y⁆ ∈ available π i (U ∪ V) := by
  intro k
  obtain ⟨_,⟨g,hg,rfl⟩,u⟩ := a k
  obtain ⟨_,⟨h,hh,rfl⟩,v⟩ := b k
  refine ⟨_,⟨⁅g,h⁆,mute_bracket hg hh,rfl⟩,?_⟩
  rw [map_commutatorElement]
  exact u.bracket v

def Rich (π : I → M →* Aut X) (i : I) (U : Set I) (K : Sg X) (n : ℕ) : Prop :=
  ∀ w : List X, n ≤ w.length → ∀ a ∈ K, place w a ∈ available π i U

theorem Rich.bracket (hu : Rich π i U K n) (hv : Rich π i V K n)
    (v : List X) (e : n ≤ v.length) {g : Aut X} (hg : g ∈ hull ⁅K,K⁆) :
    place v g ∈ available π i (U ∪ V) := by
  have p : ⁅K,K⁆ ≤ (available π i (U ∪ V)).comap (putAt v) := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    change place v ⁅x,y⁆ ∈ available π i (U ∪ V)
    rw [place_commutator]
    exact available_bracket (hu _ e _ hx) (hv _ e _ hy)
  exact hull_hull _ (hull_place (H := ⁅K,K⁆) (J := available π i (U ∪ V))
    (v := v) (fun _ h => p h) hg)

theorem Rich.combine (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (a : Rich π i U K n) (b : Rich π i V K n) : Rich π i (U ∪ V) K (n+t) := by
  intro w hw g hg
  obtain ⟨v,z,rfl⟩ := parts w n (by omega)
  rw [List.length_append,v.property] at hw
  rw [place_append]
  apply a.bracket b v.val v.property.ge
  exact dt ⟨T.sub (T.localize z hg),level_le (show t ≤ z.length by omega) (place_st _ _)⟩

theorem Rich.mono (a : Rich π i V K n) (sub : U ⊆ V) (e : n ≤ m) :
    Rich π i U K m := by
  have h : mute π V ≤ mute π U := fun _ he j hj => he j (sub hj)
  intro w hw g hg
  exact hull_mono (Subgroup.map_mono h) (a w (e.trans hw) _ hg)

/-- Each leaf can forbid any set, including the empty set used for padding. -/
theorem balanced (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (s : ℕ → Set I) (leaf : ∀ k, Rich π i (s k) K n)
    (r l : ℕ) : Rich π i {j | ∃ k, l ≤ k ∧ k < l+2^r ∧ j ∈ s k} K (n+t*r) := by
  induction r generalizing l with
  | zero =>
    apply (leaf l).mono _ (by omega)
    rintro j ⟨k,h,g,f⟩
    rw [pow_zero] at g
    rwa [show l = k by omega]
  | succ r ih =>
    apply (Rich.combine T dt (ih l) (ih (l+2^r))).mono _ (by rw [Nat.mul_succ];omega)
    rintro j ⟨k,h,g,f⟩
    rw [pow_succ] at g
    by_cases u : k < l + 2^r
    · exact Or.inl ⟨k,h,u,f⟩
    · exact Or.inr ⟨k,by omega,by omega,f⟩


theorem simultaneous (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (initial : Rich π i ∅ K n)
    (one : ∀ j ∈ U, Rich π i {j} K n)
    {r : ℕ} (code : U ↪ Fin (2^r)) :
    Rich π i U K (n+t*r) := by
  let s : ℕ → Set I := fun l => {j | ∃ h : j ∈ U, (code ⟨j,h⟩).val = l}
  have leaf (l : ℕ) : Rich π i (s l) K n := by
    by_cases h : (s l).Nonempty
    · obtain ⟨j,hj,e⟩ := h
      refine (one j hj).mono ?_ le_rfl
      rintro k ⟨hk,t⟩
      exact congrArg Subtype.val (code.injective (Fin.ext (t.trans e.symm)))
    · rw [Set.not_nonempty_iff_eq_empty.mp h]
      exact initial
  apply (balanced T dt s leaf r 0).mono _ le_rfl
  exact fun j hj => ⟨_,Nat.zero_le _,by rw [zero_add];exact (code ⟨j,hj⟩).isLt,hj,rfl⟩

/-- If every other coordinate can separately be cleared, all can be
cleared together at the loss of t levels per doubling of their number. -/
theorem derived_isolation (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (initial : Rich π i ∅ K n)
    (one : ∀ j ∈ U, Rich π i {j} K n)
    {r : ℕ} (code : U ↪ Fin (2^r)) (v : List X) (hv : n+t*r ≤ v.length)
    {x : Aut X} (hx : x ∈ hull ⁅K,K⁆) :
    place v x ∈ hull ((⁅mute π U,mute π U⁆ : Subgroup M).map (π i)) := by
  let J := (⁅mute π U,mute π U⁆ : Subgroup M).map (π i)
  have rich := simultaneous T dt initial one code
  have p : ⁅K,K⁆ ≤ (hull J).comap (putAt v) := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    change place v ⁅a,b⁆ ∈ hull J
    rw [place_commutator]
    intro l
    obtain ⟨c,hc,f⟩ := rich v hv a ha l
    obtain ⟨d,hd,g⟩ := rich v hv b hb l
    refine ⟨⁅c,d⁆,?_,f.bracket g⟩
    unfold J
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mem_commutator hc hd
  exact hull_hull J (hull_place (H := ⁅K,K⁆) (J := hull J)
    (v := v) (fun _ h => p h) hx)

end BranchCode
end

#print axioms BranchCode.mute_bracket
#print axioms BranchCode.available_bracket
#print axioms BranchCode.Rich.bracket
#print axioms BranchCode.Rich.combine
#print axioms BranchCode.Rich.mono
#print axioms BranchCode.balanced
#print axioms BranchCode.simultaneous
#print axioms BranchCode.derived_isolation
