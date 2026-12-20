import BqHit
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X M I : Type} [Group M]
variable {G K : Sg X} {c t n m : ℕ}
variable {π : I → M →* Aut X} {i : I} {U V : Set I}

def payload (K : Sg X) (n : ℕ) : Sg X :=
  hull (Subgroup.closure {a | ∃ v : List X, n ≤ v.length ∧ ∃ x ∈ K, a = place v x})

/-- A double commutator witness at each rival, followed by balanced elimination. -/
theorem factor (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (initial : Rich π i ∅ K m) (bound : m ≤ n)
    (tests : ∀ j ∈ U, ∃ l ≤ n, Witness π i {j} G m l)
    {r : ℕ} (code : U ↪ Fin (2^r)) :
    payload K (n+t+t*r+t) ≤ hull ((⁅mute π U,mute π U⁆ : Subgroup M).map (π i)) := by
  let A := (⁅mute π U,mute π U⁆ : Subgroup M).map (π i)
  have head : Rich π i ∅ K (n+t) := initial.mono (by exact fun _ h => h) (by omega)
  have leaf : ∀ j ∈ U, Rich π i {j} K (n+t) := by
    intro j hj
    obtain ⟨l,hl,q⟩ := tests j hj
    exact (lift_witness T dt initial q).mono (by exact fun _ h => h) (by omega)
  suffices a : Subgroup.closure {a | ∃ v : List X, n+t+t*r+t ≤ v.length ∧
          ∃ x ∈ K, a = place v x} ≤ hull A from
    (hull_mono a).trans (hull_hull A)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨v,e,x,hx,rfl⟩
  obtain ⟨u,z,rfl⟩ := parts v (n+t+t*r) (by omega)
  rw [List.length_append,u.property] at e
  rw [place_append]
  exact derived_isolation T dt head leaf code u.val u.property.ge
    (dt ⟨T.sub (T.localize z hx),level_le (show t ≤ z.length by omega) (place_st _ _)⟩)

theorem product_finite (f : I → Aut X)
    (a : ∀ i, f i ∈ hull ((⁅mute π {j | j ≠ i},mute π {j | j ≠ i}⁆ :
      Subgroup M).map (π i))) (k : ℕ) (s : Finset I) :
    ∃ x ∈ commutator M, (∀ i ∈ s, Agreement k (π i x) (f i)) ∧
      ∀ i ∉ s, π i x = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,(commutator M).one_mem,by simp,fun i _ => map_one _⟩
  | @insert i s h ih =>
    obtain ⟨x,hx,good,bad⟩ := ih
    obtain ⟨_,⟨y,hy,rfl⟩,w⟩ := a i k
    let J := mute π {j | j ≠ i}
    have sub : ⁅J,J⁆ ≤ commutator M := Subgroup.commutator_mono le_top le_top
    have clear : y ∈ J := Subgroup.commutator_le.mpr
      (fun _ u _ v => J.mul_mem (J.mul_mem (J.mul_mem u v) (J.inv_mem u)) (J.inv_mem v)) hy
    refine ⟨_,(commutator M).mul_mem hx (sub hy),?_,?_⟩
    · intro j hj
      rw [map_mul]
      rcases Finset.mem_insert.mp hj with rfl|u
      · rw [bad _ h,one_mul]
        exact w
      · rw [clear j (show j ≠ i from fun e => h (e ▸ u)),mul_one]
        exact good _ u
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      rw [map_mul,bad j hj.2,clear j hj.1,mul_one]

/-- Every tuple below the common cutoff is simultaneously attained
by the commutator subgroup, to any requested finite precision. -/
theorem independent [Fintype I] (T : System G K c)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (initial : ∀ i, Rich π i ∅ K m) (bound : m ≤ n)
    (tests : ∀ i j, j ≠ i → ∃ l ≤ n, Witness π i {j} G m l)
    {r : ℕ} (code : I ↪ Fin (2^r)) (f : I → Aut X)
    (hf : ∀ i, f i ∈ payload K (n+t+t*r+t)) (k : ℕ) :
    ∃ x ∈ commutator M, ∀ i, Agreement k (π i x) (f i) := by
  have h (i : I) := factor (U := {j | j ≠ i}) T dt (initial i) bound
    (tests i) ((Function.Embedding.subtype _).trans code) (hf i)
  obtain ⟨x,hx,p,_⟩ := product_finite f h k Finset.univ
  exact ⟨_,hx,fun i => p i (Finset.mem_univ i)⟩

end BranchCode
end

#print axioms BranchCode.factor
#print axioms BranchCode.product_finite
#print axioms BranchCode.independent
