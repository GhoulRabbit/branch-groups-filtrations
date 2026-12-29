import BqSeparate
noncomputable section
open scoped commutatorElement
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X M I : Type} [Group M]
variable {G K : Sg X} {c t n m : ℕ}
variable {π : I → M →* Aut X} {i : I} {U V : Set I}

theorem strike {v : List X} {a : Aut X} (hm : act a v ≠ v)
    (b d : Aut X) : ⁅⁅a,(place v b)⁻¹⁆,place v d⁆ = place v ⁅b,d⁆ := by
  let x := place v b
  let y := place v d
  let k := a * x⁻¹ * a⁻¹
  let u : Row X v.length := ⟨v,rfl⟩
  have e : apart (act a v) v :=
    apart_row (v := atRow a u) (w := u) fun g => hm (congrArg Subtype.val g)
  have s : ∀ w, Commute k (place v w) := by
    intro w
    dsimp only [k,x]
    rw [← place_inv,place_conj]
    exact disjoint_commute e _ _
  have h' : ⁅k*x,y⁆ = ⁅x,y⁆ := by
    have q : Commute k x := s b
    have r : Commute k y := s d
    rw [q.eq,commutatorElement_def,commutatorElement_def,mul_inv_rev,
      mul_assoc x k y,r.eq,← mul_assoc x y k,mul_assoc (x*y),← mul_assoc k,
      mul_inv_cancel,one_mul]
  rw [place_commutator,commutatorElement_def a,inv_inv]
  exact h'

theorem available_turn {a b : Aut X} (ha : a ∈ available π i ∅)
    (hb : b ∈ available π i U) : tilt a b ∈ available π i U := by
  intro l
  obtain ⟨_,⟨x,_,rfl⟩,p⟩ := ha l
  obtain ⟨_,⟨y,hy,rfl⟩,q⟩ := hb l
  have t : x*y*x⁻¹ ∈ mute π U := by
    intro j hj
    rw [map_mul,map_inv,map_mul,hy j hj,mul_one,mul_inv_cancel]
  refine ⟨_,⟨_,t,rfl⟩,?_⟩
  rw [map_mul,map_mul,map_inv]
  exact (p.mul q).mul p.inv

theorem point_bracket {a b : Aut X} (ha : a ∈ available π i U)
    (hb : b ∈ available π i ∅) : ⁅a,b⁆ ∈ available π i U := by
  simpa only [Set.union_empty] using available_bracket ha hb

theorem one_hit (proj : Rich π i ∅ K m) {a : Aut X}
    (u : a ∈ available π i U) {v : List X} (l : m ≤ v.length)
    (h : act a v ≠ v) {g : Aut X} (hg : g ∈ hull ⁅K,K⁆) :
    place v g ∈ available π i U := by
  have p : ⁅K,K⁆ ≤ (available π i U).comap (putAt v) := by
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    change place v ⁅x,y⁆ ∈ available π i U
    rw [← strike h]
    exact point_bracket (point_bracket u ((available π i ∅).inv_mem (proj _ l _ hx)))
      (proj _ l _ hy)
  exact hull_hull _ (hull_place (H := ⁅K,K⁆) (J := available π i U)
    (v := v) (fun _ h => p h) hg)

/-- The target can be reached by a supported action already available
in the unrestricted projection. -/
theorem propagate (T : System G K c) (proj : Rich π i ∅ K m)
    {a : Aut X} (u : a ∈ available π i U) {v w : List X} (l : m ≤ v.length)
    (h : act a v ≠ v) {z : Aut X} (hz : z ∈ G)
    (e : z ∈ available π i ∅) (mv : act z v = w)
    {g : Aut X} (hg : g ∈ hull ⁅K,K⁆) :
    place w g ∈ available π i U := by
  let b := readSection z v
  have t : b ∈ G := T.read hz v
  have q := one_hit proj u l h (T.stable.derived.close (G.inv_mem t) hg)
  have f := available_turn e q
  rw [turn_place,mv] at f
  change place w (b * (b⁻¹*g*b⁻¹⁻¹) * b⁻¹) ∈ available π i U at f
  simpa [mul_assoc] using f

def Witness (π : I → M →* Aut X) (i : I) (U : Set I) (G : Sg X)
    (m n : ℕ) : Prop :=
  ∀ w : Row X n, ∃ a ∈ available π i U, ∃ v : Row X n,
   m ≤ v.val.length ∧ act a v.val ≠ v.val ∧
    ∃ z ∈ G, z ∈ available π i ∅ ∧ act z v.val = w.val

theorem lift_witness (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (proj : Rich π i ∅ K m) (reach : Witness π i U G m n) :
    Rich π i U K (n+t) := by
  intro w hw g hg
  obtain ⟨v,z,rfl⟩ := parts w n (by omega)
  obtain ⟨a,ha,p,hp,e,b,hb,q,mv⟩ := reach v
  rw [List.length_append,v.property] at hw
  rw [place_append]
  exact propagate T proj ha hp e hb q mv
    (dt ⟨T.sub (T.localize _ hg),level_le (show t ≤ z.length by omega) (place_st _ _)⟩)

end BranchCode
end

#print axioms BranchCode.strike
#print axioms BranchCode.available_turn
#print axioms BranchCode.point_bracket
#print axioms BranchCode.one_hit
#print axioms BranchCode.propagate
#print axioms BranchCode.lift_witness
