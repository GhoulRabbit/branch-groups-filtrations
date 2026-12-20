import WbTree

/-! A central cycle in the image of a rigid stabilizer. The element lifted to
the original group need not have finite order. -/
namespace WeakBranch
open MulAction
variable {G V : Type*} [Group G] [MulAction G V] {p : ℕ}

/-- A nontrivial normal subgroup of a finite p-group contains a central element
of order p. -/
theorem central_in_normal [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    (R : Subgroup G) [R.Normal] (hne : ∃ g ∈ R, g ≠ (1 : G)) :
    ∃ z ∈ R, z ∈ Subgroup.center G ∧ orderOf z = p := by
  have hd : ∀ S : Subgroup G, (∃ g ∈ S, g ≠ (1 : G)) → p ∣ Nat.card S := by
    intro S h
    obtain ⟨g, hg, hne⟩ := h
    have hnt : S ≠ ⊥ := fun e => hne (Subgroup.mem_bot.mp (e ▸ hg))
    exact (hG.to_subgroup S).card_eq_or_dvd.resolve_left
      ((S.one_lt_card_iff_ne_bot.mpr hnt).ne')
  obtain ⟨v, hv, hv1⟩ := (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point R (hd R hne)
      (a := 1) (mem_fixedPoints.mpr fun _ => smul_one _)
  have hc : v.val ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (mem_fixedPoints.mp hv
      (ConjAct.toConjAct g)))
  have d := hd (R ⊓ Subgroup.center G)
    ⟨v.val, ⟨v.property, hc⟩, fun e => hv1 (Subtype.ext e.symm)⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' p d
  exact ⟨a.val, a.property.1, a.property.2, (Subgroup.orderOf_coe a).trans ha⟩

namespace Tree
variable (T : Tree p G V)

include T in
theorem on_orbit (H : Subgroup G) (y : V) :
    IsPGroup p (toPermHom H (orbit H y)).range := by
  let f := toPermHom H (orbit H y)
  intro g
  obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective g
  obtain ⟨k, hk⟩ := T.period a.val y
  refine ⟨k, ?_⟩
  rw [← map_pow]
  apply Subtype.ext
  change f (a ^ (p ^ k)) = 1
  apply Equiv.ext
  intro z
  apply Subtype.ext
  change ((a : G) ^ (p ^ k)) • (z : V) = (z : V)
  obtain ⟨b, hb⟩ := orbit_subgroup_subset H y z.property
  rw [← hb]
  exact hk b

/-- Commutation and exact period at one lifted vertex. -/
structure Cycle (x y : V) (z : G) : Prop where
  down : T.below x y
  supported : z ∈ T.rigid x
  central : ∀ b : G, b • x = x → ∀ n : ℕ, z ^ n • (b • y) = b • (z ^ n • y)
  periodEq : ∀ n m : ℕ, z ^ n • y = z ^ m • y ↔ (n : ZMod p) = (m : ZMod p)

variable [Fact p.Prime]

theorem cycle_at (x : V) : ∃ (y : V) (z : G), T.Cycle x y z := by
  obtain ⟨y, g, hd, hg, hne⟩ := T.split_at x
  let H := stabilizer G x
  let K := (T.rigid x).comap H.subtype
  letI nk : K.Normal := by
    constructor
    intro a ha b
    have e : (b : G) • x = x := b.property
    have h := T.conjugate (b : G) (show (a : G) ∈ T.rigid x from ha)
    rw [e] at h
    exact h
  let f := toPermHom H (orbit H y)
  haveI fo : Finite (orbit H y) := (T.finite y).subset (orbit_subgroup_subset H y)
  let R := K.map f.rangeRestrict
  letI nr : R.Normal := nk.map f.rangeRestrict f.rangeRestrict_surjective
  let g' : H := ⟨g, T.rigid_fix hg⟩
  let y' : orbit H y := ⟨y, mem_orbit_self _⟩
  have nr' : ∃ a ∈ R, a ≠ (1 : f.range) := by
    refine ⟨f.rangeRestrict g', ⟨g', hg, rfl⟩, ?_⟩
    intro he
    have hy := congrArg (fun a : f.range => ((a.val y') : V)) he
    exact hne hy
  obtain ⟨c, hc, hcen, ho⟩ := central_in_normal (T.on_orbit H y) R nr'
  obtain ⟨z, hz, he⟩ := Subgroup.mem_map.mp hc
  subst c
  have hcomm (b : H) (n : ℕ) : f (z ^ n) * f b = f b * f (z ^ n) := by
    have e := Subgroup.mem_center_iff.mp ((Subgroup.center _).pow_mem hcen n)
      (f.rangeRestrict b)
    rw [← map_pow] at e
    exact congrArg Subtype.val e.symm
  refine ⟨y, z.val, hd, hz, ?_, ?_⟩
  · intro b hb n
    let b' : H := ⟨b, hb⟩
    exact congrArg (fun a : Equiv.Perm (orbit H y) => ((a y') : V)) (hcomm b' n)
  · intro n m
    rw [ZMod.natCast_eq_natCast_iff, ← ho, ← pow_eq_pow_iff_modEq, ← map_pow, ← map_pow]
    constructor
    · intro e
      have ea : (f (z ^ n)) y' = (f (z ^ m)) y' := Subtype.ext e
      apply Subtype.ext
      change f (z ^ n) = f (z ^ m)
      apply Equiv.ext
      intro t
      obtain ⟨b, hb⟩ := t.property
      have hy : f b y' = t := Subtype.ext hb
      rw [← hy, ← Equiv.Perm.mul_apply, hcomm, ← Equiv.Perm.mul_apply (f (z ^ m)),
        hcomm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ea]
    · intro e
      exact congrArg (fun a : f.range => ((a.val y') : V)) e

#print axioms central_in_normal
#print axioms on_orbit
#print axioms cycle_at

end Tree
end WeakBranch
