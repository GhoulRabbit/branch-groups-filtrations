import BqRetainedWitness
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable {A ρ : ℝ} {m a L : ℕ} [Finite X] [Nonempty X]

omit [Finite X] in
theorem copy_fixes {P : Set (Row X j)} {v : Row X j} (hv : v ∈ P)
    (stage : tower (r+z) K ≤ (reproduced (tower z W) P).comap (putAt v.val))
    (e : derivedAt W z ≤ level X (j+n)) :
    derivedAt K (r+z) ≤ level X n := by
  rw [tower_fixes] at e ⊢
  intro g hg w hw
  obtain ⟨f,hf,ee⟩ := stage hg
  have u := ee.agrees v hv w
  change act (place v.val g) (v.val ++ w) = _ at u
  rw [place_on,e hf (v.val ++ w) (by rw [List.length_append,v.property]; omega)] at u
  exact List.append_cancel_left u

theorem survival (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (root : tower a (picture G 1) ≤ ⊥)
    (kept : Retains H K A ρ) (ch : Steps H r W)
    (R : Kernel G N) (length : FirstKill G N L)
    (move : (active W m).Nonempty) (mj : m ≤ j)
    (loss : A*ρ^j < 1/(Nat.card X:ℝ)^m)
    (vanish : derivedAt W z ≤ N) :
    L ≤ r+z+(c+(j+1)+1+t)*a := by
  obtain ⟨k,q⟩ := R.detected T hd
  by_contra! late
  have room := room_before_end T hd dt root R q length late
  obtain ⟨P,hP,v,hv,ev,w⟩ := retained_witness ch.le kept move mj loss
  have h : derivedAt W z ≤ level X (j+(track K (r+z)+1)) :=
    vanish.trans (q.fixes.trans (level_le (by omega)))
  have d := copy_fixes hv (ch.retained hP ev w z) h
  have y := (exact_depth (at_track T hd dt ⟨T.sub,T.stable,c,T.deep⟩ (r+z)) _).mp d
  omega

/-- The loss in derived length is bounded by the number of normal inclusions
plus a uniform linear function of any level witnessing nontrivial action. -/
def LengthLoss (G K : Sg X) (A ρ : ℝ) (C : ℕ) : Prop :=
  ∀ ⦃H W : Sg X⦄, H ≤ G → Retains H K A ρ → ∀ r : ℕ, Steps H r W →
    ∀ m : ℕ, (active W m).Nonempty → ∀ N : Sg X, Kernel G N →
    ∃ L z : ℕ, FirstKill G N L ∧ FirstKill W N z ∧
      (∀ ⦃P : Type⦄ [Group P] (φ : G →* P), Realizes N φ → ExactLength P L) ∧
      (∀ ⦃P : Type⦄ [Group P] (φ : W →* P), Realizes N φ → ExactLength P z) ∧
      z ≤ L ∧ L ≤ z+r+C*(m+1)

theorem length_loss_at (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (root : tower a (picture G 1) ≤ ⊥)
    (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ C : ℕ, LengthLoss G K A ρ C := by
  obtain ⟨i,hi,f⟩ := choose_forest_level hd hA hr hρ
  refine ⟨(c+i+2+t)*a,?_⟩
  intro H W u kept r ch m move N R
  obtain ⟨L,dL⟩ := exists_kill T root (all_kernel G) R
  have sub := ch.le.trans u
  have a0 : ∃ z, derivedAt W z ≤ N := ⟨L,(derived_mono sub L).trans dL.1⟩
  let z := Nat.find a0
  have dz : FirstKill W N z := ⟨Nat.find_spec a0,fun _ h => Nat.find_min a0 h⟩
  have lz : z ≤ L := Nat.find_min' a0 ((derived_mono sub L).trans dL.1)
  refine ⟨L,z,dL,dz,fun _ _ _ e => first_length le_rfl T.complete R e dL,
    fun _ _ _ e => first_length sub T.complete R e dz,lz,?_⟩
  have mi : m ≤ i*(m+1) := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hi)
  have w := survival T hd dt root kept ch R dL move mi (f m) dz.1
  have y : (c+i+2+t)*a*(m+1) = (c+(i*(m+1)+1)+1+t)*a+(c+2+t)*a*m := by ring
  omega

theorem length_loss {p : ℕ} [Fact (Nat.Prime p)] (T : System G K c)
    (hd : 2 ≤ Nat.card X) {l : ℕ} (f : Fin l → K) (gen : Generates f)
    (root : IsPGroup p (picture G 1)) (hA : 0 < A) (hr : 0 < ρ) (hρ : ρ < 1) :
    ∃ C : ℕ, LengthLoss G K A ρ C := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  obtain ⟨a,ha⟩ := roots_prime root
  exact length_loss_at T hd dt ha hA hr hρ

end BranchCode
end

#print axioms BranchCode.copy_fixes
#print axioms BranchCode.survival
#print axioms BranchCode.length_loss_at
#print axioms BranchCode.length_loss
