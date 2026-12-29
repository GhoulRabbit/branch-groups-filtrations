import BqDerivedImage
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H W V N : Sg X} {c t k j n r z : ℕ}

variable [Nonempty X] {a L m : ℕ}

/-- The soluble root action forces every a consecutive derived steps to
fix at least one further level. -/
theorem deeper_after (T : System G K c) (root : tower a (picture G 1) ≤ ⊥)
    (e : derivedAt G z ≤ level X k) (n : ℕ) :
    derivedAt G (z+n*a) ≤ level X (k+n) := by
  induction n with
  | zero => simpa using e
  | succ n ih =>
    rw [Nat.succ_mul,← add_assoc,derived_add,← Nat.add_assoc k n 1]
    exact one_more_level T (derivedAt_le G T.complete _) ih root

variable [Finite X]

theorem room_before_end (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (root : tower a (picture G 1) ≤ ⊥)
    (R : Kernel G N) (q : Detected N k) (length : FirstKill G N L)
    (room : z+(c+m+1+t)*a < L) :
    track K z + m ≤ k := by
  have e : derivedAt G (c*a) ≤ K :=
    (le_inf (derivedAt_le G T.complete _) (descend_levels T root c)).trans T.deep
  have f : derivedAt G (c*a+z) ≤ level X (track K z) := by
    rw [derived_add]
    exact (derived_mono e z).trans (at_track T hd dt ⟨T.sub,T.stable,c,T.deep⟩ z).fixes
  have hh := deeper_after T root f (m+1+t)
  have small : c*a+z+(m+1+t)*a < L := by
    rwa [show c*a+z+(m+1+t)*a=z+(c+m+1+t)*a by ring]
  by_contra! no
  exact length.2 _ small ((le_inf (derivedAt_le G T.complete _)
    (hh.trans (level_le (show k+1+t ≤ track K z + (m+1+t) by omega)))).trans
      (sandwich T R q dt))

omit [Nonempty X] [Finite X] in
theorem remaining_room {s : ℕ} (e : 0 < j)
    (hs : s = (c+m+1+t)*a + 1) (budget : s*j ≤ L-z) :
    z+(c+m*j+1+t)*a < L := by
  have d := Nat.le_mul_of_pos_right ((c+1+t)*a) e
  rw [hs,add_mul,one_mul] at budget
  have y : (c+m+1+t)*a*j = (c+1+t)*a*j + m*j*a := by ring
  have x : (c+m*j+1+t)*a = (c+1+t)*a + m*j*a := by ring
  omega

end BranchCode
end

#print axioms BranchCode.deeper_after
#print axioms BranchCode.room_before_end
#print axioms BranchCode.remaining_room
