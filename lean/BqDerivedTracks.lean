import BqDerivedProfile
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

/-- The depth of an open normal subgroup. Its value at the trivial subgroup is unused. -/
def dval (H : Sg X) : ℕ :=
  if h : ∃ k, Detected H k then h.choose else 0

def track (H : Sg X) (i : ℕ) := dval (derivedAt H i)

def increase (H : Sg X) (i : ℕ) := track H i - dval H

variable [Finite X] [Nonempty X]

theorem at_dval (T : System G K c) (hd : 2 ≤ Nat.card X) (R : Kernel G H) :
    Detected H (dval H) := by
  have e := R.detected T hd
  rw [dval,dite_eq_left e]
  exact e.choose_spec

theorem at_track (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (i : ℕ) :
    Detected (derivedAt H i) (track H i) :=
  at_dval T hd (series_kernel T dt R i)

theorem depth_rises (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (i : ℕ) :
    dval H ≤ track H i :=
  depth_mono (derivedAt_le H (R.closed T.complete) i)
    (at_track T hd dt R i) (at_dval T hd R)

theorem track_shift (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (i j : ℕ) :
    track H (i+j) = track H i + increase (derivedAt H i) j := by
  rw [increase, show track H i = dval (derivedAt H i) from rfl, Nat.add_sub_of_le (depth_rises T hd dt (series_kernel T dt R i) j)]
  unfold track
  rw [derived_add]

theorem equal_increase (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (R : Kernel G H) (S : Kernel G W)
    (e : profile t (at_dval T hd R) = profile t (at_dval T hd S)) :
    increase H = increase W := by
  funext j
  have a := depth_rises T hd dt R j
  have b := depth_rises T hd dt S j
  have f (m : ℕ) := repeated_profile T dt R (at_dval T hd R) S (at_dval T hd S) e j m
  simp only [exact_depth (at_track T hd dt R j),exact_depth (at_track T hd dt S j)] at f
  have x := f (increase H j)
  have y := f (increase W j)
  unfold increase at *
  omega

end BranchCode
end

#print axioms BranchCode.at_dval
#print axioms BranchCode.at_track
#print axioms BranchCode.depth_rises
#print axioms BranchCode.track_shift
#print axioms BranchCode.equal_increase
