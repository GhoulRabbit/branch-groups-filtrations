import BqDerivedRead
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

theorem determined_by_row [Nonempty X] (u : H ≤ G) (aV : V ≤ G) (lo : G ⊓ level X t ≤ V)
    (e : picture H t ≤ picture V t) : H ≤ V := by
  intro a ha
  obtain ⟨b,hb,h⟩ := e (show onRow X t a ∈ picture H t from ⟨_,ha,rfl⟩)
  have f : a⁻¹*b ∈ level X t := by
    rw [← onRow_ker,MonoidHom.mem_ker,map_mul,map_inv,h,inv_mul_cancel]
  have v := lo (show a⁻¹*b ∈ G ⊓ level X t from
    ⟨G.mul_mem (G.inv_mem (u ha)) (aV hb),f⟩)
  simpa [mul_assoc] using V.mul_mem hb (V.inv_mem v)

def profile (t : ℕ) (q : Detected H k) : Set (Set (Equiv.Perm (Row X (1+t)))) :=
  Set.range fun v : Row X k => (picture (reading q.fixes v).range (1+t) : Set _)

variable [Finite X] [Nonempty X]

theorem compare_profiles (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (R : Kernel G H) (q : Detected H k) (S : Kernel G W) (p : Detected W n)
    (e : profile t q ⊆ profile t p) (z m : ℕ)
    (h : derivedAt W z ≤ level X (n+m)) :
    derivedAt H z ≤ level X (k+m) := by
  rw [tower_fixes,remains q.fixes]
  rw [tower_fixes,remains p.fixes] at h
  intro v
  obtain ⟨w,hw⟩ := e (show (picture (reading q.fixes v).range (1+t) : Set _) ∈
    profile t q from ⟨v,rfl⟩)
  have u := reading_small T R.sub q.fixes v
  have l := reading_large T dt S p w
  have a := reading_small T S.sub p.fixes w
  have same : picture (reading p.fixes w).range (1+t) =
      picture (reading q.fixes v).range (1+t) := SetLike.coe_injective hw
  exact (tower_mono _ (determined_by_row u a l same.ge)).trans (h w)

theorem repeated_profile (T : System G K c) (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    (R : Kernel G H) (q : Detected H k) (S : Kernel G W) (p : Detected W n)
    (e : profile t q = profile t p) (z m : ℕ) :
    derivedAt H z ≤ level X (k+m) ↔ derivedAt W z ≤ level X (n+m) :=
  ⟨compare_profiles T dt S p R q e.ge z m,compare_profiles T dt R q S p e.le z m⟩

end BranchCode
end

#print axioms BranchCode.determined_by_row
#print axioms BranchCode.compare_profiles
#print axioms BranchCode.repeated_profile
