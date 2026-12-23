import BqChainCut
noncomputable section
open scoped Classical BigOperators
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

theorem derived_add (W : Sg X) (i j : ℕ) :
    derivedAt W (i+j) = derivedAt (derivedAt W i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,derivedAt,ih,derivedAt]

theorem derived_mono (e : V ≤ W) (j : ℕ) :
    derivedAt V j ≤ derivedAt W j := by
  induction j with
  | zero => exact e
  | succ j ih => exact hull_mono (Subgroup.commutator_mono ih ih)

theorem all_kernel (G : Sg X) : Kernel G G :=
  ⟨le_rfl,stable_self G,0,inf_le_left⟩

theorem series_kernel [Finite X] (T : System G K c)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆) (R : Kernel G H) (j : ℕ) :
    Kernel G (derivedAt H j) := by
  induction j with
  | zero => exact R
  | succ j ih =>
    obtain ⟨n,hn⟩ := ih.deep
    exact ⟨((hull_mono (der_le _)).trans (ih.closed T.complete)).trans ih.sub,
      ih.stable.derived.close,n+t,derived_step T dt hn⟩

theorem exact_depth (h : Detected W k) (j : ℕ) :
    W ≤ level X j ↔ j ≤ k := by
  refine ⟨fun a => ?_,fun b => h.fixes.trans (level_le b)⟩
  obtain ⟨v,g,hg,hm⟩ := h.moves
  by_contra! e
  exact hm (a hg _ (v.property.le.trans e))

theorem depth_mono (e : W ≤ V) (hw : Detected W k) (hv : Detected V n) : n ≤ k :=
  (exact_depth hw _).mp (e.trans hv.fixes)

theorem same_picture_fix [Nonempty X] (U : Sg X) (n : ℕ) :
    U ≤ level X n ↔ picture U n ≤ ⊥ := by
  rw [← onRow_ker, picture,Subgroup.map_le_iff_le_comap]
  rfl

theorem tower_fixes [Nonempty X] (U : Sg X) (j n : ℕ) :
    derivedAt U j ≤ level X n ↔ tower j U ≤ level X n := by
  rw [same_picture_fix,same_picture_fix,← tower_picture]
  unfold picture
  rw [tower_map]

end BranchCode
end

#print axioms BranchCode.derived_add
#print axioms BranchCode.derived_mono
#print axioms BranchCode.all_kernel
#print axioms BranchCode.series_kernel
#print axioms BranchCode.exact_depth
#print axioms BranchCode.depth_mono
#print axioms BranchCode.same_picture_fix
#print axioms BranchCode.tower_fixes
