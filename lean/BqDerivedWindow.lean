import BqDerivedImage
import BqDerivedScale
noncomputable section
open scoped Classical BigOperators commutatorElement
open PatternCharacters PatternCharacters.RegularTree PatternCharacters.RegularTree.Branch
namespace BranchCode

variable {X : Type} {G K H V W : Sg X} {c t k n m j r b s : ℕ}

variable {N : Sg X} {p q M : ℕ} {x y A : ℝ}

theorem truncated_gap (a : |x - (n:ℝ)| ≤ A) (b : |y - (k:ℝ)| ≤ A) :
    |max (x-y) 0 - ((n-k:ℕ):ℝ)| ≤ 2*A := by
  have low : (n:ℝ) - k ≤ ((n-k:ℕ):ℝ) := by
    by_cases e : k ≤ n
    · rw [Nat.cast_sub e]
    have t : (n:ℝ) ≤ k := by exact_mod_cast (by omega : n ≤ k)
    linarith [Nat.cast_nonneg (α:=ℝ) (n-k)]
  have z := abs_nonneg (x-(n:ℝ))
  rw [abs_le] at a b ⊢
  constructor
  · by_cases e : k ≤ n
    · rw [Nat.cast_sub e]
      linarith only [a,b,le_max_left (x-y) 0]
    · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ k),Nat.cast_zero]
      linarith only [a,z,le_max_right (x-y) 0]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith only [a,b,low]) (by
      linarith only [a,z,Nat.cast_nonneg (α:=ℝ) (n-k)])

theorem measured_gap (a : |x - (n:ℝ)| ≤ A) (b : |y - (k:ℝ)| ≤ A)
    (h₁ : p*(n-k) ≤ q*r+M) (h₂ : q*r ≤ p*(n-k)+M) :
    |(q:ℝ)*r - (p:ℝ)*max (x-y) 0| ≤ (M:ℝ) + p*(2*A) := by
  have g := abs_le.mp (truncated_gap a b)
  have u := mul_le_mul_of_nonneg_left g.1 (Nat.cast_nonneg (α:=ℝ) p)
  have v := mul_le_mul_of_nonneg_left g.2 (Nat.cast_nonneg (α:=ℝ) p)
  have e : (p:ℝ)*((n-k:ℕ):ℝ) ≤ (q:ℝ)*r+M := by exact_mod_cast h₁
  have f : (q:ℝ)*r ≤ (p:ℝ)*((n-k:ℕ):ℝ)+M := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith only [u,v,e,f]

/-- For H,N open normal in G, the image of H in G/N. -/
def Window (G : Sg X) (p q : ℕ) (C : ℝ) : Prop :=
  ∀ ⦃H N : Sg X⦄, Kernel G H → Kernel G N →
    ∃ r : ℕ, FirstKill H N r ∧
    (∀ ⦃P : Type⦄ [Group P] (φ : H →* P), Realizes N φ → ExactLength P r) ∧
    |(q:ℝ)*r - (p:ℝ) * max (gauge G N - gauge G H) 0| ≤ C

variable [Finite X] [Nonempty X]

theorem uniform_window (T : System G K c) (hd : 2 ≤ Nat.card X)
    (dt : G ⊓ level X t ≤ hull ⁅K,K⁆)
    {i : ℕ} (hp : 0 < p) (st : ∀ ⦃H : Sg X⦄, Kernel G H → Stride H i p q)
    (root : tower j (picture G 1) ≤ ⊥) :
    ∃ C : ℝ, 0 ≤ C ∧ Window G p q C := by
  obtain ⟨B,f⟩ := uniform_tracks T hd dt hp st
  obtain ⟨A,hA,sc⟩ := read_scale T hd dt
  let M := B+p*(1+t)+q
  refine ⟨(M:ℝ)+p*(2*A),by positivity,?_⟩
  intro H N R S
  obtain ⟨r,hr⟩ := exists_kill T root R S
  have b := kill_bounds T hd dt R S hr (f R)
  refine ⟨r,hr,fun _ _ _ e => first_length R.sub T.complete S e hr,?_⟩
  exact measured_gap (sc S) (sc R) (by unfold M;omega) (by unfold M;omega)

theorem derived_window {p₀ : ℕ} [Fact p₀.Prime] (T : System G K c)
    (hd : 2 ≤ Nat.card X) {l : ℕ} (f : Fin l → K) (gen : Generates f)
    (root : IsPGroup p₀ (picture G 1)) :
    ∃ (i p q : ℕ) (C : ℝ), 0 < p ∧ 0 < q ∧ 0 ≤ C ∧
      (∀ ⦃H : Sg X⦄, Kernel G H → Stride H i p q) ∧ Window G p q C := by
  obtain ⟨t,dt⟩ := T.derived_open f gen
  obtain ⟨j,hj⟩ := roots_prime root
  obtain ⟨i,p,q,hp,hq,st⟩ := common_stride T hd dt hj
  obtain ⟨C,hC,y⟩ := uniform_window T hd dt hp st hj
  exact ⟨i,p,q,C,hp,hq,hC,st,y⟩

end BranchCode
end

#print axioms BranchCode.truncated_gap
#print axioms BranchCode.measured_gap
#print axioms BranchCode.uniform_window
#print axioms BranchCode.derived_window
