import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Tactic
namespace A3
noncomputable section
abbrev Pt := ℝ × ℝ
def dst (a b : Pt) := Real.sqrt ((a.1-b.1)^2 + (a.2-b.2)^2)
def orient (a b c : Pt) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def Strict (a b c d : Pt) :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0
def mix (a b : Pt) (t : ℝ) : Pt := (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))
def Meet (a b c d : Pt) := ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧ mix a b s = mix c d t
variable {n : ℕ}
abbrev Graph (n : ℕ) := Fin n → Fin n → Prop
def Simple (P : Fin n → Pt) := Function.Injective P ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (P i) (P j) (P k) ≠ 0
structure Plane (P : Fin n → Pt) (G : Graph n) : Prop where
  symm : ∀ {i j}, G i j → G j i
  irr : ∀ i, ¬ G i i
  free : ∀ {i j k l}, G i j → G k l → (i ≠ k ∨ j ≠ l) → (i ≠ l ∨ j ≠ k) →
    ¬ Meet (P i) (P j) (P k) (P l)
def Tri (P : Fin n → Pt) (G : Graph n) := Maximal (Plane P) G
inductive Walk (P : Fin n → Pt) (G : Graph n) : Fin n → Fin n → ℝ → Prop
  | stay (i) : Walk P G i i 0
  | step {i j} (e : G i j) : Walk P G i j (dst (P i) (P j))
  | join {i j k x y} : Walk P G i j x → Walk P G j k y → Walk P G i k (x+y)
def Route (P : Fin n → Pt) (G : Graph n) (i j : Fin n) (c : ℝ) :=
  ∃ x, Walk P G i j x ∧ x ≤ c
def Bound (P : Fin n → Pt) (G : Graph n) (r : ℝ) :=
  ∀ i j, Route P G i j (r * dst (P i) (P j))
def Attains (P : Fin n → Pt) (r : ℝ) := ∃ G, Tri P G ∧ Bound P G r
theorem dst_comm (a b : Pt) : dst a b = dst b a := by unfold dst; congr 1; ring
theorem dst_nn (a b : Pt) : 0 ≤ dst a b := Real.sqrt_nonneg _
theorem dst_sq (a b : Pt) : dst a b ^ 2 = (a.1-b.1)^2 + (a.2-b.2)^2 :=
  Real.sq_sqrt (by positivity)
variable {P : Fin n → Pt} {G : Graph n} {i j k : Fin n} {x y z : ℝ}
theorem Route.weaken (h : Route P G i j x) (le : x ≤ y) : Route P G i j y := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,b,c.trans le⟩
theorem Route.add (a : Route P G i j x) (b : Route P G j k y) : Route P G i k (x+y) := by
  obtain ⟨u,v,w⟩ := a
  obtain ⟨p,q,r⟩ := b
  exact ⟨_,.join v q,add_le_add w r⟩
theorem Route.rev (h : Route P G i j x) (s : ∀ {a b}, G a b → G b a) : Route P G j i x := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨a,?_,c⟩
  clear c
  induction b with
  | stay => exact .stay _
  | step e => rw [dst_comm]; exact .step (s e)
  | join _ _ l r => rw [add_comm]; exact .join r l

theorem complete (a : Plane P G) (b : Bound P G x) : Attains P x := by
  classical
  obtain ⟨H,le,h⟩ := (Set.toFinite {H | Plane P H ∧ G ≤ H}).exists_maximal ⟨G,a,le_rfl⟩
  refine ⟨H,⟨le.1,fun K hk ge => h ⟨hk,le.2.trans ge⟩ ge⟩,fun i j => ?_⟩
  obtain ⟨t,w,c⟩ := b i j
  refine ⟨t,?_,c⟩
  clear c
  induction w with
  | stay => exact .stay _
  | step e => exact .step (le.2 _ _ e)
  | join _ _ l r => exact .join l r
end
def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => p k && every p k
theorem every_ok {p : ℕ → Bool} {n : ℕ} (h : every p n = true) {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact h.1
    exact ih h.2 lt
end A3

