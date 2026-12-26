import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/- Stand-alone reading of Fekete, Keldenich & Perk, JoCG 17(2), pp.4–5,26.
   No imports from the project. Fin n labels enumerate all sites. -/
noncomputable section
namespace Paper
abbrev Point := ℝ × ℝ
abbrev Sites (n : ℕ) := Fin n → Point
abbrev Edges (n : ℕ) := Fin n → Fin n → Prop
variable {n : ℕ}

def length (a b : Point) : ℝ :=
  Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)

def between (a b x : Point) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x.1 = (1-t)*a.1 + t*b.1 ∧ x.2 = (1-t)*a.2 + t*b.2

/-- 'false' takes only the open-open intersection rule in §2.
    'true' also forbids passing through a third vertex. -/
def admissible (strict : Bool) (p : Sites n) (E : Edges n) : Prop :=
  (∀ i, ¬ E i i) ∧ (∀ i j, E i j → E j i) ∧
  (∀ i j k l, E i j → E k l → ∀ x, between (p i) (p j) x →
     between (p k) (p l) x → (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
  (strict = true → ∀ i j, E i j → ∀ k, k ≠ i → k ≠ j → ¬ between (p i) (p j) (p k))

def triangulation (s : Bool) (p : Sites n) (E : Edges n) : Prop :=
  admissible s p E ∧ ∀ F : Edges n, admissible s p F →
    (∀ i j, E i j → F i j) → ∀ i j, F i j → E i j

inductive trip (p : Sites n) (E : Edges n) : Fin n → Fin n → ℝ → Prop
  | here (i) : trip p E i i 0
  | step {i j k w} : E i j → trip p E j k w → trip p E i k (length (p i) (p j) + w)

def feasible (s : Bool) (p : Sites n) (t : ℝ) : Prop :=
  ∃ E, triangulation s p E ∧ ∀ i j, i ≠ j →
    ∃ w, trip p E i j w ∧ w ≤ t * length (p i) (p j)

def regular (n : ℕ) : Sites n := fun i =>
  (Real.cos (2 * Real.pi * (i.val : ℝ) / (n : ℝ)),
   Real.sin (2 * Real.pi * (i.val : ℝ) / (n : ℝ)))

/-- Cut presentation of supremum over all finite inputs. -/
def worst (s : Bool) (L : ℝ) : Prop :=
  (∀ u : ℝ, L < u → ∀ m ≥ 3, ∀ p : Sites m, Function.Injective p → feasible s p u) ∧
  (∀ v : ℝ, v < L → ∃ m ≥ 3, ∃ p : Sites m, Function.Injective p ∧ ¬ feasible s p v)

def eventualUpper (s : Bool) (L : ℝ) : Prop :=
  ∀ u : ℝ, L < u → ∃ N : ℕ, 3 ≤ N ∧ ∀ m ≥ N, feasible s (regular m) u

def regularLimit (s : Bool) (L : ℝ) : Prop :=
  eventualUpper s L ∧
  ∀ v : ℝ, v < L → ∃ N : ℕ, 3 ≤ N ∧ ∀ m ≥ N, ¬ feasible s (regular m) v

def regularLimsup (s : Bool) (L : ℝ) : Prop :=
  eventualUpper s L ∧
  ∀ v : ℝ, v < L → ∀ N : ℕ, ∃ m ≥ max N 3, ¬ feasible s (regular m) v

def conjecture (s : Bool) : Prop := ∃ L, worst s L ∧ regularLimit s L
def conjectureSup (s : Bool) : Prop := ∃ L, worst s L ∧ regularLimsup s L

def separation (s : Bool) : Prop :=
  ∃ a b : ℝ, a < b ∧ eventualUpper s a ∧
    ∃ m ≥ 3, ∃ p : Sites m, Function.Injective p ∧ ¬ feasible s p b
end Paper
