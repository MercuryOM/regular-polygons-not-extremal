import Price
import OrderChord
namespace A3.U
noncomputable section
set_option maxHeartbeats 1600000
structure Span where
  l : ℕ
  r : ℕ
structure Fan where
  s : Span
  hub : ℕ
def Fan.pin (f : Fan) : Span := ⟨f.hub,f.hub⟩
def chain (a b c d : Span) := decide (a.l < b.r ∧ a.l < c.r ∧ a.l < d.r ∧
  b.l < c.r ∧ b.l < d.r ∧ c.l < d.r)
def avoid (f g : Fan) :=
  let a := f.s
  let b := f.pin
  let c := g.s
  let d := g.pin
  !(chain a c b d || chain a d b c || chain c a d b || chain d a c b ||
    chain b c a d || chain b d a c || chain c b d a || chain d b c a)
def clean (fs : List Fan) := fs.all fun f => fs.all fun g => avoid f g
variable (n : ℕ) [NeZero n]
def down (x : ℝ) := ⌊x*n+1/2⌋₊
omit [NeZero n] in
theorem down_mono : Monotone (down n) := by
  intro x y h
  exact Nat.floor_mono (by gcongr)
omit [NeZero n] in
theorem down1 : down n 1 = n := by
  unfold down
  rw [Nat.floor_eq_iff (by positivity),one_mul]
  constructor <;> linarith
omit [NeZero n] in
theorem down_le {x} (h : x ≤ 1) : down n x ≤ n := (down_mono n h).trans_eq (down1 n)
def Inside (s : Span) (i : ℕ) := down n (u s.l) ≤ i ∧ i ≤ down n (u s.r)
omit [NeZero n] in
theorem noalt {f g : Fan} {a b c d} (h : avoid f g = true)
    (ha : Inside n f.s a) (hb : Inside n f.pin b)
    (hc : Inside n g.s c) (hd : Inside n g.pin d) : ¬ alt a b c d := by
  have lt {s t : Span} {i j} (x : Inside n s i) (y : Inside n t j) (l : i < j) : s.l < t.r := by
    by_contra! k
    exact l.not_ge (y.2.trans ((down_mono n (u_le.mpr k)).trans x.1))
  have chn {s t v w : Span} {i j k l} (x : Inside n s i) (y : Inside n t j)
      (z : Inside n v k) (r : Inside n w l) (e : i<j ∧ j<k ∧ k<l) : chain s t v w = true := by
    obtain ⟨o,p,q⟩ := e
    exact decide_eq_true ⟨lt x y o,lt x z (o.trans p),lt x r (o.trans (p.trans q)),lt y z p,
      lt y r (p.trans q),lt z r q⟩
  simp only [avoid,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  intro m
  rcases m with e|e|e|e|e|e|e|e
  · simp_all only [chn ha hc hb hd e, Bool.true_eq_false, false_and]
  · simp_all only [chn ha hd hb hc e, Bool.true_eq_false, and_false, false_and]
  · simp_all only [chn hc ha hd hb e, Bool.true_eq_false, and_false, false_and]
  · simp_all only [chn hd ha hc hb e, Bool.true_eq_false, and_false, false_and]
  · simp_all only [chn hb hc ha hd e, Bool.true_eq_false, and_false, false_and]
  · simp_all only [chn hb hd ha hc e, Bool.true_eq_false, and_false, false_and]
  · simp_all only [chn hc hb hd ha e, Bool.true_eq_false, and_false, false_and]
  · simp_all only [chn hd hb hc ha e, Bool.true_eq_false, and_false]

variable (fs : List Fan)
def Raw (i j : Fin n) := ∃ a b, a ≤ n ∧ b ≤ n ∧ tag n a = i ∧ tag n b = j ∧
    (b = a+1 ∨ ∃ f ∈ fs, Inside n f.s a ∧ Inside n f.pin b)
def net : Graph n := fun i j => i ≠ j ∧ (Raw n fs i j ∨ Raw n fs j i)
theorem sym {i j} (h : net n fs i j) : net n fs j i := ⟨h.1.symm,h.2.symm⟩
theorem planar (h : clean fs = true) : Plane (regular n) (net n fs) := by
  have aux {i j k l} (x : Raw n fs i j) (y : Raw n fs k l) :
      ¬Strict (regular n i) (regular n j) (regular n k) (regular n l) := by
    obtain ⟨a,b,ha,hb,rfl,rfl,p⟩ := x
    obtain ⟨c,d,hc,hd,rfl,rfl,q⟩ := y
    intro z
    have v := interlace ha hb hc hd z
    rcases p with rfl|⟨f,hf,x₁,x₂⟩
    · unfold alt at v; omega
    rcases q with rfl|⟨g,hg,y₁,y₂⟩
    · unfold alt at v; omega
    exact noalt n (List.all_eq_true.mp (List.all_eq_true.mp h f hf) g hg) x₁ x₂ y₁ y₂ v
  refine planeOf (regularSimple n) (sym n fs) (fun _ t => t.1 rfl) ?_
  intro i j k l x y c
  rcases x.2 with x|x <;> rcases y.2 with y|y
  · exact aux x y c
  · exact aux x y (rev2 c)
  · exact aux x y (rev1 c)
  exact aux x y (rev2 (rev1 c))
end
end A3.U
