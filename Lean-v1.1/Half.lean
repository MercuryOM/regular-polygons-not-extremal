import ExitLeg
namespace A3.U
noncomputable section
open Real
set_option maxHeartbeats 4000000
structure Plan where
  k : ℕ
  l : ℕ
  ps : List ℕ
def bill (fs : List Fan) (f g : Fan) (a b : ℕ) (p : Plan) :=
  fare f a p.k + way fs (port g p.l) p.ps (port f p.k) + fare g b p.l
def valid (fs : List Fan) (f g : Fan) (a b : ℕ) (p : Plan) :=
  p.ps.all (fun t => decide (t ≤ M)) &&
  decide (p.ps.length ≤ 4 ∧ 1000000*bill fs f g a b p ≤ rate*low (b-a))
def dir (axis : Bool) (i j : ℕ) := if axis then j else M-i
def mark (axis : Bool) (X Y : ℝ) := if axis then X else Y
def orderedCode (axis left plus : Bool) (i j : ℕ) :=
  let q := dir axis i j
  decide (i ≤ M ∧ j ≤ M) &&
  (if plus then decide (M ≤ i+j) else decide (i+j ≤ M)) &&
  (if left then decide (3*q ≤ M) else decide (2*M ≤ 3*q))
def signed (b : Bool) (z : ℝ) : Prop := if b then 0 ≤ z else z ≤ 0
theorem balance {i j : ℕ} {axis left plus : Bool} {X Y : ℝ}
    (h : orderedCode axis left plus i j = true)
    (s : signed plus (mark axis X Y)) (d : signed left (X-Y)) :
    ∃ q : ℝ, grad i * X + grad j * Y ≤ q*(Y-X) ∧
      ((Y-X ≤ 0 ∧ 1/2 ≤ q) ∨ (0 ≤ Y-X ∧ q ≤ -1/2)) := by
  simp only [orderedCode,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,hj⟩,sg⟩,qg⟩ := h
  have t : (grad i + grad j)*mark axis X Y ≤ 0 := by
    cases plus
    · simp [signed] at sg s
      have l := anti (show j ≤ M-i by omega) (show M-i ≤ M by omega)
      rw [opposite hi] at l
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) s
    simp [signed] at sg s
    have l := anti (show M-i ≤ j by omega) hj
    rw [opposite hi] at l
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) s
  refine ⟨grad (dir axis i j),?_,?_⟩
  · cases axis
    · simp only [dir,Bool.false_eq_true,↓reduceIte,opposite hi]
      exact split_rev _ _ _ _ t
    exact split_fee _ _ _ _ t
  have u : dir axis i j ≤ M := by unfold dir;split <;> omega
  cases left
  · simp [signed] at qg d
    have v := positiveGrad (show 3*(M-dir axis i j) ≤ M by omega)
    rw [opposite u] at v
    exact Or.inr ⟨by linarith,by linarith⟩
  simp [signed] at qg d
  exact Or.inl ⟨by linarith,positiveGrad qg⟩

def pass (fs : List Fan) (f g : Fan) (a b : ℕ) (axis left plus : Bool) (p : Plan) :=
  valid fs f g a b p &&
  orderedCode axis left plus (slopeCode f a p.k) (slopeCode g b p.l)
def GoalR (n : ℕ) [NeZero n] (fs : List Fan) (x y : ℝ) :=
  R n fs x y ((upper+20/n)*ch (y-x))
structure Query (n : ℕ) [NeZero n] (fs : List Fan) (f g : Fan) (x y : ℝ) : Prop where
  mf : f ∈ fs
  mg : g ∈ fs
  zx : Zone f x
  zy : Zone g y
  ex : angle n x = x
  ey : angle n y = y
  far : Far x y
variable {n : ℕ} [NeZero n] {fs : List Fan} {f g : Fan} {x y : ℝ} {a b : ℕ}
theorem choosePath (z : Query n fs f g x y) (fa : Fits f a) (gb : Fits g b) (ab : a ≤ b)
    {axis left plus : Bool} {p : Plan} (ok : pass fs f g a b axis left plus p = true)
    (s : signed plus (mark axis (x-u a) (y-u b))) (d : signed left ((x-u a)-(y-u b))) :
    GoalR n fs x y := by
  obtain ⟨v,w⟩ := Bool.and_eq_true _ _ |>.mp ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨hp,len,cost⟩ := v
  obtain ⟨q,ineq,side⟩ := balance w s d
  rw [show (y-u b)-(x-u a) = (y-x)-u (b-a) by rw [u_sub ab];ring] at ineq side
  have lb := z.far.1.le
  have rb := z.far.2.le
  have bm := gb.2.1.trans gb.2.2.1
  have dm : b-a ≤ M := by omega
  have tgt := adjust lb rb (u_nn _) (u1 dm)
    (q:=q) (by simpa only [sub_nonpos,sub_nonneg] using side)
  have paid : u (bill fs f g a b p) ≤ upper*ch (u (b-a)) :=
    (pay cost).trans (mul_le_mul_of_nonneg_left (price dm).1 upperpos.le)
  unfold bill at paid
  rw [u_add,u_add] at paid
  obtain ⟨l,r⟩ := leg z.mf fa z.zx z.ex p.k
  obtain ⟨l',r'⟩ := leg z.mg gb z.zy z.ey p.l
  have walk := (r.plus (way_ok hp l l')).plus r'.flip
  apply walk.inc
  have cn : (p.ps.length:ℝ) ≤ 4 := by exact_mod_cast len
  have nn : 0 ≤ loss n := by unfold loss halfStep;positivity
  have ee : 12*loss n ≤ 20/(n:ℝ)*ch (y-x) := by
    rw [show 12*loss n = 6*π/n by unfold loss halfStep;ring]
    exact shift_loss _ _ _ (by exact_mod_cast NeZero.pos n) pi_pos.le (band lb rb).1
  linarith only [ee,paid,tgt,mul_le_mul_of_nonneg_right cn nn,
    mul_le_mul_of_nonneg_left ineq pi_pos.le]

def Half (fs : List Fan) (f g : Fan) (a b : ℕ) (left : Bool) (axis : Bool) (p q : Plan) :=
  pass fs f g a b axis left true p && pass fs f g a b axis left false q
theorem half_ok (z : Query n fs f g x y) (fa : Fits f a) (gb : Fits g b) (ab : a ≤ b)
    (left axis : Bool) (p q : Plan) (ok : Half fs f g a b left axis p q = true)
    (d : signed left ((x-u a)-(y-u b))) : GoalR n fs x y := by
  obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp ok
  rcases le_total 0 (mark axis (x-u a) (y-u b)) with h|h
  · exact choosePath z fa gb ab i h d
  exact choosePath z fa gb ab j h d
end
end A3.U

