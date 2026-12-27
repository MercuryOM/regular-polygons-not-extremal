import Tangent
import Middle
namespace A3.U
noncomputable section
open Real
set_option maxHeartbeats 3000000
def slopeCode (f : Fan) (a k : ℕ) :=
  if k = 0 then 0 else if k = 1 then M else
  if f.hub ≤ f.s.l then a-f.hub else M-(f.hub-a)
def fare (f : Fan) (a k : ℕ) :=
  if k = 0 then arc (a-f.s.l) else if k = 1 then arc (f.s.r-a)
  else high (gap a f.hub)
def Fits (f : Fan) (a : ℕ) : Prop :=
  f.s.l ≤ a ∧ a ≤ f.s.r ∧ f.s.r ≤ M ∧ f.hub ≤ M ∧ (f.hub ≤ f.s.l ∨ f.s.r ≤ f.hub)
instance (f a) : Decidable (Fits f a) := by unfold Fits;infer_instance
def Zone (f : Fan) (x : ℝ) := u f.s.l ≤ x ∧ x ≤ u f.s.r
variable {n : ℕ} [NeZero n] {fs : List Fan} {x : ℝ} {f : Fan} {a : ℕ}
theorem leg (m : f ∈ fs) (g : Fits f a) (hx : Zone f x)
    (ex : angle n x = x) (k : ℕ) :
    port f k ≤ M ∧ R n fs x (u (port f k))
     (u (fare f a k) + π*(grad (slopeCode f a k)*(x-u a)) + loss n) := by
  obtain ⟨al,ar,r,h,side⟩ := g
  obtain ⟨l,q⟩ := hx
  have ax := q.trans (u1 r)
  have nn := (u_nn _).trans l
  have am := ar.trans r
  have err : |angle n x-x| ≤ 0 := by simp [ex]
  unfold port fare slopeCode
  split
  · have lm := al.trans am
    refine ⟨lm,(arcR ax (u1 lm) err (angle_err n (u_nn _))).inc ?_⟩
    have t := arc_ok (show a-f.s.l ≤ M by omega)
    rw [u_sub al] at t
    rw [abs_of_nonpos (sub_nonpos.mpr l),show grad 0 = 1 by simp [grad]]
    unfold loss halfStep;linarith
  split
  · refine ⟨r,(arcR ax (u1 r) err (angle_err n (u_nn _))).inc ?_⟩
    have t := arc_ok (show f.s.r-a ≤ M by omega)
    rw [u_sub ar] at t
    rw [abs_of_nonneg (sub_nonneg.mpr q),show grad M = -1 by simp [grad]]
    unfold loss halfStep;linarith
  refine ⟨h,(spokeR m ax h l q err).inc ?_⟩
  rw [zero_add,← show loss n = π*halfStep n by rfl]
  apply add_le_add_left
  have p := (price (gap_ok am h).1).2
  change ch (u (gap a f.hub)) ≤ _ at p
  unfold gap at *
  split
  next hl =>
    have ha := hl.trans al
    have hx' := (u_le.mpr hl).trans l
    rw [Nat.sub_eq_zero_of_le ha,add_zero] at p ⊢
    have t := tangent (u_nn (a-f.hub)) (u1 (by omega)) (sub_nonneg.mpr hx')
      (show x-u f.hub ≤ 1 by linarith [u_nn f.hub])
    rw [abs_of_nonpos (show ch (u f.hub-x) ≤ 0 by
      rw [← neg_sub,ch_neg];exact neg_nonpos.mpr (ch_nn (sub_nonneg.mpr hx') (by linarith [u_nn f.hub]))),
      ← neg_sub x, ch_neg,neg_neg]
    unfold grad
    rw [u_sub ha] at t p ⊢
    linarith only [t,p]
  next hl =>
    have hr := side.resolve_left hl
    have ha := ar.trans hr
    have hx' := q.trans (u_le.mpr hr)
    rw [Nat.sub_eq_zero_of_le ha,zero_add] at p ⊢
    have v : u f.hub-x ≤ 1 := by linarith [u1 h]
    have t := tangent (u_nn (f.hub-a)) (u1 (by omega)) (sub_nonneg.mpr hx') v
    rw [abs_of_nonneg (ch_nn (sub_nonneg.mpr hx') v),opposite (by omega)]
    unfold grad
    rw [u_sub ha] at t p ⊢
    linarith only [t,p]
end
end A3.U
