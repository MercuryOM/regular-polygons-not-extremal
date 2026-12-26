import Boxes
import Travel
namespace A3.U
noncomputable section
open Real
set_option maxHeartbeats 1400000
theorem ch_abs {x t : ℝ} (h : |x| ≤ t) (ht : t ≤ 1/2) : |ch x| ≤ ch t := by
  have p : |ch x| = ch |x| := by
    have g := ch_nn (abs_nonneg x) (show |x| ≤ 1 by linarith)
    rcases le_total 0 x with a|a
    · rw [abs_of_nonneg a] at g ⊢
      exact abs_of_nonneg g
    rw [abs_of_nonpos a,ch_neg] at g ⊢
    exact abs_of_nonpos (by linarith)
  rw [p]
  apply sin_le_sin_of_le_of_le_pi_div_two
  · exact le_trans (by linarith [pi_pos]) (mul_nonneg pi_pos.le (abs_nonneg _))
  · linarith only [mul_le_mul_of_nonneg_left ht pi_pos.le]
  exact mul_le_mul_of_nonneg_left h pi_pos.le

theorem gap_ok {a b} (ha : a ≤ M) (hb : b ≤ M) :
    gap a b ≤ M ∧ |u b-u a| = u (gap a b) ∧ |ch (u b-u a)| ≤ u (high (gap a b)) := by
  have k : gap a b ≤ M := by unfold gap;omega
  have p : |u b-u a| = u (gap a b) := by
    unfold gap
    rcases le_total a b with le|le
    · rw [Nat.sub_eq_zero_of_le le,zero_add,u_sub le,abs_of_nonneg (sub_nonneg.mpr (u_le.mpr le))]
    rw [Nat.sub_eq_zero_of_le le,add_zero,u_sub le,abs_of_nonpos (sub_nonpos.mpr (u_le.mpr le)),neg_sub]
  refine ⟨k,p,le_trans ?_ (price k).2⟩
  change _ ≤ ch (u (gap a b))
  rw [← p]
  have nn := ch_nn (abs_nonneg (u b-u a)) (p.trans_le (u1 k))
  rcases le_total 0 (u b-u a) with a|a
  · rw [abs_of_nonneg a] at nn ⊢; exact (abs_of_nonneg nn).le
  rw [abs_of_nonpos a,ch_neg] at nn ⊢
  exact (abs_of_nonpos (by linarith)).le
variable {n : ℕ} [NeZero n] {fs : List Fan}
theorem chordLink (hn : Large n) {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M)
    (h : linked fs a b = true) : R n fs (u a) (u b) (u (high (gap a b)+8)) := by
  obtain ⟨f,m,r⟩ := List.any_eq_true.mp h
  simp only [within,decide_eq_true_eq] at r
  obtain ⟨l,q,rfl⟩ := r
  apply (spokeR hn m hb (u_nn a) (u1 ha) (u_le.mpr l) (u_le.mpr q)).inc
  rw [u_add]
  exact add_le_add_left (gap_ok ha hb).2.2 _
theorem link_ok (hn : Large n) {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    R n fs (u a) (u b) (u (link fs a b)) := by
  unfold link
  split
  next h =>
    rcases Bool.or_eq_true _ _ |>.mp h with l|l
    · exact chordLink hn ha hb l
    rw [show gap a b = gap b a by unfold gap;omega]
    exact (chordLink hn hb ha l).flip
  exact arcR hn (u_nn _) (u_nn _) (u1 ha) (u1 hb) (gap_ok ha hb).1 (gap_ok ha hb).2.1.le

theorem way_ok (hn : Large n) {ps : List ℕ} (hp : ps.all (fun p => decide (p ≤ M)) = true)
    {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    R n fs (u a) (u b) (u (way fs b ps a)) := by
  induction ps generalizing a with
  | nil => exact link_ok hn ha hb
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [way,u_add]
    exact (link_ok hn ha hp.1).plus (ih hp.2 hp.1)
structure InBox (f : Fan) (a b : ℕ) (x : ℝ) : Prop where
  left : f.s.l ≤ a
  right : b ≤ f.s.r
  lo : u a ≤ x
  hi : x ≤ u b
variable {f : Fan} {a b : ℕ} {x : ℝ}
theorem InBox.ord (h : InBox f a b x) : a ≤ b := u_le.mp (h.lo.trans h.hi)
theorem exit_ok (hn : Large n) (m : f ∈ fs) (g : good f = true) (h : InBox f a b x) (k : ℕ) :
    port f k ≤ M ∧ R n fs x (u (port f k)) (u (fare f a b k)) := by
  simp only [good,decide_eq_true_eq] at g
  have l := h.left
  have r := h.right
  have ab := h.ord
  have lp := (u_le.mpr l).trans h.lo
  have rp := h.hi.trans (u_le.mpr r)
  have nn := (u_nn _).trans h.lo
  have ax := rp.trans (u1 g.1)
  have lm : f.s.l ≤ M := by omega
  unfold port fare
  split
  · refine ⟨lm,arcR hn nn (u_nn _) ax (u1 lm) (by omega) ?_⟩
    rw [u_sub (l.trans ab),abs_of_nonpos (sub_nonpos.mpr lp)]
    linarith [h.hi]
  split
  · refine ⟨g.1,arcR hn nn (u_nn _) ax (u1 g.1) (by omega) ?_⟩
    rw [u_sub (ab.trans r),abs_of_nonneg (sub_nonneg.mpr rp)]
    linarith [h.lo]
  refine ⟨g.2.1,(spokeR hn m g.2.1 nn ax lp rp).inc ?_⟩
  have w : width f a b ≤ 5000000000 := by unfold width at *;omega
  have le : |u f.hub-x| ≤ u (width f a b) := by
    have p : u b ≤ u (width f a b) + u f.hub := by rw [← u_add,u_le]; unfold width;omega
    have q : u f.hub ≤ u (width f a b) + u a := by rw [← u_add,u_le];unfold width;omega
    rw [abs_le]; constructor <;> linarith [h.lo,h.hi]
  have y : u (width f a b) ≤ 1/2 := (u_le.mpr w).trans (by norm_num [u])
  rw [u_add]
  exact add_le_add_left ((ch_abs le y).trans (price (show width f a b ≤ M by unfold M;omega)).2) _
end
end A3.U
