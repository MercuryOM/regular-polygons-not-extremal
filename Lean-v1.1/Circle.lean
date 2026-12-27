import Geometry
namespace A3.U
noncomputable section
open Real
set_option maxHeartbeats 1500000
def circ (x : ℝ) : Pt := (cos (2*(π*x)),sin (2*(π*x)))
def ch (x : ℝ) := sin (π*x)
theorem ch_pos {x : ℝ} (a : 0 < x) (b : x < 1) : 0 < ch x :=
  sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right pi_pos b)
theorem ch_nn {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : 0 ≤ ch x :=
  sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le b)
theorem ch_neg (x) : ch (-x) = -ch x := by simp [ch]
theorem ch_ref (x) : ch (1-x) = ch x := by simp [ch,mul_sub,sin_pi_sub]
theorem chord_id (a b : ℝ) :
    (cos (2*a)-cos (2*b))^2+(sin (2*a)-sin (2*b))^2 = (2*sin (b-a))^2 := by
  have h : cos (2 * b - 2 * a) = 1 - 2 * sin (b - a) ^ 2 := by
    rw [show 2 * b - 2 * a = 2 * (b - a) by ring, cos_two_mul_eq_one_sub]
  rw [cos_sub] at h
  nlinarith [sin_sq_add_cos_sq (2 * a), sin_sq_add_cos_sq (2 * b)]
theorem chord (a b : ℝ) : dst (circ a) (circ b) = 2 * |ch (b-a)| := by
  unfold dst circ ch; dsimp
  rw [chord_id,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_sub]
theorem turn (x y z : ℝ) : orient (circ x) (circ y) (circ z) =
    4 * ch (y-x) * ch (z-y) * ch (z-x) := by
  unfold ch orient circ; dsimp
  simp only [mul_sub π]
  generalize π*x = a
  generalize π*y = b
  generalize π*z = c
  have h1 : (cos (2*b)-cos (2*a))*(sin (2*c)-sin (2*a))-
      (sin (2*b)-sin (2*a))*(cos (2*c)-cos (2*a)) =
      sin (2*(c-b)) - sin (2*(c-a)) + sin (2*(b-a)) := by
    rw [show 2*(c-b) = 2*c-2*b by ring,show 2*(c-a) = 2*c-2*a by ring,
        show 2*(b-a) = 2*b-2*a by ring,sin_sub,sin_sub,sin_sub]
    ring
  have h2 := Real.sin_add_sin (2*(c-b)) (2*(b-a))
  rw [show (2*(c-b)+2*(b-a))/2=c-a by ring,
    show (2*(c-b)-2*(b-a))/2=(c-b)-(b-a) by ring] at h2
  have h3 : cos (c-a) = cos (c-b)*cos (b-a)-sin (c-b)*sin (b-a) := by
    rw [← cos_add]; congr 1; ring
  rw [cos_sub] at h2
  rw [h1,Real.sin_two_mul (c-a),h3]
  linarith only [h2]

variable (n : ℕ) [NeZero n]
def frac (i : ℕ) : ℝ := (i:ℝ)/n
def tag (i : ℕ) : Fin n := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩
def regular (i : Fin n) : Pt := circ (frac n i)
omit [NeZero n] in
theorem f0 : frac n 0 = 0 := by simp [frac]
theorem fn : frac n n = 1 := by simp [frac]
theorem flt {i j} : frac n i < frac n j ↔ i < j := by
  unfold frac; rw [div_lt_div_iff_of_pos_right (by exact_mod_cast NeZero.pos n : (0:ℝ)<n),Nat.cast_lt]
theorem fle {i j} : frac n i ≤ frac n j ↔ i ≤ j := le_iff_le_iff_lt_iff_lt.mpr (flt n)
omit [NeZero n] in
theorem fpos (i) : 0 ≤ frac n i := by unfold frac; positivity
theorem f1 {i} (h : i ≤ n) : frac n i ≤ 1 := (fn n) ▸ ((fle n).mpr h)
theorem tag_site {i} (h : i ≤ n) : regular n (tag n i) = circ (frac n i) := by
  rcases h.eq_or_lt with rfl|h
  · simp [regular,tag,fn,f0,circ,Real.cos_two_pi,Real.sin_two_pi]
  simp [regular,tag,Nat.mod_eq_of_lt h]
theorem fne {i j : Fin n} (h : i ≠ j) : ch (frac n j - frac n i) ≠ 0 := by
  have r (k : Fin n) : frac n k < 1 := (fn n) ▸ ((flt n).mpr k.isLt)
  rcases lt_or_gt_of_ne h with l|l
  · exact (ch_pos (sub_pos.mpr ((flt n).2 l)) (by linarith [fpos n i,r j])).ne'
  rw [← neg_sub, ch_neg]
  exact neg_ne_zero.mpr (ch_pos (sub_pos.mpr ((flt n).2 l)) (by linarith [fpos n j,r i])).ne'
theorem regularSimple : Simple (regular n) := by
  constructor
  · intro i j e
    by_contra h
    have r := chord (frac n i) (frac n j)
    change dst (regular n i) (regular n j) = _ at r
    rw [e] at r
    simp [dst,fne n h] at r
  intro i j k a b c
  unfold regular
  rw [turn]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (fne n a)) (fne n c)) (fne n b)
end
end A3.U
