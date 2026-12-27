import Short
namespace A3.U
noncomputable section
open Real
set_option maxHeartbeats 2000000
def grad (k : ℕ) := cos (π*u k)
theorem opposite {k} (h : k ≤ M) : grad (M-k) = -grad k := by
  unfold grad
  rw [u_sub h,um,mul_sub,mul_one,cos_pi_sub]
theorem anti {i j} (h : i ≤ j) (g : j ≤ M) : grad j ≤ grad i :=
  cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (u_nn _))
    (mul_le_of_le_one_right pi_pos.le (u1 g)) (mul_le_mul_of_nonneg_left (u_le.mpr h) pi_pos.le)
theorem positiveGrad {k} (h : 3*k ≤ M) : 1/2 ≤ grad k := by
  have a : u k ≤ 1/3 := by
    have e : (3:ℝ)*k ≤ 10000000000 := by unfold M at h;exact_mod_cast h
    unfold u;linarith
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (u_nn _))
    (by linarith [pi_pos]) (by linarith [mul_le_mul_of_nonneg_left a pi_pos.le])
theorem tangent {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ch b ≤ ch a + π*(cos (π*a)*(b-a)) := by
  have x : π*a ∈ Set.Icc 0 π := ⟨by positivity,mul_le_of_le_one_right pi_pos.le ha'⟩
  have y : π*b ∈ Set.Icc 0 π := ⟨by positivity,mul_le_of_le_one_right pi_pos.le hb'⟩
  have c := strictConcaveOn_sin_Icc.concaveOn
  unfold ch
  rcases lt_trichotomy a b with h|rfl|h
  · have p := mul_lt_mul_of_pos_left h pi_pos
    have t := c.slope_le_deriv x y p (differentiableAt_sin)
    rw [slope_def_field,Real.deriv_sin,div_le_iff₀ (sub_pos.mpr p)] at t
    linarith
  · simp
  have p := mul_lt_mul_of_pos_left h pi_pos
  have t := c.deriv_le_slope y x p (differentiableAt_sin)
  rw [slope_def_field,Real.deriv_sin,le_div_iff₀ (sub_pos.mpr p)] at t
  linarith
theorem band {d : ℝ} (l : u short ≤ d) (r : u short ≤ 1-d) :
    π*3/10 ≤ ch d ∧ -(1/2) ≤ upper*cos (π*d) ∧ upper*cos (π*d) ≤ 1/2 := by
  have p : u short = 45/100 := by norm_num [short,u]
  have e : π*3/10 ≤ ch (u short) := by
    apply le_trans _ (price (show short ≤ M by decide)).1
    apply le_trans (b := u 9600000000)
    · norm_num [u];linarith [pi_lt_d20]
    exact u_le.mpr (by decide +kernel)
  have f {x : ℝ} (h : u short ≤ x) (g : x ≤ 1/2) : π*3/10 ≤ ch x := by
    apply e.trans
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [mul_nonneg pi_pos.le (u_nn short),pi_pos]
    · linarith [mul_le_mul_of_nonneg_left g pi_pos.le]
    exact mul_le_mul_of_nonneg_left h pi_pos.le
  constructor
  · rcases le_total d (1/2) with t|t
    · exact f l t
    rw [← ch_ref d];exact f r (by linarith)
  have a := abs_cos_sub_cos_le (π*d) (π/2)
  rw [cos_pi_div_two,sub_zero] at a
  have b : |π*d-π/2| ≤ 1/5 := by
    rw [abs_le]
    constructor <;> linarith [pi_lt_four,mul_le_mul_of_nonneg_left
      (show 45/100 ≤ d by linarith) pi_pos.le,mul_le_mul_of_nonneg_left
      (show d ≤ 55/100 by linarith) pi_pos.le]
  have v := abs_le.mp (a.trans b)
  unfold upper rate;push_cast;constructor <;> linarith
theorem adjust {d t q : ℝ} (dl : u short ≤ d) (dr : u short ≤ 1-d)
    (tl : 0 ≤ t) (tr : t ≤ 1)
    (side : (d ≤ t ∧ 1/2 ≤ q) ∨ (t ≤ d ∧ q ≤ -1/2)) :
    upper*ch t + π*(q*(d-t)) ≤ upper*ch d := by
  have c := (band dl dr).2
  have h := mul_le_mul_of_nonneg_left (tangent ((u_nn _).trans dl)
    (by linarith [u_nn short]) tl tr) upperpos.le
  rcases side with ⟨a,b⟩|⟨a,b⟩
  · have k := left_fee q (d-t) π b (by linarith) pi_pos.le
    linarith only [k,h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c.2
      (sub_nonneg.mpr a)) pi_pos.le]
  have k := right_fee q (d-t) π b (by linarith) pi_pos.le
  linarith only [k,h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right c.1
    (sub_nonpos.mpr a)) pi_pos.le]
end
end A3.U

