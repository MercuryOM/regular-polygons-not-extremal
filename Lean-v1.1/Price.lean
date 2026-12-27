import Taylor
namespace A3.U
open Real
noncomputable section
set_option maxHeartbeats 1000000
theorem u_nn (i : ℕ) : 0 ≤ u i := by unfold u; positivity
theorem u_le {i j} : u i ≤ u j ↔ i ≤ j := by unfold u; rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 10000000000), Nat.cast_le]
@[simp] theorem uz : u 0 = 0 := by simp [u]
@[simp] theorem um : u M = 1 := by norm_num [u,M]
theorem u1 {i} (hi : i ≤ M) : u i ≤ 1 := um ▸ (u_le.mpr hi)
theorem u_add (a b) : u (a+b) = u a + u b := by unfold u; push_cast; ring
theorem u_sub {a b} (h : b ≤ a) : u (a-b) = u a - u b := by unfold u; rw [Nat.cast_sub h]; ring
theorem intDiv (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b < ((a/b:ℕ):ℝ) + 1 := by
  have p : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ p,div_lt_iff₀ p]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  have q : a < (a/b+1)*b := by
    rw [add_mul,one_mul,mul_comm (a/b)]
    have := Nat.mod_add_div a b
    have := Nat.mod_lt a hb
    omega
  exact_mod_cast q

theorem arc_ok {i : ℕ} (_h : i ≤ M) : π * u i ≤ u (arc i) := by
  have o := (intDiv (31415926536*i) M (by decide)).2
  unfold arc u M at *
  push_cast at *
  linarith only [o,mul_le_mul_of_nonneg_right pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) i)]
theorem price {i : ℕ} (h : i ≤ M) :
    u (low i) ≤ sin (π*u i) ∧ sin (π*u i) ≤ u (high i) := by
  let z := 31415926536*i
  have he : |(z:ℝ)/10^20 - π*u i| ≤ 1/10000000000 := by
    have t : (i:ℝ) ≤ 10000000000 := by unfold M at h; exact_mod_cast h
    unfold z u
    push_cast
    rw [abs_le]
    have v : 0 ≤ (i:ℝ) := by positivity
    constructor <;> nlinarith only [t,v,mul_le_mul_of_nonneg_right pi_gt_d20.le v,
      mul_le_mul_of_nonneg_right pi_lt_d20.le v]
  have se := abs_le.mp ((abs_sin_sub_sin_le _ _).trans he)
  have l := intDiv (plus z) D (by decide)
  have r := intDiv (minus z) D (by decide)
  have w := intDiv (plus z + z^21) D (by decide)
  push_cast at w
  have y := tay z
  have nn := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (u_nn i))
    (mul_le_of_le_one_right pi_pos.le (u1 h))
  unfold u at se nn
  constructor
  · change u (plus z / D - (minus z / D + 2)) ≤ _
    rcases le_total (plus z / D) (minus z / D + 2) with a|a
    · rw [Nat.sub_eq_zero_of_le a,uz]; exact nn
    rw [u_sub a]
    unfold u; push_cast
    linarith only [l.1,r.2,y.1,se.2]
  change _ ≤ u (((plus z + z^21)/D + 2) - minus z / D)
  have a : minus z / D ≤ (plus z + z^21)/D + 2 := by
    by_contra! t
    have d : (((plus z + z^21)/D:ℕ):ℝ) + 2 < ((minus z / D:ℕ):ℝ) := by exact_mod_cast t
    linarith only [d,w.2,r.1,y.2,se.1,nn]
  rw [u_sub a]
  unfold u; push_cast
  linarith only [w.2,r.1,y.2,se.1]
end
end A3.U
