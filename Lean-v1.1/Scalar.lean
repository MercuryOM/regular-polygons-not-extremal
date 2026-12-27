import Base
namespace A3.U
theorem snap_bound (x n k : ℝ) (h : 0 < n) (a : k ≤ x*n+1/2) (b : x*n+1/2 < k+1) : |k/n-x| ≤ 1/(2*n) := by
  have h1 : |k - x * n| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |k / n - x| = |(k - x * n) / n| := by congr 1; field_simp
    _ = |k - x * n| / n := by rw [abs_div, abs_of_pos h]
    _ ≤ (1 / 2) / n := by gcongr
    _ = 1 / (2 * n) := by ring

theorem split_fee (A B X Y : ℝ) (h : (A+B)*X ≤ 0) : A*X+B*Y ≤ B*(Y-X) := by
  have h1 : A * X + B * X = (A + B) * X := by ring
  have h2 : B * (Y - X) = B * Y - B * X := by ring
  linarith

theorem split_rev (A B X Y : ℝ) (h : (A+B)*Y ≤ 0) : A*X+B*Y ≤ -A*(Y-X) := by
  have heq : -A * (Y - X) - (A * X + B * Y) = -((A + B) * Y) := by ring
  linarith

theorem left_fee (q z p : ℝ) (h : 1/2 ≤ q) (a : z ≤ 0) (b : 0 ≤ p) : p*(q*z) ≤ p*(z/2) := by
  have hz : q * z ≤ z / 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hz b

theorem right_fee (q z p : ℝ) (h : q ≤ -1/2) (a : 0 ≤ z) (b : 0 ≤ p) : p*(q*z) ≤ p*(-z/2) := by
  nlinarith [mul_nonneg b a]

theorem shift_loss (n p d : ℝ) (hn : 0 < n) (_hp : 0 ≤ p) (hd : p*3/10 ≤ d) : 6*p/n ≤ 20/n*d := by
  have h : 6 * p ≤ 20 * d := by linarith
  have hn' : 0 ≤ 1 / n := by positivity
  calc
    6 * p / n = (6 * p) * (1 / n) := by ring
    _ ≤ (20 * d) * (1 / n) := by nlinarith
    _ = 20 / n * d := by ring

end A3.U
