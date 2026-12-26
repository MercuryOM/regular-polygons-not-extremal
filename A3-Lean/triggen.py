from math import factorial as fact
from pathlib import Path
D=fact(21)*10**(20*21-10)
def part(k):return f'{fact(21)//fact(k)*10**(20*(21-k))} * z^{k}'
def pol(r):return ' +\n  '.join(part(k) for k in range(r,21,4))
Path("Taylor.lean").write_text(f"""import Base
namespace A3.U
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
def M : ℕ := 10000000000
def D : ℕ := {D}
def plus (z : ℕ) := {pol(1)}
def minus (z : ℕ) := {pol(3)}
def low (t : ℕ) :=
  let z := 31415926536*t
  plus z / D - (minus z / D + 2)
def high (t : ℕ) :=
  let z := 31415926536*t
  ((plus z + z^21) / D + 2) - minus z / D
def arc (t : ℕ) := 31415926536*t / M + 1
noncomputable section
open Real
def u (t : ℕ) : ℝ := (t:ℝ)/10000000000
theorem tay (z : ℕ) :
    (plus z:ℝ) / D - (minus z:ℝ) / D ≤ 10000000000 * sin ((z:ℝ)/10^20) ∧
    10000000000 * sin ((z:ℝ)/10^20) ≤ ((plus z:ℝ) + (z:ℝ)^21)/D - (minus z:ℝ)/D := by
  by_cases hz : z = 0
  · subst z; norm_num [plus,minus,D]
  have hp : 0 < (z:ℝ)/10^20 := by positivity
  have l := (Real.sum_lt_sin_of_pos hp (show Even 10 by decide) (by decide)).le
  have h := (Real.sin_lt_sum_of_pos hp (show Odd 11 by decide)).le
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left l (by norm_num))
    norm_num [Finset.sum_range_succ,Nat.factorial,plus,minus,D]
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left h (by norm_num)) (le_of_eq ?_)
    norm_num [Finset.sum_range_succ,Nat.factorial,plus,minus,D]
    ring
end
end A3.U
""",encoding='utf8')
