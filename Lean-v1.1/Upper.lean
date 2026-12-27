import Whole
namespace A3.U
noncomputable section
variable {n : ℕ} [NeZero n]
theorem ordered {i j : Fin n} (h : i ≤ j) :
    Route (regular n) (net n layout) i j ((upper+20/n)*dst (regular n i) (regular n j)) := by
  have p := ch_nn (sub_nonneg.mpr ((fle n).mpr (show i.val ≤ j.val from h)))
    (by linarith [fpos n i,f1 n j.isLt.le])
  have z : dst (regular n i) (regular n j) = 2*ch (frac n j - frac n i) := by
    unfold regular;rw [chord,abs_of_nonneg p]
  rw [z,mul_left_comm]
  by_cases l : Far (frac n i) (frac n j)
  · have r := farOK (fixed_angle n i) (fixed_angle n j) l (fpos n i) (f1 n i.isLt.le) (f1 n j.isLt.le)
    unfold GoalR R at r
    rwa [fix,fix] at r
  apply (rim layout h l).weaken
  have a : 0 ≤ 20/(n:ℝ) := by positivity
  linarith only [mul_nonneg a p]
theorem regularUpper (n : ℕ) [NeZero n] : Attains (regular n) (upper+20/n) := by
  apply complete (planar n layout tidy)
  intro i j
  rcases le_total i j with h|h
  · exact ordered h
  rw [dst_comm]
  exact (ordered h).rev (sym n layout)
#print axioms regularUpper
end
end A3.U
