import Whole
import Short
namespace A3.U
noncomputable section
variable {n : ℕ} [NeZero n]
theorem ordered (hn : Large n) {i j : Fin n} (h : i ≤ j) :
    Route (regular n) (net n layout) i j (upper*dst (regular n i) (regular n j)) := by
  have p := ch_nn (sub_nonneg.mpr ((fle n).mpr (show i.val ≤ j.val from h)))
    (by linarith [fpos n i,f1 n j.isLt.le])
  have z : dst (regular n i) (regular n j) = 2*ch (frac n j - frac n i) := by
    unfold regular;rw [chord,abs_of_nonneg p]
  rw [z,mul_left_comm]
  by_cases l : Far (frac n i) (frac n j)
  · have r := farOK n hn _ _ l (fpos n i) (f1 n i.isLt.le) (f1 n j.isLt.le)
    unfold R at r
    rwa [fix,fix] at r
  exact rim layout h l
theorem regularUpper (hn : Large n) : Attains (regular n) upper := by
  apply complete (planar n layout tidy)
  intro i j
  rcases le_total i j with h|h
  · exact ordered hn h
  rw [dst_comm]
  exact (ordered hn h).rev (sym n layout)
#print axioms regularUpper
end
end A3.U
