import Travel
import Mathlib.Analysis.Convex.Deriv
namespace A3.U
open Real
noncomputable section
set_option maxHeartbeats 1200000
def rate : ℕ := 1445290
def short : ℕ := 4500000000
def upper : ℝ := (rate:ℝ)/1000000
theorem upperpos : 0 < upper := by norm_num [upper,rate]
def Far (x y : ℝ) := u short < y-x ∧ u short < 1-(y-x)
theorem pay {a b : ℕ} (h : 1000000*a ≤ rate*b) : u a ≤ upper * u b := by
  have r : (1000000:ℝ)*a ≤ (rate:ℝ)*b := by exact_mod_cast h
  unfold u upper;linarith
theorem atShort : π*u short ≤ upper*ch (u short) := by
  have h : short ≤ M := by decide
  apply (arc_ok h).trans
  apply (pay (a := arc short) (b := low short) (by decide +kernel)).trans
  exact mul_le_mul_of_nonneg_left (price h).1 upperpos.le
theorem shortBound {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ u short) :
    π*x ≤ upper*ch x := by
  have p : 0 < u short := by norm_num [u,short]
  let a := x / u short
  have an : 0 ≤ a := div_nonneg hx p.le
  have au : a ≤ 1 := (div_le_one p).mpr hs
  have e : a * (π * u short) = π*x := by unfold a;field_simp
  have y : a * ch (u short) ≤ ch x := by
    have w := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
      (show π*u short ∈ Set.Icc 0 π from ⟨by positivity,
        mul_le_of_le_one_right pi_pos.le (u1 (by decide))⟩)
      (sub_nonneg.mpr au) an (sub_add_cancel 1 a)
    simpa [smul_eq_mul,e,ch] using w
  linarith only [e,mul_le_mul_of_nonneg_left atShort an,mul_le_mul_of_nonneg_left y upperpos.le]

variable {n : ℕ} [NeZero n] (fs : List Fan)
theorem rim {i j : Fin n} (h : i ≤ j) (l : ¬ Far (frac n i) (frac n j)) :
    Route (regular n) (net n fs) i j (2*(upper*ch (frac n j-frac n i))) := by
  have z : 0 ≤ frac n j-frac n i := sub_nonneg.mpr ((fle n).2 h)
  have w : frac n j-frac n i ≤ 1 := by linarith [fpos n i,f1 n j.isLt.le]
  unfold Far at l
  rw [not_and_or] at l
  rcases l with l|l
  · have q := along n fs (show i.val ≤ j.val from h) j.isLt.le
    simp only [tag,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Fin.eta] at q
    exact q.weaken (by linarith only [shortBound z (le_of_not_gt l)])
  have a := along n fs (show j.val ≤ n from j.isLt.le) le_rfl
  have b := along n fs (Nat.zero_le i.val) i.isLt.le
  have o : tag n n = tag n 0 := by simp [tag]
  rw [o,fn] at a
  rw [f0] at b
  have q := (a.add b).rev (sym n fs)
  simp only [tag,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt i.isLt,Fin.eta] at q
  apply q.weaken
  have t := shortBound (sub_nonneg.mpr w) (le_of_not_gt l)
  rw [ch_ref] at t
  linarith only [t]
end
end A3.U
