import Layout
import Scalar
namespace A3.U
open Real
noncomputable section
set_option maxHeartbeats 1600000
variable (n : ℕ) [NeZero n] (fs : List Fan)
def snap (x : ℝ) := tag n (down n x)
def angle (x : ℝ) := frac n (down n x)
def R (x y c : ℝ) := Route (regular n) (net n fs) (snap n x) (snap n y) (2*c)
theorem exactDown (i : ℕ) : down n (frac n i) = i := by
  unfold down frac
  rw [div_mul_cancel₀ _ (by exact_mod_cast (NeZero.ne n : n ≠ 0)),Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith
theorem fix (i : Fin n) : snap n (frac n i) = i := by
  unfold snap tag; simp [exactDown,Nat.mod_eq_of_lt i.isLt]
theorem angle_err {x} (hx : 0 ≤ x) : |angle n x - x| ≤ 1/(2*n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact snap_bound x n _ hn (Nat.floor_le (by positivity)) (Nat.lt_floor_add_one _)
theorem fixed_angle (i : Fin n) : angle n (frac n i) = frac n i := by
  unfold angle;rw [exactDown]
theorem seam : snap n 1 = snap n 0 := by
  conv_lhs => rw [← fn n]
  conv_rhs => rw [← f0 n]
  simp [snap,exactDown,tag]
theorem rawStep {i j} (h : Raw n fs i j) :
    Route (regular n) (net n fs) i j (dst (regular n i) (regular n j)) := by
  by_cases a : i = j
  · subst j;exact ⟨_,.stay _,dst_nn _ _⟩
  exact ⟨_,.step ⟨a,Or.inl h⟩,le_rfl⟩
theorem along {a b} (ab : a ≤ b) (hb : b ≤ n) :
    Route (regular n) (net n fs) (tag n a) (tag n b) (2*(π*(frac n b-frac n a))) := by
  induction b,ab using Nat.le_induction with
  | base => exact ⟨_,.stay _,by ring_nf;exact le_rfl⟩
  | succ b _ ih =>
    have z : Raw n fs (tag n b) (tag n (b+1)) :=
      ⟨b,b+1,by omega,hb,rfl,rfl,Or.inl rfl⟩
    apply ((ih (by omega)).add (rawStep n fs z)).weaken
    rw [tag_site n (show b ≤ n by omega),tag_site n hb,chord,abs_of_nonneg
      (ch_nn (sub_nonneg.mpr ((fle n).mpr (Nat.le_succ b)))
      (by linarith [f1 n hb,fpos n b]))]
    unfold ch
    linarith only [Real.sin_le (mul_nonneg pi_pos.le
      (sub_nonneg.mpr ((fle n).mpr (Nat.le_succ b))))]
theorem perimeter {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    R n fs x y (π*|angle n y - angle n x|) := by
  unfold angle
  rcases le_total (down n x) (down n y) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr ((fle n).mpr h))]
    exact along n fs h (down_le n hy)
  rw [abs_of_nonpos (sub_nonpos.mpr ((fle n).mpr h)),neg_sub]
  exact (along n fs h (down_le n hx)).rev (sym n fs)
theorem spoke {x : ℝ} {f : Fan} (mem : f ∈ fs) (hx : x ≤ 1) (hf : f.hub ≤ M)
    (l : u f.s.l ≤ x) (r : x ≤ u f.s.r) :
    R n fs x (u f.hub) |ch (angle n (u f.hub) - angle n x)| := by
  have a := down_le n hx
  have b := down_le n (u1 hf)
  have e := rawStep n fs (show Raw n fs (tag n (down n x)) (tag n (down n (u f.hub))) from
    ⟨_,_,a,b,rfl,rfl,Or.inr ⟨f,mem,⟨down_mono n l,down_mono n r⟩,le_rfl,le_rfl⟩⟩)
  rw [tag_site n a,tag_site n b,chord] at e
  exact e
variable {n fs} {x y z a b : ℝ}
theorem R.plus (h : R n fs x y a) (k : R n fs y z b) : R n fs x z (a+b) := by
  unfold R;rw [mul_add];exact Route.add h k
theorem R.flip (h : R n fs x y a) : R n fs y x a := Route.rev h (sym n fs)
theorem R.inc (h : R n fs x y a) (l : a ≤ b) : R n fs x y b :=
  Route.weaken h (by gcongr)
end
end A3.U
