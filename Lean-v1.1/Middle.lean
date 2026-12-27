import Travel
namespace A3.U
def gap (a b : ℕ) := (a-b)+(b-a)
def within (f : Fan) (a b : ℕ) := decide (f.s.l ≤ a ∧ a ≤ f.s.r ∧ f.hub = b)
def linked (fs : List Fan) (a b : ℕ) := fs.any fun f => within f a b
def link (fs : List Fan) (a b : ℕ) :=
  if (a = 0 ∧ b = M) ∨ (a = M ∧ b = 0) then 0 else
  if linked fs a b || linked fs b a then high (gap a b) else arc (gap a b)
def way (fs : List Fan) (b : ℕ) : List ℕ → ℕ → ℕ
  | [], a => link fs a b
  | p::ps, a => link fs a p + way fs b ps p
def port (f : Fan) (k : ℕ) := if k = 0 then f.s.l else if k = 1 then f.s.r else f.hub
noncomputable section
open Real
set_option maxHeartbeats 2000000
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
def halfStep (n : ℕ) := 1/(2*(n:ℝ))
omit [NeZero n] in
theorem perturb {x y a b : ℝ} (ha : |angle n x-x| ≤ a) (hb : |angle n y-y| ≤ b) :
    |(angle n y-angle n x)-(y-x)| ≤ a+b := by
  rw [abs_le];constructor <;> linarith [abs_le.mp ha, abs_le.mp hb]
theorem arcR {x y a b : ℝ} (hx : x ≤ 1) (hy : y ≤ 1)
    (ha : |angle n x-x| ≤ a) (hb : |angle n y-y| ≤ b) :
    R n fs x y (π*|y-x| + π*(a+b)) := by
  apply (perimeter n fs hx hy).inc
  have t := (abs_sub_abs_le_abs_sub _ _).trans (perturb ha hb)
  linarith only [mul_le_mul_of_nonneg_left t pi_pos.le]
theorem spokeR {x a : ℝ} {f : Fan} (mem : f ∈ fs) (hx : x ≤ 1) (hf : f.hub ≤ M)
    (l : u f.s.l ≤ x) (r : x ≤ u f.s.r) (ha : |angle n x-x| ≤ a) :
    R n fs x (u f.hub) (|ch (u f.hub-x)| + π*(a+halfStep n)) := by
  apply (spoke n fs mem hx hf l r).inc
  unfold ch
  have d := abs_sin_sub_sin_le (π*(angle n (u f.hub)-angle n x)) (π*(u f.hub-x))
  rw [← mul_sub,abs_mul,abs_of_pos pi_pos] at d
  have t := mul_le_mul_of_nonneg_left (perturb ha (angle_err n (u_nn f.hub))) pi_pos.le
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans (d.trans t))
def loss (n : ℕ) := π*halfStep n
theorem chordLink {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M)
    (h : linked fs a b = true) :
    R n fs (u a) (u b) (u (high (gap a b))+2*loss n) := by
  obtain ⟨f,m,r⟩ := List.any_eq_true.mp h
  simp only [within,decide_eq_true_eq] at r
  obtain ⟨l,q,rfl⟩ := r
  apply (spokeR m (u1 ha) hb (u_le.mpr l) (u_le.mpr q) (angle_err n (u_nn a))).inc
  unfold loss halfStep;linarith only [(gap_ok ha hb).2.2]
theorem link_ok {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    R n fs (u a) (u b) (u (link fs a b)+2*loss n) := by
  unfold link
  split
  next h =>
    have e : snap n (u a) = snap n (u b) := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [seam]
    unfold R
    rw [e,uz]
    exact ⟨_,.stay _,by unfold loss halfStep;positivity⟩
  split
  next h =>
    rcases Bool.or_eq_true _ _ |>.mp h with l|l
    · exact chordLink ha hb l
    rw [show gap a b = gap b a by unfold gap;omega]
    exact (chordLink hb ha l).flip
  apply (arcR (u1 ha) (u1 hb) (angle_err n (u_nn _)) (angle_err n (u_nn _))).inc
  rw [(gap_ok ha hb).2.1];unfold loss halfStep
  linarith only [arc_ok (gap_ok ha hb).1]
theorem way_ok {ps : List ℕ} (hp : ps.all (fun p => decide (p ≤ M)) = true)
    {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    R n fs (u a) (u b) (u (way fs b ps a)+2*(ps.length+1:ℝ)*loss n) := by
  induction ps generalizing a with
  | nil => simpa [way] using (link_ok (n:=n) (fs:=fs) ha hb)
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hp
    apply ((link_ok ha hp.1).plus (ih hp.2 hp.1)).inc
    rw [way,u_add,List.length_cons];push_cast;exact le_of_eq (by ring)
end
end A3.U

