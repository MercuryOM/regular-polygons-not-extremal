import Circle
namespace A3.U
noncomputable section
open Real
set_option maxHeartbeats 1200000
def alt (a b c d : ℕ) :=
  (a<c ∧ c<b ∧ b<d) ∨ (a<d ∧ d<b ∧ b<c) ∨ (c<a ∧ a<d ∧ d<b) ∨ (d<a ∧ a<c ∧ c<b) ∨
  (b<c ∧ c<a ∧ a<d) ∨ (b<d ∧ d<a ∧ a<c) ∨ (c<b ∧ b<d ∧ d<a) ∨ (d<b ∧ b<c ∧ c<a)
theorem rev1 {a b c d} (p : Strict a b c d) : Strict b a c d := by
  have r (x) : orient b a x = -orient a b x := by unfold orient;ring
  simpa [Strict,r,mul_comm] using p
theorem rev2 {a b c d} (p : Strict a b c d) : Strict a b d c :=
  let z := rev1 (a:=c) (b:=d) (c:=a) (d:=b) ⟨p.2,p.1⟩
  ⟨z.2,z.1⟩
variable {n : ℕ} [NeZero n]
private theorem signOrder {a b c : ℕ} (ab : a ≤ b) (hb : b ≤ n) (hc : c ≤ n) :
    let o := orient (circ (frac n a)) (circ (frac n b)) (circ (frac n c))
    (o < 0 → a < c ∧ c < b) ∧ (0 < o → c < a ∨ b < c) := by
  have nn {i j : ℕ} (h : i ≤ j) (k : j ≤ n) : 0 ≤ ch (frac n j-frac n i) :=
    ch_nn (sub_nonneg.mpr ((fle n).2 h)) (by linarith [f1 n k,fpos n i])
  have np {i j : ℕ} (h : i ≤ j) (k : j ≤ n) : ch (frac n i-frac n j) ≤ 0 := by
    rw [← neg_sub, ch_neg]; exact neg_nonpos.mpr (nn h k)
  dsimp only
  rw [turn]
  have g := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (nn ab hb)
  constructor
  · intro h
    constructor
    · by_contra! l
      exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos g (np (l.trans ab) hb)) (np l (ab.trans hb)))
    by_contra! l
    exact h.not_ge (mul_nonneg (mul_nonneg g (nn l hc)) (nn (ab.trans l) hc))
  intro h
  by_contra! r
  exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos g (np r.2 hb))
    (nn r.1 hc))
theorem interlace {a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n)
    (h : Strict (regular n (tag n a)) (regular n (tag n b)) (regular n (tag n c))
      (regular n (tag n d))) : alt a b c d := by
  rw [tag_site n ha,tag_site n hb,tag_site n hc,tag_site n hd] at h
  have aux {i j} (ij : i ≤ j) (hj : j ≤ n)
      (p : Strict (circ (frac n i)) (circ (frac n j)) (circ (frac n c)) (circ (frac n d))) :
      alt i j c d := by
    obtain ⟨x,y⟩ := signOrder ij hj hc
    obtain ⟨z,w⟩ := signOrder ij hj hd
    rcases mul_neg_iff.mp p.1 with ⟨l,r⟩|⟨l,r⟩
    · have := y l; have := z r; unfold alt; omega
    have := x l; have := w r; unfold alt; omega
  rcases le_total a b with l|l
  · exact aux l hb h
  have t := aux l ha (rev1 h)
  unfold alt at *; tauto
end
end A3.U
