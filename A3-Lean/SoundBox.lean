import Middle
namespace A3.U
open Real
noncomputable section
set_option maxHeartbeats 1700000
def upper : ℝ := (rate:ℝ)/1000000
theorem upperpos : 0 < upper := by norm_num [upper,rate]
def Far (x y : ℝ) := u short < y-x ∧ u short < 1-(y-x)
theorem pay {a b : ℕ} (h : 1000000*a ≤ rate*b) : u a ≤ upper * u b := by
  have r : (1000000:ℝ)*a ≤ (rate:ℝ)*b := by exact_mod_cast h
  unfold u upper;linarith
theorem increasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/2) :
    ch x ≤ ch y := by
  have z := ch_abs (show |x| ≤ y by rwa [abs_of_nonneg hx]) hy
  exact (le_abs_self _).trans z
theorem chordLower {a b c d : ℕ} {x y : ℝ}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (hd : d ≤ M)
    (u₁ : u a ≤ x) (u₂ : x ≤ u b) (v₁ : u c ≤ y) (v₂ : y ≤ u d) :
    u (min (low (c-b)) (low (d-a))) ≤ ch (y-x) := by
  have ad := ab.trans (bc.trans cd)
  rcases le_total (y-x) (1/2) with e|e
  · apply le_trans (u_le.mpr (min_le_left _ _))
    apply (price (show c-b ≤ M by omega)).1.trans
    apply increasing (u_nn _) _ e
    rw [u_sub bc];linarith
  apply le_trans (u_le.mpr (min_le_right _ _))
  apply (price (show d-a ≤ M by omega)).1.trans
  change ch (u (d-a)) ≤ _
  rw [← ch_ref (y-x),← ch_ref (u (d-a))]
  apply increasing (sub_nonneg.mpr (u1 (by omega))) _ (by linarith)
  rw [u_sub ad];linarith
variable {n : ℕ} [NeZero n] {fs : List Fan} {f g : Fan} {x y : ℝ}
theorem soundBox (hn : Large n) (mf : f ∈ fs) (mg : g ∈ fs)
    (gf : good f = true) (gg : good g = true) (far : Far x y)
    {a b c d : ℕ} (h : InBox f a b x) (k : InBox g c d y) (bc : b ≤ c)
    {t : Tree} (p : covers fs f g t a b c d = true) :
    R n fs x y (upper*ch (y-x)) := by
  induction t generalizing a b c d with
  | near =>
    simp only [covers,decide_eq_true_eq] at p
    rcases p with z|z
    · have r := u_le.mpr z
      rw [u_add] at r
      linarith only [r,h.lo,k.hi,far.1]
    have r := u_le.mpr z
    rw [u_add,u_add,um] at r
    linarith only [r,h.hi,k.lo,far.2]
  | run i j ps =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨a₁,a₂⟩ := exit_ok hn mf gf h i
    obtain ⟨b₁,b₂⟩ := exit_ok hn mg gg k j
    apply ((a₂.plus (way_ok hn p.1 a₁ b₁)).plus b₂.flip).inc
    rw [← u_add,← u_add]
    apply (pay p.2).trans
    have hd := k.right.trans (show g.s.r ≤ M from (of_decide_eq_true gg).1)
    exact mul_le_mul_of_nonneg_left (chordLower h.ord bc k.ord hd h.lo h.hi k.lo k.hi) upperpos.le
  | hor _ _ left right =>
    simp only [covers,Bool.and_eq_true] at p
    obtain ⟨l,r,s,t⟩ := h
    have ab := u_le.mp (s.trans t)
    rcases le_total x (u ((a+b)/2)) with z|z
    · exact left ⟨l,by omega,s,z⟩ k (by omega) p.1
    exact right ⟨by omega,r,z,t⟩ k bc p.2
  | ver _ _ left right =>
    simp only [covers,Bool.and_eq_true] at p
    obtain ⟨l,r,s,t⟩ := k
    have cd := u_le.mp (s.trans t)
    rcases le_total y (u ((c+d)/2)) with z|z
    · exact left h ⟨l,by omega,s,z⟩ bc p.1
    exact right h ⟨by omega,r,z,t⟩ (by omega) p.2

def CrossOK (fs : List Fan) (f g : Fan) := ∀ (n : ℕ) [NeZero n], Large n →
  ∀ x y, Far x y → u f.s.l ≤ x → x ≤ u f.s.r → u g.s.l ≤ y → y ≤ u g.s.r →
    R n fs x y (upper*ch (y-x))
theorem rootBox (mf : f ∈ fs) (mg : g ∈ fs) (gf : good f = true) (gg : good g = true)
    (bc : f.s.r ≤ g.s.l) {t} (p : covers fs f g t f.s.l f.s.r g.s.l g.s.r = true) :
    CrossOK fs f g := by
  intro n _ hn x y far a b c d
  exact soundBox hn mf mg gf gg far ⟨le_rfl,le_rfl,a,b⟩ ⟨le_rfl,le_rfl,c,d⟩ bc p
end
end A3.U
