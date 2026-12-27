import Geometry
import Generic
namespace A3.L
noncomputable section
set_option maxHeartbeats 2000000
abbrev V := Fin 35
def Z (i : V) : Pt := ((dig X i : ℝ)-45000,(dig Y i : ℝ)-45000)
def lo : ℝ := 144530000000000000001 / 100000000000000000000
theorem area (a b c : V) :
    orient (Z a) (Z b) (Z c) = (pos X Y a b c : ℝ) - pos X Y a c b := by
  unfold Z orient pos; dsimp; push_cast; ring
theorem side_ok (a b c : V) : side X Y a b c = true ↔ 0 < orient (Z a) (Z b) (Z c) := by
  rw [area,sub_pos]; simp [side]
theorem swap (a b c : Pt) : orient a c b = -orient a b c := by unfold orient; ring
theorem clash_ok {a b i j : V} (h : clash X Y a b i j = true) : Strict (Z a) (Z b) (Z i) (Z j) := by
  simp only [clash,Bool.and_eq_true,Bool.or_eq_true,side_ok] at h
  rw [swap (Z a) (Z b) (Z j), swap (Z a) (Z b) (Z i),swap (Z i) (Z j) (Z b),
    swap (Z i) (Z j) (Z a)] at h
  simpa only [Strict,mul_neg_iff,neg_pos] using h
theorem gap_sq (a b : ℕ) : (gap a b : ℝ)^2 = ((a:ℝ)-b)^2 := by
  unfold gap
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]; ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
theorem w_ok {i j : V} (h : i < j) :
    0 < dst (Z i) (Z j) ∧ W i j ≤ 100000 * dst (Z i) (Z j) ∧ 100000 * dst (Z i) (Z j) < (W i j:ℝ)+1 := by
  have k := pair_ok size_ok h
  simp only [decide_eq_true_eq] at k
  have e : (sqD X Y i j:ℝ) = (100000 * dst (Z i) (Z j))^2 := by
    rw [mul_pow,dst_sq]; unfold sqD Z; dsimp; push_cast; rw [gap_sq,gap_sq]; ring
  have p : (0:ℝ) < W i j := by exact_mod_cast k.1
  have l : (W i j:ℝ)^2 ≤ (sqD X Y i j:ℝ) := by exact_mod_cast k.2.1
  have u : (sqD X Y i j:ℝ) < ((W i j:ℝ)+1)^2 := by exact_mod_cast k.2.2
  rw [e] at l u
  have := dst_nn (Z i) (Z j)
  refine ⟨?_,?_,?_⟩ <;> nlinarith
theorem simpleZ : Simple Z := by
  have inj : ∀ i j : V, i < j → Z i ≠ Z j := by
    intro i j h e
    have r := (w_ok h).1
    rw [e] at r
    simp [dst] at r
  have aux : ∀ i j k : V, i < j → i ≠ k → j ≠ k → orient (Z i) (Z j) (Z k) ≠ 0 := by
    intro i j k h u v
    have g := every_ok (pair_ok gen_ok h) k.isLt
    simp only [decide_eq_true_eq] at g
    have t := (g.resolve_left (mt Fin.ext u)).resolve_left (mt Fin.ext v)
    rw [area,sub_ne_zero]
    exact_mod_cast t
  constructor
  · intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (inj i j h he).elim
    · exact h
    exact (inj j i h he.symm).elim
  intro i j k h u v
  rcases lt_or_gt_of_ne h with g|g
  · exact aux i j k g u v
  rw [show orient (Z i) (Z j) (Z k) = -orient (Z j) (Z i) (Z k) by unfold orient; ring]
  exact neg_ne_zero.mpr (aux j i k g v u)

def Need (q : ℕ) := ∀ G : Graph 35, Plane Z G → Bound Z G lo →
  ∃ i j : V, i < j ∧ G i j ∧ q.testBit (idx i j)
theorem fromCert (a b : V) (ab : a < b) (p : ℕ) {q : ℕ}
    (h : cert W a b p q = true) : Need q := by
  intro G s g
  by_contra bad
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at h
  let f := fun i : V => (dig p i : ℝ)
  have inc : ∀ i j : V, i < j → G i j → f i ≤ f j + 100000 * dst (Z i) (Z j) ∧
      f j ≤ f i + 100000 * dst (Z i) (Z j) := by
    intro i j ij e
    have z := pair_ok h.2 ij
    have r : ¬ q.testBit (idx i j) = true := fun t => bad ⟨i,j,ij,e,t⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
    have d := z.resolve_left r
    have u : f i ≤ f j + (W i j:ℝ) := by unfold f; exact_mod_cast d.1
    have v : f j ≤ f i + (W i j:ℝ) := by unfold f; exact_mod_cast d.2
    exact ⟨u.trans (by gcongr; exact (w_ok ij).2.1),v.trans (by gcongr; exact (w_ok ij).2.1)⟩
  have walk : ∀ {i j d}, Walk Z G i j d → f j ≤ f i + 100000 * d := by
    intro i j d w
    induction w with
    | stay => simp
    | @step i j e =>
      rcases lt_trichotomy i j with t|rfl|t
      · exact (inc i j t e).2
      · exact (s.irr i e).elim
      rw [dst_comm]; exact (inc j i t (s.symm e)).1
    | join _ _ u v => linarith
  obtain ⟨d,r,c⟩ := g a b
  have t : 144530000000000000001*((W a b:ℝ)+1) + 100000000000000000000*f a < 100000000000000000000*f b := by
    unfold f; exact_mod_cast h.1
  unfold lo at c
  linarith only [c,walk r,t,(w_ok ab).2.2]

theorem bits {q x r : ℕ} (h : (r ||| x) ||| q = r ||| x) (i : ℕ) (k : q.testBit i)
    (z : ¬r.testBit i) : x.testBit i := by
  have u := congrArg (fun t : ℕ => t.testBit i) h
  simpa [Nat.testBit_or,k,z] using u.symm

theorem combine (a b : V) {c x y r : ℕ} (cross : checked X Y a b c = true)
    (l : Need x) (u : Need y)
    (hx : (r ||| c) ||| x = r ||| c)
    (hy : (r ||| 2^idx a b) ||| y = r ||| 2^idx a b) : Need r := by
  intro G s g
  obtain ⟨i,j,ij,e,h⟩ := l G s g
  obtain ⟨k,t,kt,d,z⟩ := u G s g
  by_cases p : r.testBit (idx i j)
  · exact ⟨i,j,ij,e,p⟩
  by_cases m : r.testBit (idx k t)
  · exact ⟨k,t,kt,d,m⟩
  have f := bits hx _ h p
  have w := bits hy _ z m
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at w
  unfold idx at w
  obtain ⟨rfl,rfl⟩ : a = k ∧ b = t := by constructor <;> apply Fin.ext <;> omega
  have o := pair_ok cross ij
  simp only [f,Bool.not_true,Bool.false_or] at o
  exact (freeStrict s d e (clash_ok o)).elim
theorem exclude (h : Need 0) : ¬ Attains Z lo := by
  rintro ⟨G,s,g⟩
  obtain ⟨i,j,_,_,k⟩ := h G s.1 g
  simp at k
end
end A3.L
