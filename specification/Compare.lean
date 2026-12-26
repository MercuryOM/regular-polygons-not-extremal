import Question
import Base

namespace Paper
variable {n : ℕ} {p : Sites n} {E : Edges n} {s : Bool}
  {i j k : Fin n} {x y : ℝ}

theorem openSeg {a b c : Point} : between a b c ↔
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ c = A3.mix a b t := by
  constructor
  · rintro ⟨t,h,l,u,v⟩
    refine ⟨t,h,l,Prod.ext ?_ ?_⟩
    · rw [u]; simp only [A3.mix]; ring
    · rw [v]; simp only [A3.mix]; ring
  rintro ⟨t,h,l,rfl⟩
  exact ⟨t,h,l,by simp only [A3.mix]; ring,by simp only [A3.mix]; ring⟩

theorem admissible_iff (ok : s = true → A3.Simple p) :
    admissible s p E ↔ A3.Plane p E := by
  constructor
  · rintro ⟨r,d,h,_⟩
    refine ⟨fun e => d _ _ e,r,?_⟩
    rintro i j k l a b v w ⟨t,u,pt,qt,pu,qu,e⟩
    have z := h i j k l a b _ (openSeg.mpr ⟨t,pt,qt,rfl⟩) (openSeg.mpr ⟨u,pu,qu,e⟩)
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all
  intro h
  refine ⟨h.irr,fun _ _ e => h.symm e,?_,?_⟩
  · intro i j k l a b c l₁ l₂
    obtain ⟨t,ht,lt,e⟩ := openSeg.mp l₁
    obtain ⟨u,hu,lu,f⟩ := openSeg.mp l₂
    by_contra z
    apply h.free a b _ _ ⟨t,u,ht,lt,hu,lu,e.symm.trans f⟩ <;> tauto
  intro hs i j e k a b c
  obtain ⟨t,_,_,f⟩ := openSeg.mp c
  apply (ok hs).2 i j k (by rintro rfl; exact h.irr i e) a.symm b.symm
  rw [f]
  simp only [A3.mix,A3.orient]
  ring

theorem tri_iff (ok : s = true → A3.Simple p) :
    triangulation s p E ↔ A3.Tri p E := by
  constructor
  · rintro ⟨a,m⟩
    exact ⟨(admissible_iff ok).mp a,fun F h le => m F ((admissible_iff ok).mpr h) le⟩
  rintro ⟨a,m⟩
  exact ⟨(admissible_iff ok).mpr a,fun F h le => m ((admissible_iff ok).mp h) le⟩

theorem link (a : trip p E i j x) (b : trip p E j k y) : trip p E i k (x+y) := by
  induction a with
  | here => rw [zero_add]; exact b
  | step e _ ih => rw [add_assoc]; exact .step e (ih b)

theorem trips : trip p E i j x ↔ A3.Walk p E i j x := by
  constructor
  · intro h
    induction h with
    | here => exact .stay _
    | step e _ ih => exact .join (.step e) ih
  intro h
  induction h with
  | stay => exact .here _
  | step e => simpa only [add_zero, length, A3.dst] using trip.step (p := p) e (.here _)
  | join _ _ a b => exact link a b

theorem budgets (ok : s = true → A3.Simple p) :
    feasible s p x ↔ A3.Attains p x := by
  constructor
  · rintro ⟨G,g,h⟩
    refine ⟨G,(tri_iff ok).mp g,fun i j => ?_⟩
    by_cases e : i = j
    · subst j; exact ⟨0,.stay _,by simp [A3.dst]⟩
    obtain ⟨w,t,b⟩ := h i j e
    exact ⟨w,trips.mp t,b⟩
  rintro ⟨G,g,h⟩
  refine ⟨G,(tri_iff ok).mpr g,fun i j _ => ?_⟩
  obtain ⟨w,t,b⟩ := h i j
  exact ⟨w,trips.mpr t,b⟩

theorem weaken (h : feasible s p x) (le : x ≤ y) : feasible s p y := by
  obtain ⟨E,g,b⟩ := h
  refine ⟨E,g,fun i j e => ?_⟩
  obtain ⟨w,t,l⟩ := b i j e
  exact ⟨w,t,l.trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))⟩

theorem reject (h : separation s) : ¬ conjecture s ∧ ¬ conjectureSup s := by
  obtain ⟨a,b,gap,upper,m,hm,p,inj,bad⟩ := h
  have rejectSup : ¬ conjectureSup s := by
    rintro ⟨L,⟨W,_⟩,_,freq⟩
    have hL : b ≤ L := le_of_not_gt fun e => bad (W b e m hm p inj)
    obtain ⟨u,gu,hu⟩ := exists_between gap
    obtain ⟨N,_,t⟩ := upper u gu
    obtain ⟨k,hk,contra⟩ := freq u (hu.trans_le hL) N
    exact contra (t k (le_trans (le_max_left _ _) hk))
  refine ⟨?_,rejectSup⟩
  rintro ⟨L,W,u,d⟩
  apply rejectSup
  refine ⟨L,W,u,fun v hv N => ?_⟩
  obtain ⟨k,hk,t⟩ := d v hv
  exact ⟨max N k,max_le_max le_rfl hk,t _ (le_max_right _ _)⟩
end Paper

