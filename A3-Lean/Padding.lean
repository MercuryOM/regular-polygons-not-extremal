import Metric
namespace A3
noncomputable section
variable {n : ℕ} {P : Fin n → Pt}
set_option maxHeartbeats 1600000
theorem beyond {ι : Type} [Finite ι] (f : ι → ℝ) : ∃ b, ∀ i, f i < b := by
  obtain ⟨x,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨x+1,fun i => lt_of_le_of_lt (h (Set.mem_range_self i)) (by linarith)⟩
theorem remote (s : Simple P) (B : ℝ) : ∃ p : Pt, (∀ i, B < dst (P i) p) ∧
    Simple (Fin.snoc P p : Fin (n+1) → Pt) := by
  obtain ⟨x,hx⟩ := beyond (fun i => (P i).1 + |B|)
  obtain ⟨y,hy⟩ := beyond (fun t : Fin n × Fin n => (P t.1).2 +
      ((P t.2).2-(P t.1).2)*(x-(P t.1).1)/((P t.2).1-(P t.1).1))
  let p : Pt := (x,y)
  have e (i) : (P i).1 < x := by linarith [hx i,abs_nonneg B]
  have no : p ∉ Set.range P := by
    rintro ⟨i,r⟩
    exact (e i).ne (congrArg Prod.fst r)
  have nz (i j) (h : i ≠ j) : orient (P i) (P j) p ≠ 0 := by
    unfold orient p;dsimp
    by_cases l : (P j).1 = (P i).1
    · rw [l,sub_self,zero_mul,zero_sub]
      have q : (P j).2 ≠ (P i).2 := fun z => h (s.1 (Prod.ext l z)).symm
      exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr q) (sub_pos.mpr (e i)).ne')
    intro h'
    have k := hy (i,j)
    dsimp at k
    have r : ((P j).2-(P i).2)*(x-(P i).1)/((P j).1-(P i).1) = y-(P i).2 := by
      apply (div_eq_iff (sub_ne_zero.mpr l)).mpr
      linarith
    linarith
  refine ⟨p,fun i => ?_,Fin.snoc_injective_of_injective s.1 no,?_⟩
  · have h := hx i
    have a : x-(P i).1 ≤ dst (P i) p := by
      have t := dst_sq (P i) p
      simp only [p] at t ⊢
      nlinarith [dst_nn (P i) (x,y),sq_nonneg ((P i).2-y)]
    linarith [le_abs_self B]
  intro i j k
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    induction k using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc] <;>
    intro a b c
  all_goals try exact (a rfl).elim
  all_goals try exact (b rfl).elim
  all_goals try exact (c rfl).elim
  · rename_i j k
    rw [show orient p (P j) (P k) = orient (P j) (P k) p by unfold orient;ring]
    exact nz _ _ (mt (congrArg Fin.castSucc) c)
  · rename_i i k
    rw [show orient (P i) p (P k) = -orient (P i) (P k) p by unfold orient;ring]
    exact neg_ne_zero.mpr (nz _ _ (mt (congrArg Fin.castSucc) b))
  · exact nz _ _ (mt (congrArg Fin.castSucc) a)
  exact s.2 _ _ _ (mt (congrArg Fin.castSucc) a) (mt (congrArg Fin.castSucc) b)
    (mt (congrArg Fin.castSucc) c)

def old (G : Graph (n+1)) : Graph n := fun i j => G i.castSucc j.castSucc
variable {G : Graph (n+1)} {p : Pt}
theorem oldPlane (s : Plane (Fin.snoc P p : Fin (n+1) → Pt) G) : Plane P (old G) := by
  refine ⟨fun h => s.symm h, fun _ => s.irr _,?_⟩
  intro i j k l a b h t
  have q := s.free (i:=i.castSucc) (j:=j.castSucc) (k:=k.castSucc) (l:=l.castSucc) a b
  simpa using q (by simpa using h) (by simpa using t)
theorem Walk.nn {H : Graph n} {i j d} (h : Walk P H i j d) : 0 ≤ d := by
  induction h with
  | stay => exact le_rfl
  | step => exact dst_nn _ _
  | join _ _ a b => exact add_nonneg a b
theorem oldWalk {B d : ℝ} (far : ∀ i, B < dst (P i) p) {a b : Fin (n+1)}
    (w : Walk (Fin.snoc P p : Fin (n+1) → Pt) G a b d) (h : d ≤ B)
    {i : Fin n} (hi : a = i.castSucc) :
    ∃ j : Fin n, b = j.castSucc ∧ Walk P (old G) i j d := by
  induction w generalizing i with
  | stay => exact ⟨i,hi,.stay _⟩
  | @step a b e =>
    subst a
    induction b using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc,Fin.snoc_last] at h
      exact ((far i).not_ge h).elim
    | cast j =>
      refine ⟨j,rfl,?_⟩
      simp only [Fin.snoc_castSucc]
      exact .step e
  | join l r u v =>
    obtain ⟨k,hk,wl⟩ := u (by linarith [r.nn]) hi
    obtain ⟨j,hj,wr⟩ := v (by linarith [l.nn]) hk
    exact ⟨j,hj,.join wl wr⟩

theorem appendPoint {r : ℝ} (s : Simple P) (h : ¬ Attains P r) :
    ∃ Q : Fin (n+1) → Pt, Simple Q ∧ ¬ Attains Q r := by
  obtain ⟨B,b⟩ := beyond (fun v : Fin n × Fin n => r * dst (P v.1) (P v.2))
  obtain ⟨p,f,t⟩ := remote s B
  refine ⟨_,t,?_⟩
  rintro ⟨G,pl,g⟩
  apply h
  apply complete (oldPlane pl.1)
  intro i j
  obtain ⟨d,w,l⟩ := g i.castSucc j.castSucc
  simp only [Fin.snoc_castSucc] at l
  obtain ⟨k,e,v⟩ := oldWalk f w (l.trans (b (i,j)).le) rfl
  obtain rfl := Fin.castSucc_injective _ e
  exact ⟨d,v,l⟩
end
end A3
