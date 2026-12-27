import Padding
namespace A3
noncomputable section
open scoped ENNReal
set_option maxHeartbeats 2000000
variable {n : ℕ} {P : Fin n → Pt}
def Clear (P : Fin n → Pt) (G : Graph n) : Prop :=
  ∀ i j k, G i j → i ≠ k → j ≠ k → ∀ t : ℝ, 0 < t → t < 1 → mix (P i) (P j) t ≠ P k
def feasible (strict : Bool) (P : Fin n → Pt) (G : Graph n) :=
  Plane P G ∧ (strict = true → Clear P G)
def value (strict : Bool) (P : Fin n → Pt) : ℝ≥0∞ :=
  ⨅ G, ⨅ _ : Maximal (feasible strict P) G, dilation P G
def worstN (strict : Bool) (n : ℕ) : ℝ≥0∞ :=
  ⨆ P : Fin n → Pt, ⨆ _ : Function.Injective P, value strict P
def global (strict : Bool) : ℝ≥0∞ := ⨆ n : ℕ, ⨆ _ : 3 ≤ n, worstN strict n
theorem plain (P : Fin n → Pt) : value false P = mdt P := by
  have h : feasible false P = Plane P := by funext G; simp [feasible]
  unfold value mdt Tri; rw [h]
theorem simpleValue (s : Simple P) (strict : Bool) : value strict P = mdt P := by
  have h : feasible strict P = Plane P := by
    funext G
    apply propext
    refine ⟨And.left, fun w => ⟨w,?_⟩⟩
    intro _ i j k e ik jk t _ _ eq
    have ij : i ≠ j := by rintro rfl;exact w.irr _ e
    apply s.2 _ _ _ ij ik jk
    rw [← eq]; unfold orient mix;dsimp;ring
  unfold value mdt Tri;rw [h]

theorem finiteSimple (s : Simple P) (o : Fin n) : mdt P ≠ ⊤ := by
  let G : Graph n := fun i j => i ≠ j ∧ (i = o ∨ j = o)
  have pg : Plane P G := by
    refine planeOf s (fun {_ _} h => ⟨h.1.symm,h.2.symm⟩) (fun _ h => h.1 rfl) ?_
    intro i j k l e f c
    have z := c.1
    rcases e.2 with rfl|rfl <;> rcases f.2 with rfl|rfl <;> simp [orient,mul_comm] at z
  let w := fun i j => dst (P i) (P o) + dst (P o) (P j)
  obtain ⟨b,hb⟩ := beyond (fun t : Fin n × Fin n => w t.1 t.2 / dst (P t.1) (P t.2))
  have step (i : Fin n) : Route P G i o (dst (P i) (P o)) := by
    by_cases e : i = o
    · subst i;exact ⟨_,.stay _,dst_nn _ _⟩
    exact ⟨_,.step ⟨e,Or.inr rfl⟩,le_rfl⟩
  have g : Bound P G |b| := by
    intro i j
    by_cases e : i = j
    · subst j; exact ⟨_,.stay _,mul_nonneg (abs_nonneg _) (dst_nn _ _)⟩
    apply ((step i).add ((step j).rev pg.symm)).weaken
    rw [dst_comm (P j)]
    exact (div_le_iff₀ (distPos (s.1.ne e))).mp ((hb (i,j)).le.trans (le_abs_self _))
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mdt_le s.1 (abs_nonneg _) (complete pg g))

theorem appendValue (s : Simple P) (fin : mdt P ≠ ⊤) :
    ∃ Q : Fin (n+1) → Pt, Simple Q ∧ mdt P ≤ mdt Q := by
  obtain ⟨B,b⟩ := beyond (fun v : Fin n × Fin n => (mdt P).toReal * dst (P v.1) (P v.2))
  obtain ⟨p,f,t⟩ := remote s B
  refine ⟨_,t,?_⟩
  by_contra! bad
  obtain ⟨r,hr,a,c⟩ := ENNReal.lt_iff_exists_real_btwn.mp bad
  have small : r ≤ (mdt P).toReal := by
    simpa only [ENNReal.toReal_ofReal hr] using ENNReal.toReal_mono fin c.le
  have ok : Attains (Fin.snoc P p : Fin (n+1) → Pt) r :=
    Classical.byContradiction fun no => a.not_ge (le_mdt t.1 no)
  obtain ⟨G,pl,g⟩ := ok
  apply c.not_ge
  apply mdt_le s.1 hr
  apply complete (oldPlane pl.1)
  intro i j
  obtain ⟨d,w,l⟩ := g i.castSucc j.castSucc
  simp only [Fin.snoc_castSucc] at l
  have k := mul_le_mul_of_nonneg_right small (dst_nn (P i) (P j))
  obtain ⟨v,e,u⟩ := oldWalk f w (l.trans (k.trans (b (i,j)).le)) rfl
  obtain rfl := Fin.castSucc_injective _ e
  exact ⟨d,u,l⟩
end
end A3

