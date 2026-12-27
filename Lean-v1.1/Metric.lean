import Geometry
namespace A3
open scoped ENNReal
noncomputable section
variable {n : ℕ} {P : Fin n → Pt} {r : ℝ}
/-- Only walks with graph edges, on exactly the input indices.
The empty infimum is infinity. The diagonal has a zero walk. -/
def dilation (P : Fin n → Pt) (G : Graph n) : ℝ≥0∞ :=
  ⨆ i, ⨆ j, ⨅ d : ℝ, ⨅ _ : Walk P G i j d, ENNReal.ofReal (d / dst (P i) (P j))
def mdt (P : Fin n → Pt) : ℝ≥0∞ :=
  ⨅ G, ⨅ _ : Tri P G, dilation P G
def worstAt (n : ℕ) : ℝ≥0∞ :=
  ⨆ P : Fin n → Pt, ⨆ _ : Function.Injective P, mdt P
def worst : ℝ≥0∞ := ⨆ n : ℕ, ⨆ _ : 3 ≤ n, worstAt n
def simpleWorst : ℝ≥0∞ := ⨆ n : ℕ, ⨆ _ : 3 ≤ n, ⨆ P : Fin n → Pt, ⨆ _ : Simple P, mdt P
theorem distPos {a b : Pt} (h : a ≠ b) : 0 < dst a b := by
  apply Real.sqrt_pos.mpr
  by_contra! q
  exact h (Prod.ext (by nlinarith [sq_nonneg (a.2-b.2)]) (by nlinarith [sq_nonneg (a.1-b.1)]))
theorem mdt_le (p : Function.Injective P) (hr : 0 ≤ r) (h : Attains P r) :
    mdt P ≤ ENNReal.ofReal r := by
  obtain ⟨G,a,b⟩ := h
  apply iInf_le_of_le G
  apply iInf_le_of_le a
  apply iSup_le;intro i;apply iSup_le;intro j
  obtain ⟨d,t,e⟩ := b i j
  apply iInf_le_of_le d
  apply iInf_le_of_le t
  apply ENNReal.ofReal_le_ofReal
  by_cases v : i = j
  · subst j;simpa [dst] using hr
  exact (div_le_iff₀ (distPos (p.ne v))).2 e
theorem le_mdt (p : Function.Injective P) (h : ¬ Attains P r) :
    ENNReal.ofReal r ≤ mdt P := by
  apply le_iInf; intro G
  apply le_iInf; intro a
  have e : ¬ Bound P G r := fun t => h ⟨G,a,t⟩
  unfold Bound at e
  obtain ⟨i,q⟩ := not_forall.mp e
  obtain ⟨j,s⟩ := not_forall.mp q
  have ij : i ≠ j := by
    rintro rfl; exact s ⟨_,.stay _,by simp [dst]⟩
  apply le_iSup_of_le i;apply le_iSup_of_le j
  apply le_iInf;intro d
  apply le_iInf;intro w
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ (distPos (p.ne ij))).2 (le_of_not_ge (fun l => s ⟨d,w,l⟩))
end
end A3
