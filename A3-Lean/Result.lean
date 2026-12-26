import Upper
import Exclusion
import Padding

namespace A3
open Filter Topology
open scoped ENNReal
noncomputable section

def regularMDT (n : ℕ) : ℝ≥0∞ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    mdt (U.regular n)

theorem upper_tail {n : ℕ} (h : 10000000000 ≤ n) :
    regularMDT n ≤ ENNReal.ofReal (14452 / 10000) := by
  have hn : n ≠ 0 := by omega
  let : NeZero n := ⟨hn⟩
  simp only [regularMDT,hn,↓reduceDIte]
  have e : (14452/10000:ℝ) = U.upper := by norm_num [U.upper,U.rate]
  rw [e]
  exact mdt_le (U.regularSimple n).1 U.upperpos.le (U.regularUpper h)

theorem lower36 :
    ENNReal.ofReal (14453259224 / 10000000000) < mdt L.Z := by
  apply lt_of_lt_of_le _ (le_mdt L.simpleZ.1 L.impossible)
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num [L.lo])]
  norm_num [L.lo]

theorem lower_tail {n : ℕ} (h : 36 ≤ n) :
    ∃ P : Fin n → Pt, Simple P ∧ ¬ Attains P L.lo := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨L.Z,L.simpleZ,L.impossible⟩
  | succ n _ ih =>
    obtain ⟨P,s,e⟩ := ih
    exact appendPoint s e

theorem regular_limsup :
    limsup regularMDT atTop ≤ ENNReal.ofReal (14452 / 10000) :=
  limsup_le_of_le (h := (eventually_ge_atTop 10000000000).mono fun _ h => upper_tail h)

theorem separation :
    limsup regularMDT atTop < mdt L.Z ∧ mdt L.Z ≤ simpleWorst ∧ simpleWorst ≤ worst := by
  constructor
  · apply lt_of_le_of_lt regular_limsup
    apply lt_trans _ lower36
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  constructor
  · exact le_iSup_of_le 36 (le_iSup_of_le (by decide : 3 ≤ 36)
      (le_iSup_of_le L.Z (le_iSup_of_le L.simpleZ le_rfl)))
  apply iSup_le;intro n;apply iSup_le;intro h
  apply le_iSup_of_le n; apply le_iSup_of_le h
  apply iSup_le;intro P;apply iSup_le;intro s
  exact le_iSup_of_le P (le_iSup_of_le s.1 le_rfl)

theorem asymptotic_separation : limsup regularMDT atTop < liminf worstAt atTop := by
  apply lt_of_le_of_lt regular_limsup
  apply lt_of_lt_of_le (b := ENNReal.ofReal L.lo)
  · rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num [L.lo])]
    norm_num [L.lo]
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop 36] with n hn
  obtain ⟨P,s,t⟩ := lower_tail hn
  exact le_iSup_of_le P (le_iSup_of_le s.1 (le_mdt s.1 t))

theorem refutation : limsup regularMDT atTop < worst :=
  separation.1.trans_le (separation.2.1.trans separation.2.2)

theorem no_subsequence (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    ¬ Tendsto (regularMDT ∘ k) atTop (𝓝 worst) := by
  intro h
  exact refutation.not_ge (h.limsup_eq ▸ (hk.limsup_comp_le_limsup (u := regularMDT)))

theorem conjecture73_false : ¬ Tendsto regularMDT atTop (𝓝 worst) :=
  fun h => refutation.ne h.limsup_eq

#print axioms upper_tail
#print axioms lower36
#print axioms lower_tail
#print axioms regular_limsup
#print axioms separation
#print axioms asymptotic_separation
#print axioms refutation
#print axioms no_subsequence
#print axioms conjecture73_false
end
end A3
