import Upper
import Exclusion
import Semantics
namespace A3
open Filter Topology
open scoped ENNReal
noncomputable section
def regularMDT (strict : Bool) (n : ℕ) : ℝ≥0∞ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    value strict (U.regular n)
theorem upper_each (strict : Bool) {n : ℕ} (h : 3 ≤ n) :
    regularMDT strict n ≤ ENNReal.ofReal (144529 / 100000 + 20/n) := by
  have hn : n ≠ 0 := by omega
  let : NeZero n := ⟨hn⟩
  simp only [regularMDT,hn,↓reduceDIte,simpleValue (U.regularSimple n)]
  rw [show (144529/100000:ℝ) = U.upper by norm_num [U.upper,U.rate]]
  exact mdt_le (U.regularSimple n).1 (add_nonneg U.upperpos.le (by positivity)) (U.regularUpper n)
theorem lower35 (strict : Bool) :
    ENNReal.ofReal (14453 / 10000) < value strict L.Z := by
  rw [simpleValue L.simpleZ]
  apply lt_of_lt_of_le _ (le_mdt L.simpleZ.1 L.impossible)
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num [L.lo])]
  norm_num [L.lo]
theorem pad35 {n : ℕ} (h : 35 ≤ n) :
    ∃ P : Fin n → Pt, Simple P ∧ mdt L.Z ≤ mdt P := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨L.Z,L.simpleZ,le_rfl⟩
  | succ n hn ih =>
    obtain ⟨P,s,e⟩ := ih
    obtain ⟨Q,t,f⟩ := appendValue s (finiteSimple s ⟨0,by omega⟩)
    exact ⟨Q,t,e.trans f⟩
theorem lower_tail (strict : Bool) {n : ℕ} (h : 35 ≤ n) :
    value strict L.Z ≤ worstN strict n := by
  obtain ⟨P,s,v⟩ := pad35 h
  apply le_iSup_of_le P; apply le_iSup_of_le s.1
  rwa [simpleValue L.simpleZ,simpleValue s]
theorem same_size (strict : Bool) {n : ℕ} (h : 2000000 ≤ n) :
    regularMDT strict n < worstN strict n := by
  refine lt_of_le_of_lt (upper_each strict (by omega : 3 ≤ n)) ?_
  refine lt_of_le_of_lt ?_ ((lower35 strict).trans_le (lower_tail strict (by omega : 35 ≤ n)))
  apply ENNReal.ofReal_le_ofReal
  have hn : (2000000:ℝ) ≤ n := by exact_mod_cast h
  have t := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 20 by norm_num) (by norm_num) hn
  linarith
theorem regular_limsup (strict : Bool) :
    limsup (regularMDT strict) atTop ≤ ENNReal.ofReal (144529 / 100000) := by
  have h : Tendsto (fun n : ℕ => (144529/100000:ℝ) + 20/n) atTop (𝓝 (144529/100000)) := by
    simpa using (tendsto_const_nhds (x:=(144529/100000:ℝ))).add
      ((tendsto_const_nhds (x:=(20:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  exact (limsup_le_limsup ((eventually_ge_atTop 3).mono fun _ hn =>
    upper_each strict hn)).trans_eq (ENNReal.tendsto_ofReal h).limsup_eq
theorem separation (strict : Bool) :
    limsup (regularMDT strict) atTop ≤ ENNReal.ofReal (144529 / 100000) ∧
    ENNReal.ofReal (144529 / 100000) < ENNReal.ofReal (14453 / 10000) ∧
    ENNReal.ofReal (14453 / 10000) < value strict L.Z ∧
    value strict L.Z ≤ liminf (worstN strict) atTop := by
  refine ⟨regular_limsup strict,?_,lower35 strict,?_⟩
  · rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  exact le_liminf_of_le (h := (eventually_ge_atTop 35).mono fun _ hn => lower_tail strict hn)
theorem asymptotic_separation (strict : Bool) :
    limsup (regularMDT strict) atTop < liminf (worstN strict) atTop := by
  obtain ⟨a,b,c,d⟩ := separation strict
  exact (a.trans_lt (b.trans c)).trans_le d
theorem refutation (strict : Bool) : limsup (regularMDT strict) atTop < global strict := by
  obtain ⟨a,b,c,_⟩ := separation strict
  exact (a.trans_lt (b.trans c)).trans_le
    (le_iSup_of_le 35 (le_iSup_of_le (by decide : 3 ≤ 35) (lower_tail strict le_rfl)))
theorem no_subsequence (strict : Bool) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    ¬ Tendsto (regularMDT strict ∘ k) atTop (𝓝 (global strict)) := by
  intro h
  exact (refutation strict).not_ge (h.limsup_eq ▸ (hk.limsup_comp_le_limsup (u := regularMDT strict)))
theorem conjecture73_false (strict : Bool) :
    ¬ Tendsto (regularMDT strict) atTop (𝓝 (global strict)) :=
  fun h => (refutation strict).ne h.limsup_eq
#print axioms upper_each
#print axioms lower35
#print axioms pad35
#print axioms lower_tail
#print axioms same_size
#print axioms regular_limsup
#print axioms separation
#print axioms asymptotic_separation
#print axioms refutation
#print axioms no_subsequence
#print axioms conjecture73_false
end
end A3
