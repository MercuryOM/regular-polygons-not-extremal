import Compare
import Result

namespace Paper
theorem sameRegular (n : ℕ) [NeZero n] : regular n = A3.U.regular n := by
  funext i
  have angle : 2 * Real.pi * (i.val : ℝ) / (n : ℝ) =
      2 * (Real.pi * ((i.val : ℝ) / (n : ℝ))) := by ring
  simp only [regular,A3.U.regular,A3.U.circ,A3.U.frac,angle]

theorem upper (s : Bool) (n : ℕ) (h : 10000000000 ≤ n) :
    Function.Injective (regular n) ∧ feasible s (regular n) (14452 / 10000) := by
  let : NeZero n := ⟨by omega⟩
  rw [sameRegular n]
  have simple := A3.U.regularSimple n
  refine ⟨simple.1,(budgets (fun _ => simple)).mpr ?_⟩
  rw [show (14452 / 10000 : ℝ) = A3.U.upper by norm_num [A3.U.upper,A3.U.rate]]
  exact A3.U.regularUpper h

theorem lower (s : Bool) (n : ℕ) (h : 36 ≤ n) :
    ∃ p : Sites n, Function.Injective p ∧ ¬ feasible s p (144532592241 / 100000000000) := by
  obtain ⟨p,g,b⟩ := A3.lower_tail h
  exact ⟨p,g.1,fun f => b ((budgets (fun _ => g)).mp f)⟩

theorem gap (s : Bool) : separation s := by
  refine ⟨14452 / 10000,144532592241 / 100000000000,by norm_num,?_,
    36,by decide,lower s 36 le_rfl⟩
  intro u gu
  exact ⟨10000000000,by decide,fun n h => weaken (upper s n h).2 gu.le⟩

theorem answer : ∀ s : Bool, separation s ∧ ¬ conjecture s ∧ ¬ conjectureSup s ∧
    (∀ n : ℕ, 10000000000 ≤ n → Function.Injective (regular n) ∧
       feasible s (regular n) (14452 / 10000)) ∧
    (∀ n : ℕ, 36 ≤ n → ∃ p : Sites n, Function.Injective p ∧
       ¬ feasible s p (144532592241 / 100000000000)) :=
  fun s => ⟨gap s,(reject (gap s)).1,(reject (gap s)).2,upper s,lower s⟩

#print axioms answer
#print axioms budgets
#print axioms sameRegular
end Paper

