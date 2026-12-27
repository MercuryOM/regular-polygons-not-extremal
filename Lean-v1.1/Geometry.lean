import Base
namespace A3
set_option maxHeartbeats 1500000
private theorem ratio {u v : ℝ} (h : u*v < 0) : 0 < u/(u-v) ∧ u/(u-v) < 1 := by
  rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨div_pos a (by linarith), (div_lt_one (by linarith : 0 < u-v)).2 (by linarith)⟩
  · exact ⟨div_pos_of_neg_of_neg a (by linarith),
      (div_lt_iff_of_neg (by linarith : u-v < 0)).2 (by linarith)⟩
theorem Strict.meet {a b c d : Pt} (h : Strict a b c d) : Meet a b c d := by
  obtain ⟨u,v⟩ := ratio h.1
  obtain ⟨w,z⟩ := ratio h.2
  refine ⟨_,_,w,z,u,v,?_⟩
  have e : orient c d a - orient c d b = -(orient a b c - orient a b d) := by
    unfold orient; ring
  have hn : orient a b c - orient a b d ≠ 0 := by
    intro he
    rw [he,div_zero] at u
    exact lt_irrefl _ u
  rw [e,div_neg_eq_neg_div]
  apply Prod.ext <;> simp only [mix] <;> field_simp <;> unfold orient <;> ring

theorem freeStrict {n} {P : Fin n → Pt} {G : Graph n} (h : Plane P G)
    {i j k l} (a : G i j) (b : G k l) : ¬ Strict (P i) (P j) (P k) (P l) := by
  intro t
  have f : i ≠ k ∧ i ≠ l := by
    constructor <;> intro he <;> have m := t.1 <;> simp [← he,orient] at m
  exact h.free a b (.inl f.1) (.inl f.2) t.meet

private theorem oneSide {n} {P : Fin n → Pt} (h : Simple P)
    {i j k l} (a : i ≠ j) (b : k ≠ l) (u : i ≠ k ∨ j ≠ l) (v : i ≠ l ∨ j ≠ k)
    (m : Meet (P i) (P j) (P k) (P l)) :
    orient (P i) (P j) (P k) * orient (P i) (P j) (P l) < 0 := by
  obtain ⟨s,t,_,_,ht,lt,e⟩ := m
  have eq : (1-t)*orient (P i) (P j) (P k) + t*orient (P i) (P j) (P l) = 0 := by
    calc
      _ = orient (P i) (P j) (mix (P k) (P l) t) := by unfold mix orient; dsimp; ring
      _ = 0 := by rw [← e]; unfold mix orient; dsimp; ring
  have nz : orient (P i) (P j) (P k) ≠ 0 := by
    intro z
    rw [z,mul_zero,zero_add] at eq
    have q := (mul_eq_zero.mp eq).resolve_left ht.ne'
    have r := h.2 i j k a
    have w := h.2 i j l a
    grind
  apply neg_of_mul_neg_left _ ht.le
  nlinarith only [congrArg (fun x => x * orient (P i) (P j) (P k)) eq,
    mul_pos (sub_pos.mpr lt) (sq_pos_of_ne_zero nz)]

theorem planeOf {n} {P : Fin n → Pt} {G : Graph n} (h : Simple P)
    (s : ∀ {i j}, G i j → G j i) (r : ∀ i, ¬G i i)
    (f : ∀ {i j k l}, G i j → G k l → ¬ Strict (P i) (P j) (P k) (P l)) :
    Plane P G := by
  refine ⟨s,r,?_⟩
  intro i j k l a b u v m
  have x : i ≠ j := by rintro rfl; exact r _ a
  have y : k ≠ l := by rintro rfl; exact r _ b
  apply f a b
  refine ⟨oneSide h x y u v m,oneSide h y x ?_ ?_ ?_⟩
  · grind
  · grind
  obtain ⟨p,q,g,o,t,w,e⟩ := m
  exact ⟨q,p,t,w,g,o,e.symm⟩
end A3
