import SoundBox
import Cover0
import Cover1
import Cover2
import Cover3
import Cover4
import Cover5
namespace A3.U
set_option maxHeartbeats 50000000

theorem away {x y : ℝ} {a b : ℕ} (h : Far x y) (l : u a ≤ x) (r : b ≤ a + short) : u b ≤ y := by
  have e := u_le.mpr r
  rw [u_add] at e
  linarith only [h.1,l,e]

theorem row0 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 0 ≤ x) (r : x ≤ u 420454978) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c1 : u 420454978 ≤ y := away h l (by decide)
  rcases le_total y (u 763010488) with b|c2
  · exact (rootBox mem0 mem1 fit0 fit1 (by decide) ok0_1) n hn x y h l r c1 b
  rcases le_total y (u 1893057154) with b|c3
  · exact (rootBox mem0 mem2 fit0 fit2 (by decide) ok0_2) n hn x y h l r c2 b
  rcases le_total y (u 1981610877) with b|c4
  · exact (rootBox mem0 mem3 fit0 fit3 (by decide) ok0_3) n hn x y h l r c3 b
  rcases le_total y (u 3240240031) with b|c5
  · exact (rootBox mem0 mem4 fit0 fit4 (by decide) ok0_4) n hn x y h l r c4 b
  rcases le_total y (u 3806110359) with b|c6
  · exact (rootBox mem0 mem5 fit0 fit5 (by decide) ok0_5) n hn x y h l r c5 b
  rcases le_total y (u 4076171284) with b|c7
  · exact (rootBox mem0 mem6 fit0 fit6 (by decide) ok0_6) n hn x y h l r c6 b
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem0 mem7 fit0 fit7 (by decide) ok0_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem0 mem8 fit0 fit8 (by decide) ok0_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem0 mem9 fit0 fit9 (by decide) ok0_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem0 mem10 fit0 fit10 (by decide) ok0_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem0 mem11 fit0 fit11 (by decide) ok0_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem0 mem12 fit0 fit12 (by decide) ok0_12) n hn x y h l r c12 b
  exact (rootBox mem0 mem13 fit0 fit13 (by decide) ok0_13) n hn x y h l r c13 t
theorem row1 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 420454978 ≤ x) (r : x ≤ u 763010488) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c2 : u 763010488 ≤ y := away h l (by decide)
  rcases le_total y (u 1893057154) with b|c3
  · exact (rootBox mem1 mem2 fit1 fit2 (by decide) ok1_2) n hn x y h l r c2 b
  rcases le_total y (u 1981610877) with b|c4
  · exact (rootBox mem1 mem3 fit1 fit3 (by decide) ok1_3) n hn x y h l r c3 b
  rcases le_total y (u 3240240031) with b|c5
  · exact (rootBox mem1 mem4 fit1 fit4 (by decide) ok1_4) n hn x y h l r c4 b
  rcases le_total y (u 3806110359) with b|c6
  · exact (rootBox mem1 mem5 fit1 fit5 (by decide) ok1_5) n hn x y h l r c5 b
  rcases le_total y (u 4076171284) with b|c7
  · exact (rootBox mem1 mem6 fit1 fit6 (by decide) ok1_6) n hn x y h l r c6 b
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem1 mem7 fit1 fit7 (by decide) ok1_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem1 mem8 fit1 fit8 (by decide) ok1_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem1 mem9 fit1 fit9 (by decide) ok1_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem1 mem10 fit1 fit10 (by decide) ok1_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem1 mem11 fit1 fit11 (by decide) ok1_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem1 mem12 fit1 fit12 (by decide) ok1_12) n hn x y h l r c12 b
  exact (rootBox mem1 mem13 fit1 fit13 (by decide) ok1_13) n hn x y h l r c13 t
theorem row2 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 763010488 ≤ x) (r : x ≤ u 1893057154) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c3 : u 1893057154 ≤ y := away h l (by decide)
  rcases le_total y (u 1981610877) with b|c4
  · exact (rootBox mem2 mem3 fit2 fit3 (by decide) ok2_3) n hn x y h l r c3 b
  rcases le_total y (u 3240240031) with b|c5
  · exact (rootBox mem2 mem4 fit2 fit4 (by decide) ok2_4) n hn x y h l r c4 b
  rcases le_total y (u 3806110359) with b|c6
  · exact (rootBox mem2 mem5 fit2 fit5 (by decide) ok2_5) n hn x y h l r c5 b
  rcases le_total y (u 4076171284) with b|c7
  · exact (rootBox mem2 mem6 fit2 fit6 (by decide) ok2_6) n hn x y h l r c6 b
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem2 mem7 fit2 fit7 (by decide) ok2_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem2 mem8 fit2 fit8 (by decide) ok2_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem2 mem9 fit2 fit9 (by decide) ok2_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem2 mem10 fit2 fit10 (by decide) ok2_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem2 mem11 fit2 fit11 (by decide) ok2_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem2 mem12 fit2 fit12 (by decide) ok2_12) n hn x y h l r c12 b
  exact (rootBox mem2 mem13 fit2 fit13 (by decide) ok2_13) n hn x y h l r c13 t
theorem row3 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 1893057154 ≤ x) (r : x ≤ u 1981610877) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c4 : u 1981610877 ≤ y := away h l (by decide)
  rcases le_total y (u 3240240031) with b|c5
  · exact (rootBox mem3 mem4 fit3 fit4 (by decide) ok3_4) n hn x y h l r c4 b
  rcases le_total y (u 3806110359) with b|c6
  · exact (rootBox mem3 mem5 fit3 fit5 (by decide) ok3_5) n hn x y h l r c5 b
  rcases le_total y (u 4076171284) with b|c7
  · exact (rootBox mem3 mem6 fit3 fit6 (by decide) ok3_6) n hn x y h l r c6 b
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem3 mem7 fit3 fit7 (by decide) ok3_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem3 mem8 fit3 fit8 (by decide) ok3_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem3 mem9 fit3 fit9 (by decide) ok3_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem3 mem10 fit3 fit10 (by decide) ok3_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem3 mem11 fit3 fit11 (by decide) ok3_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem3 mem12 fit3 fit12 (by decide) ok3_12) n hn x y h l r c12 b
  exact (rootBox mem3 mem13 fit3 fit13 (by decide) ok3_13) n hn x y h l r c13 t
theorem row4 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 1981610877 ≤ x) (r : x ≤ u 3240240031) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c5 : u 3240240031 ≤ y := away h l (by decide)
  rcases le_total y (u 3806110359) with b|c6
  · exact (rootBox mem4 mem5 fit4 fit5 (by decide) ok4_5) n hn x y h l r c5 b
  rcases le_total y (u 4076171284) with b|c7
  · exact (rootBox mem4 mem6 fit4 fit6 (by decide) ok4_6) n hn x y h l r c6 b
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem4 mem7 fit4 fit7 (by decide) ok4_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem4 mem8 fit4 fit8 (by decide) ok4_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem4 mem9 fit4 fit9 (by decide) ok4_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem4 mem10 fit4 fit10 (by decide) ok4_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem4 mem11 fit4 fit11 (by decide) ok4_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem4 mem12 fit4 fit12 (by decide) ok4_12) n hn x y h l r c12 b
  exact (rootBox mem4 mem13 fit4 fit13 (by decide) ok4_13) n hn x y h l r c13 t
theorem row5 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 3240240031 ≤ x) (r : x ≤ u 3806110359) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c6 : u 3806110359 ≤ y := away h l (by decide)
  rcases le_total y (u 4076171284) with b|c7
  · exact (rootBox mem5 mem6 fit5 fit6 (by decide) ok5_6) n hn x y h l r c6 b
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem5 mem7 fit5 fit7 (by decide) ok5_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem5 mem8 fit5 fit8 (by decide) ok5_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem5 mem9 fit5 fit9 (by decide) ok5_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem5 mem10 fit5 fit10 (by decide) ok5_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem5 mem11 fit5 fit11 (by decide) ok5_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem5 mem12 fit5 fit12 (by decide) ok5_12) n hn x y h l r c12 b
  exact (rootBox mem5 mem13 fit5 fit13 (by decide) ok5_13) n hn x y h l r c13 t
theorem row6 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 3806110359 ≤ x) (r : x ≤ u 4076171284) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c7 : u 4076171284 ≤ y := away h l (by decide)
  rcases le_total y (u 5040532034) with b|c8
  · exact (rootBox mem6 mem7 fit6 fit7 (by decide) ok6_7) n hn x y h l r c7 b
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem6 mem8 fit6 fit8 (by decide) ok6_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem6 mem9 fit6 fit9 (by decide) ok6_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem6 mem10 fit6 fit10 (by decide) ok6_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem6 mem11 fit6 fit11 (by decide) ok6_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem6 mem12 fit6 fit12 (by decide) ok6_12) n hn x y h l r c12 b
  exact (rootBox mem6 mem13 fit6 fit13 (by decide) ok6_13) n hn x y h l r c13 t
theorem row7 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 4076171284 ≤ x) (r : x ≤ u 5040532034) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c8 : u 5040532034 ≤ y := away h l (by decide)
  rcases le_total y (u 5631150593) with b|c9
  · exact (rootBox mem7 mem8 fit7 fit8 (by decide) ok7_8) n hn x y h l r c8 b
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem7 mem9 fit7 fit9 (by decide) ok7_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem7 mem10 fit7 fit10 (by decide) ok7_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem7 mem11 fit7 fit11 (by decide) ok7_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem7 mem12 fit7 fit12 (by decide) ok7_12) n hn x y h l r c12 b
  exact (rootBox mem7 mem13 fit7 fit13 (by decide) ok7_13) n hn x y h l r c13 t
theorem row8 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 5040532034 ≤ x) (r : x ≤ u 5631150593) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c9 : u 5631150593 ≤ y := away h l (by decide)
  rcases le_total y (u 6359119368) with b|c10
  · exact (rootBox mem8 mem9 fit8 fit9 (by decide) ok8_9) n hn x y h l r c9 b
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem8 mem10 fit8 fit10 (by decide) ok8_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem8 mem11 fit8 fit11 (by decide) ok8_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem8 mem12 fit8 fit12 (by decide) ok8_12) n hn x y h l r c12 b
  exact (rootBox mem8 mem13 fit8 fit13 (by decide) ok8_13) n hn x y h l r c13 t
theorem row9 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 5631150593 ≤ x) (r : x ≤ u 6359119368) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c10 : u 6359119368 ≤ y := away h l (by decide)
  rcases le_total y (u 6744656367) with b|c11
  · exact (rootBox mem9 mem10 fit9 fit10 (by decide) ok9_10) n hn x y h l r c10 b
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem9 mem11 fit9 fit11 (by decide) ok9_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem9 mem12 fit9 fit12 (by decide) ok9_12) n hn x y h l r c12 b
  exact (rootBox mem9 mem13 fit9 fit13 (by decide) ok9_13) n hn x y h l r c13 t
theorem row10 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 6359119368 ≤ x) (r : x ≤ u 6744656367) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c11 : u 6744656367 ≤ y := away h l (by decide)
  rcases le_total y (u 8045169623) with b|c12
  · exact (rootBox mem10 mem11 fit10 fit11 (by decide) ok10_11) n hn x y h l r c11 b
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem10 mem12 fit10 fit12 (by decide) ok10_12) n hn x y h l r c12 b
  exact (rootBox mem10 mem13 fit10 fit13 (by decide) ok10_13) n hn x y h l r c13 t
theorem row11 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 6744656367 ≤ x) (r : x ≤ u 8045169623) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c12 : u 8045169623 ≤ y := away h l (by decide)
  rcases le_total y (u 9154586119) with b|c13
  · exact (rootBox mem11 mem12 fit11 fit12 (by decide) ok11_12) n hn x y h l r c12 b
  exact (rootBox mem11 mem13 fit11 fit13 (by decide) ok11_13) n hn x y h l r c13 t
theorem row12 (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 8045169623 ≤ x) (r : x ≤ u 9154586119) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c13 : u 9154586119 ≤ y := away h l (by decide)
  exact (rootBox mem12 mem13 fit12 fit13 (by decide) ok12_13) n hn x y h l r c13 t
theorem row13 (n : ℕ) [NeZero n] (_hn : Large n) (x y : ℝ) (h : Far x y)
    (l : u 9154586119 ≤ x) (_r : x ≤ u 10000000000) (t : y ≤ u 10000000000) :
    R n layout x y (upper*ch (y-x)) := by
  have c14 : u 10000000000 ≤ y := away h l (by decide)
  have p := h.1
  norm_num [u,short] at l t p
  linarith
theorem farOK (n : ℕ) [NeZero n] (hn : Large n) (x y : ℝ) (h : Far x y)
    (l : 0 ≤ x) (r : x ≤ 1) (t : y ≤ 1) : R n layout x y (upper*ch (y-x)) := by
  have c0 : u 0 ≤ x := by simpa
  rw [← um] at t r
  rcases le_total x (u 420454978) with b|c1
  · exact row0 n hn x y h c0 b t
  rcases le_total x (u 763010488) with b|c2
  · exact row1 n hn x y h c1 b t
  rcases le_total x (u 1893057154) with b|c3
  · exact row2 n hn x y h c2 b t
  rcases le_total x (u 1981610877) with b|c4
  · exact row3 n hn x y h c3 b t
  rcases le_total x (u 3240240031) with b|c5
  · exact row4 n hn x y h c4 b t
  rcases le_total x (u 3806110359) with b|c6
  · exact row5 n hn x y h c5 b t
  rcases le_total x (u 4076171284) with b|c7
  · exact row6 n hn x y h c6 b t
  rcases le_total x (u 5040532034) with b|c8
  · exact row7 n hn x y h c7 b t
  rcases le_total x (u 5631150593) with b|c9
  · exact row8 n hn x y h c8 b t
  rcases le_total x (u 6359119368) with b|c10
  · exact row9 n hn x y h c9 b t
  rcases le_total x (u 6744656367) with b|c11
  · exact row10 n hn x y h c10 b t
  rcases le_total x (u 8045169623) with b|c12
  · exact row11 n hn x y h c11 b t
  rcases le_total x (u 9154586119) with b|c13
  · exact row12 n hn x y h c12 b t
  exact row13 n hn x y h c13 r t
#print axioms farOK
end A3.U
