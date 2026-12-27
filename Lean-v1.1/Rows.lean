import Network
namespace A3.U
noncomputable section
set_option maxHeartbeats 12000000
variable {n : ℕ} [NeZero n] {x y : ℝ}
theorem row0_6 (z : Query n layout fan0 fan6 x y) : GoalR n layout x y := by
  have fa : Fits fan0 391800000 := by decide +kernel
  have gb : Fits fan6 5065500000 := by decide +kernel
  have ab : 391800000 ≤ 5065500000 := by decide
  rcases le_total 0 ((x-u 391800000)-(y-u 5065500000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,2,[1981500000, 3205500000]⟩ ⟨2,2,[]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false false ⟨2,1,[6360600000]⟩ ⟨2,2,[]⟩ (by decide +kernel) h
theorem row0_7 (z : Query n layout fan0 fan7 x y) : GoalR n layout x y := by
  have fa : Fits fan0 422400000 := by decide +kernel
  have gb : Fits fan7 5633600000 := by decide +kernel
  have ab : 422400000 ≤ 5633600000 := by decide
  have h : (x-u 422400000)-(y-u 5633600000) ≤ 0 := by
    have p := z.zx.2
    have q := z.zy.1
    norm_num [fan0,fan7,u] at p q ⊢
    linarith
  exact half_ok z fa gb ab false true ⟨0,1,[]⟩ ⟨0,1,[]⟩ (by decide +kernel) h
theorem row1_6 (z : Query n layout fan1 fan6 x y) : GoalR n layout x y := by
  have fa : Fits fan1 559900000 := by decide +kernel
  have gb : Fits fan6 5233400000 := by decide +kernel
  have ab : 559900000 ≤ 5233400000 := by decide
  rcases le_total 0 ((x-u 559900000)-(y-u 5233400000)) with h|h
  · exact half_ok z fa gb ab true true ⟨2,2,[3205500000]⟩ ⟨2,2,[3205500000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨0,1,[0, 6360600000]⟩ ⟨0,1,[0, 6360600000]⟩ (by decide +kernel) h
theorem row1_7 (z : Query n layout fan1 fan7 x y) : GoalR n layout x y := by
  have fa : Fits fan1 765200000 := by decide +kernel
  have gb : Fits fan7 5633600000 := by decide +kernel
  have ab : 765200000 ≤ 5633600000 := by decide
  have h : (x-u 765200000)-(y-u 5633600000) ≤ 0 := by
    have p := z.zx.2
    have q := z.zy.1
    norm_num [fan1,fan7,u] at p q ⊢
    linarith
  exact half_ok z fa gb ab false true ⟨0,1,[0]⟩ ⟨0,1,[0]⟩ (by decide +kernel) h
theorem row2_6 (z : Query n layout fan2 fan6 x y) : GoalR n layout x y := by
  have fa : Fits fan2 768100000 := by decide +kernel
  have gb : Fits fan6 5441600000 := by decide +kernel
  have ab : 768100000 ≤ 5441600000 := by decide
  rcases le_total 0 ((x-u 768100000)-(y-u 5441600000)) with h|h
  · exact half_ok z fa gb ab true true ⟨2,2,[1981500000, 3205500000]⟩ ⟨0,2,[1981500000, 3205500000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨0,1,[422400000, 0, 6360600000]⟩ ⟨0,1,[422400000, 0, 6360600000]⟩ (by decide +kernel) h
theorem row2_7 (z : Query n layout fan2 fan7 x y) : GoalR n layout x y := by
  have fa : Fits fan2 1598700000 := by decide +kernel
  have gb : Fits fan7 6277700000 := by decide +kernel
  have ab : 1598700000 ≤ 6277700000 := by decide
  rcases le_total 0 ((x-u 1598700000)-(y-u 6277700000)) with h|h
  · exact half_ok z fa gb ab true false ⟨2,2,[1981500000, 3205500000, 3811800000]⟩ ⟨2,0,[1981500000, 3205500000, 3811800000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨2,2,[1981500000, 3205500000, 3811800000]⟩ ⟨0,2,[422400000, 0]⟩ (by decide +kernel) h
theorem row2_8 (z : Query n layout fan2 fan8 x y) : GoalR n layout x y := by
  have fa : Fits fan2 1694950000 := by decide +kernel
  have gb : Fits fan8 6558850000 := by decide +kernel
  have ab : 1694950000 ≤ 6558850000 := by decide
  rcases le_total 0 ((x-u 1694950000)-(y-u 6558850000)) with h|h
  · exact half_ok z fa gb ab true true ⟨2,2,[1981500000, 3205500000, 3811800000]⟩ ⟨2,2,[1981500000, 3205500000, 3811800000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨0,1,[422400000, 0, 10000000000]⟩ ⟨0,1,[422400000, 0, 10000000000]⟩ (by decide +kernel) h
theorem row2_9 (z : Query n layout fan2 fan9 x y) : GoalR n layout x y := by
  have fa : Fits fan2 1881500000 := by decide +kernel
  have gb : Fits fan9 6746100000 := by decide +kernel
  have ab : 1881500000 ≤ 6746100000 := by decide
  rcases le_total 0 ((x-u 1881500000)-(y-u 6746100000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,0,[1981500000, 3205500000, 3811800000, 6360600000]⟩ ⟨1,0,[1981500000, 3205500000, 3811800000, 6360600000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨2,2,[765200000, 422400000, 0]⟩ ⟨0,2,[422400000, 0]⟩ (by decide +kernel) h
theorem row3_8 (z : Query n layout fan3 fan8 x y) : GoalR n layout x y := by
  have fa : Fits fan3 1893200000 := by decide +kernel
  have gb : Fits fan8 6744500000 := by decide +kernel
  have ab : 1893200000 ≤ 6744500000 := by decide
  have h : (x-u 1893200000)-(y-u 6744500000) ≥ 0 := by
    have p := z.zx.1
    have q := z.zy.2
    norm_num [fan3,fan8,u] at p q ⊢
    linarith
  exact half_ok z fa gb ab true true ⟨1,0,[3205500000, 3811800000]⟩ ⟨1,0,[3205500000, 3811800000]⟩ (by decide +kernel) h
theorem row3_9 (z : Query n layout fan3 fan9 x y) : GoalR n layout x y := by
  have fa : Fits fan3 1931100000 := by decide +kernel
  have gb : Fits fan9 6795700000 := by decide +kernel
  have ab : 1931100000 ≤ 6795700000 := by decide
  rcases le_total 0 ((x-u 1931100000)-(y-u 6795700000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,0,[3205500000, 3811800000, 6360600000]⟩ ⟨1,0,[3205500000, 3811800000, 6360600000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨2,2,[0]⟩ ⟨0,2,[765200000, 422400000, 0]⟩ (by decide +kernel) h
theorem row4_8 (z : Query n layout fan4 fan8 x y) : GoalR n layout x y := by
  have fa : Fits fan4 1981500000 := by decide +kernel
  have gb : Fits fan8 6744500000 := by decide +kernel
  have ab : 1981500000 ≤ 6744500000 := by decide
  have h : (x-u 1981500000)-(y-u 6744500000) ≥ 0 := by
    have p := z.zx.1
    have q := z.zy.2
    norm_num [fan4,fan8,u] at p q ⊢
    linarith
  exact half_ok z fa gb ab true true ⟨1,0,[3811800000]⟩ ⟨1,0,[3811800000]⟩ (by decide +kernel) h
theorem row4_9 (z : Query n layout fan4 fan9 x y) : GoalR n layout x y := by
  have fa : Fits fan4 2567700000 := by decide +kernel
  have gb : Fits fan9 7432300000 := by decide +kernel
  have ab : 2567700000 ≤ 7432300000 := by decide
  rcases le_total 0 ((x-u 2567700000)-(y-u 7432300000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,0,[3811800000, 6360600000]⟩ ⟨1,0,[3811800000, 6360600000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨2,2,[]⟩ ⟨2,2,[]⟩ (by decide +kernel) h
theorem row4_10 (z : Query n layout fan4 fan10 x y) : GoalR n layout x y := by
  have fa : Fits fan4 3199500000 := by decide +kernel
  have gb : Fits fan10 8064100000 := by decide +kernel
  have ab : 3199500000 ≤ 8064100000 := by decide
  rcases le_total 0 ((x-u 3199500000)-(y-u 8064100000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,2,[3811800000, 6360600000, 6744500000]⟩ ⟨2,2,[10000000000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false false ⟨2,1,[10000000000]⟩ ⟨2,2,[10000000000]⟩ (by decide +kernel) h
theorem row5_9 (z : Query n layout fan5 fan9 x y) : GoalR n layout x y := by
  have fa : Fits fan5 3205500000 := by decide +kernel
  have gb : Fits fan9 8014400000 := by decide +kernel
  have ab : 3205500000 ≤ 8014400000 := by decide
  have h : (x-u 3205500000)-(y-u 8014400000) ≥ 0 := by
    have p := z.zx.1
    have q := z.zy.2
    norm_num [fan5,fan9,u] at p q ⊢
    linarith
  exact half_ok z fa gb ab true true ⟨1,0,[6360600000]⟩ ⟨1,0,[6360600000]⟩ (by decide +kernel) h
theorem row5_10 (z : Query n layout fan5 fan10 x y) : GoalR n layout x y := by
  have fa : Fits fan5 3482100000 := by decide +kernel
  have gb : Fits fan10 8344100000 := by decide +kernel
  have ab : 3482100000 ≤ 8344100000 := by decide
  rcases le_total 0 ((x-u 3482100000)-(y-u 8344100000)) with h|h
  · exact half_ok z fa gb ab true true ⟨2,2,[6360600000, 6744500000]⟩ ⟨2,2,[6360600000, 6744500000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨0,1,[0, 10000000000]⟩ ⟨0,1,[0, 10000000000]⟩ (by decide +kernel) h
theorem row5_11 (z : Query n layout fan5 fan11 x y) : GoalR n layout x y := by
  have fa : Fits fan5 3811800000 := by decide +kernel
  have gb : Fits fan11 8819100000 := by decide +kernel
  have ab : 3811800000 ≤ 8819100000 := by decide
  have h : (x-u 3811800000)-(y-u 8819100000) ≤ 0 := by
    have p := z.zx.2
    have q := z.zy.1
    norm_num [fan5,fan11,u] at p q ⊢
    linarith
  exact half_ok z fa gb ab false true ⟨0,1,[0]⟩ ⟨0,1,[0]⟩ (by decide +kernel) h
theorem row6_10 (z : Query n layout fan6 fan10 x y) : GoalR n layout x y := by
  have fa : Fits fan6 3940500000 := by decide +kernel
  have gb : Fits fan10 8507700000 := by decide +kernel
  have ab : 3940500000 ≤ 8507700000 := by decide
  rcases le_total 0 ((x-u 3940500000)-(y-u 8507700000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,2,[6360600000, 6744500000]⟩ ⟨2,2,[6360600000, 6744500000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false false ⟨2,1,[0, 10000000000]⟩ ⟨2,2,[6360600000, 6744500000]⟩ (by decide +kernel) h
theorem row6_11 (z : Query n layout fan6 fan11 x y) : GoalR n layout x y := by
  have fa : Fits fan6 4618250000 := by decide +kernel
  have gb : Fits fan11 9193550000 := by decide +kernel
  have ab : 4618250000 ≤ 9193550000 := by decide
  rcases le_total 0 ((x-u 4618250000)-(y-u 9193550000)) with h|h
  · exact half_ok z fa gb ab true true ⟨1,0,[6360600000, 6744500000, 8014400000]⟩ ⟨1,0,[6360600000, 6744500000, 8014400000]⟩ (by decide +kernel) h
  · exact half_ok z fa gb ab false true ⟨2,2,[0]⟩ ⟨2,2,[0]⟩ (by decide +kernel) h
end
end A3.U
