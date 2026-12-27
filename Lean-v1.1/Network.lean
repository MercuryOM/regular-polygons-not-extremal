import Half
namespace A3.U
noncomputable section
set_option maxHeartbeats 12000000
def fan0 : Fan := ⟨⟨0,422400000⟩,0⟩
def fan1 : Fan := ⟨⟨422400000,765200000⟩,1981500000⟩
def fan2 : Fan := ⟨⟨765200000,1893200000⟩,1893200000⟩
def fan3 : Fan := ⟨⟨1893200000,1981500000⟩,1981500000⟩
def fan4 : Fan := ⟨⟨1981500000,3205500000⟩,0⟩
def fan5 : Fan := ⟨⟨3205500000,3811800000⟩,3811800000⟩
def fan6 : Fan := ⟨⟨3811800000,5633600000⟩,3811800000⟩
def fan7 : Fan := ⟨⟨5633600000,6360600000⟩,6360600000⟩
def fan8 : Fan := ⟨⟨6360600000,6744500000⟩,6360600000⟩
def fan9 : Fan := ⟨⟨6744500000,8014400000⟩,10000000000⟩
def fan10 : Fan := ⟨⟨8014400000,8819100000⟩,8014400000⟩
def fan11 : Fan := ⟨⟨8819100000,10000000000⟩,10000000000⟩
def fan12 : Fan := ⟨⟨0,0⟩,3811800000⟩
def fan13 : Fan := ⟨⟨0,0⟩,6360600000⟩
def fan14 : Fan := ⟨⟨3811800000,3811800000⟩,6360600000⟩
def sectors := [fan0, fan1, fan2, fan3, fan4, fan5, fan6, fan7, fan8, fan9, fan10, fan11]
def layout := sectors ++ [fan12,fan13,fan14]
theorem tidy : clean layout = true := by decide +kernel

theorem locate {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) : ∃ f ∈ sectors, Zone f x := by
  have h0 : u fan0.s.l ≤ x := by change u 0 ≤ x;simpa using a
  rcases le_total x (u fan0.s.r) with h|h1
  · exact ⟨fan0,by simp [sectors],h0,h⟩
  rcases le_total x (u fan1.s.r) with h|h2
  · exact ⟨fan1,by simp [sectors],h1,h⟩
  rcases le_total x (u fan2.s.r) with h|h3
  · exact ⟨fan2,by simp [sectors],h2,h⟩
  rcases le_total x (u fan3.s.r) with h|h4
  · exact ⟨fan3,by simp [sectors],h3,h⟩
  rcases le_total x (u fan4.s.r) with h|h5
  · exact ⟨fan4,by simp [sectors],h4,h⟩
  rcases le_total x (u fan5.s.r) with h|h6
  · exact ⟨fan5,by simp [sectors],h5,h⟩
  rcases le_total x (u fan6.s.r) with h|h7
  · exact ⟨fan6,by simp [sectors],h6,h⟩
  rcases le_total x (u fan7.s.r) with h|h8
  · exact ⟨fan7,by simp [sectors],h7,h⟩
  rcases le_total x (u fan8.s.r) with h|h9
  · exact ⟨fan8,by simp [sectors],h8,h⟩
  rcases le_total x (u fan9.s.r) with h|h10
  · exact ⟨fan9,by simp [sectors],h9,h⟩
  rcases le_total x (u fan10.s.r) with h|h11
  · exact ⟨fan10,by simp [sectors],h10,h⟩
  exact ⟨fan11,by simp [sectors],h11,by change x ≤ u M;simpa using b⟩
variable {n : ℕ} [NeZero n] {x y : ℝ}

theorem skipPair {f g : Fan} (z : Query n layout f g x y)
    (h : g.s.r ≤ f.s.l+short ∨ M+f.s.r ≤ g.s.l+short) : GoalR n layout x y := by
  have a := z.zx
  have b := z.zy
  have c := z.far
  unfold Zone at a b
  unfold Far at c
  rcases h with h|h
  · have e := u_le.mpr h
    rw [u_add] at e
    exfalso;linarith
  have e := u_le.mpr h
  rw [u_add,u_add,um] at e
  exfalso;linarith
end
end A3.U
