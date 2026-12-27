import Rows
namespace A3.U
noncomputable section
set_option maxHeartbeats 12000000
variable {n : ℕ} [NeZero n] {x y : ℝ}

theorem farOK (ex : angle n x = x) (ey : angle n y = y)
    (far : Far x y) (hx : 0 ≤ x) (ax : x ≤ 1) (ay : y ≤ 1) : GoalR n layout x y := by
  obtain ⟨f,m,l⟩ := locate hx ax
  obtain ⟨g,k,r⟩ := locate (show 0 ≤ y by linarith [far.1,u_nn short]) ay
  have z : Query n layout f g x y :=
    ⟨List.mem_append_left _ m,List.mem_append_left _ k,l,r,ex,ey,far⟩
  simp only [sectors,List.mem_cons,List.not_mem_nil,or_false] at m k
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row0_6 z
    · exact row0_7 z
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row1_6 z
    · exact row1_7 z
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row2_6 z
    · exact row2_7 z
    · exact row2_8 z
    · exact row2_9 z
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row3_8 z
    · exact row3_9 z
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row4_8 z
    · exact row4_9 z
    · exact row4_10 z
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row5_9 z
    · exact row5_10 z
    · exact row5_11 z
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact row6_10 z
    · exact row6_11 z
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
  · rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
    · exact skipPair z (by decide +kernel)
end
end A3.U
