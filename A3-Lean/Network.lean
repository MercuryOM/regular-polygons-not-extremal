import Boxes
namespace A3.U
set_option maxHeartbeats 50000000
def fan0 : Fan := ⟨⟨0,420454978⟩,0⟩
def fan1 : Fan := ⟨⟨420454978,763010488⟩,1981610877⟩
def fan2 : Fan := ⟨⟨763010488,1893057154⟩,1893057154⟩
def fan3 : Fan := ⟨⟨1893057154,1981610877⟩,1981610877⟩
def fan4 : Fan := ⟨⟨1981610877,3240240031⟩,0⟩
def fan5 : Fan := ⟨⟨3240240031,3806110359⟩,3806110359⟩
def fan6 : Fan := ⟨⟨3806110359,4076171284⟩,3806110359⟩
def fan7 : Fan := ⟨⟨4076171284,5040532034⟩,5040532034⟩
def fan8 : Fan := ⟨⟨5040532034,5631150593⟩,3806110359⟩
def fan9 : Fan := ⟨⟨5631150593,6359119368⟩,6359119368⟩
def fan10 : Fan := ⟨⟨6359119368,6744656367⟩,6359119368⟩
def fan11 : Fan := ⟨⟨6744656367,8045169623⟩,10000000000⟩
def fan12 : Fan := ⟨⟨8045169623,9154586119⟩,8045169623⟩
def fan13 : Fan := ⟨⟨9154586119,10000000000⟩,10000000000⟩
def fan14 : Fan := ⟨⟨0,0⟩,3806110359⟩
def fan15 : Fan := ⟨⟨0,0⟩,6359119368⟩
def fan16 : Fan := ⟨⟨3806110359,3806110359⟩,6359119368⟩
def fan17 : Fan := ⟨⟨0,0⟩,10000000000⟩
def layout : List Fan := [fan0, fan1, fan2, fan3, fan4, fan5, fan6, fan7, fan8, fan9, fan10, fan11, fan12, fan13, fan14, fan15, fan16, fan17]
theorem tidy : clean layout = true := by decide +kernel
theorem fit0 : good fan0 = true := by decide +kernel
theorem mem0 : fan0 ∈ layout := by simp [layout]
theorem fit1 : good fan1 = true := by decide +kernel
theorem mem1 : fan1 ∈ layout := by simp [layout]
theorem fit2 : good fan2 = true := by decide +kernel
theorem mem2 : fan2 ∈ layout := by simp [layout]
theorem fit3 : good fan3 = true := by decide +kernel
theorem mem3 : fan3 ∈ layout := by simp [layout]
theorem fit4 : good fan4 = true := by decide +kernel
theorem mem4 : fan4 ∈ layout := by simp [layout]
theorem fit5 : good fan5 = true := by decide +kernel
theorem mem5 : fan5 ∈ layout := by simp [layout]
theorem fit6 : good fan6 = true := by decide +kernel
theorem mem6 : fan6 ∈ layout := by simp [layout]
theorem fit7 : good fan7 = true := by decide +kernel
theorem mem7 : fan7 ∈ layout := by simp [layout]
theorem fit8 : good fan8 = true := by decide +kernel
theorem mem8 : fan8 ∈ layout := by simp [layout]
theorem fit9 : good fan9 = true := by decide +kernel
theorem mem9 : fan9 ∈ layout := by simp [layout]
theorem fit10 : good fan10 = true := by decide +kernel
theorem mem10 : fan10 ∈ layout := by simp [layout]
theorem fit11 : good fan11 = true := by decide +kernel
theorem mem11 : fan11 ∈ layout := by simp [layout]
theorem fit12 : good fan12 = true := by decide +kernel
theorem mem12 : fan12 ∈ layout := by simp [layout]
theorem fit13 : good fan13 = true := by decide +kernel
theorem mem13 : fan13 ∈ layout := by simp [layout]
end A3.U
