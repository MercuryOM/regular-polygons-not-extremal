import Sites
namespace A3.L
set_option maxHeartbeats 20000000
theorem size_ok : sizes X Y W = true := by decide +kernel
theorem gen_ok : generic X Y = true := by decide +kernel
end A3.L
