module
public import LeapsInBounds.Proofs.C1584.Paths

@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384

theorem exclude7 : blocked path7 = true := by decide +kernel
theorem exclude8 : blocked path8 = true := by decide +kernel
theorem exclude9 : blocked path9 = true := by decide +kernel
theorem exclude10 : blocked path10 = true := by decide +kernel
theorem exclude11 : blocked path11 = true := by decide +kernel

end C1584.Scan
