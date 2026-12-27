module
public import LeapsInBounds.Proofs.C1584.Paths

@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384

theorem exclude20 : blocked path20 = true := by decide +kernel
theorem exclude21 : blocked path21 = true := by decide +kernel
theorem exclude22 : blocked path22 = true := by decide +kernel
theorem exclude23 : blocked path23 = true := by decide +kernel

end C1584.Scan
