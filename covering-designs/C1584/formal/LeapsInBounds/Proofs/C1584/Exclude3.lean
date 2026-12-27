module
public import LeapsInBounds.Proofs.C1584.Paths

@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384

theorem exclude12 : blocked path12 = true := by decide +kernel
theorem exclude13 : blocked path13 = true := by decide +kernel

end C1584.Scan
