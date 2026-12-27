module
public import LeapsInBounds.Proofs.C1584.Paths

@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384

theorem exclude0 : blocked path0 = true := by decide +kernel
theorem exclude1 : blocked path1 = true := by decide +kernel
theorem exclude2 : blocked path2 = true := by decide +kernel
theorem exclude3 : blocked path3 = true := by decide +kernel
theorem exclude4 : blocked path4 = true := by decide +kernel

end C1584.Scan
