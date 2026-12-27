module
public import LeapsInBounds.Proofs.C1584.Paths

@[expose] public section
namespace C1584.Scan
set_option maxHeartbeats 500000000
set_option maxRecDepth 16384

theorem exclude15 : blocked path15 = true := by decide +kernel
theorem exclude16 : blocked path16 = true := by decide +kernel
theorem exclude17 : blocked path17 = true := by decide +kernel
theorem exclude18 : blocked path18 = true := by decide +kernel

end C1584.Scan
