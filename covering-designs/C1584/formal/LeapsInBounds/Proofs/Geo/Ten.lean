import LeapsInBounds.Proofs.Geo.SideSearch

namespace C1584.Geo.Search
open Scan
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000

/-- All ten eligible columns have degree seven. -/
def ten : List Tag := [(7,true),(7,true),(25,true),(25,true),(42,true),(42,true),
  (52,true),(76,true),(77,false),(82,true),(97,true),(114,false),(116,false)]

theorem passTen : pass ten = true := by decide +kernel

#print axioms passTen
end C1584.Geo.Search
