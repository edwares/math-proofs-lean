import LeapsInBounds.Proofs.Geo.Pruned
import LeapsInBounds.Proofs.Geo.Ten

namespace C1584.Geo.Search
open Scan

def trial (m : Nat) : List Tag := (List.range 13).map fun i =>
  ((ten[i]?.getD (0,false)).1, m.testBit i)

end C1584.Geo.Search
