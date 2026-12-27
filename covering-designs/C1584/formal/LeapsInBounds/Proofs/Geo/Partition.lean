import LeapsInBounds.Proofs.Geo.Assignment
import LeapsInBounds.Proofs.Geo.Ten

namespace C1584.Geo.Search
open Scan
set_option maxHeartbeats 500000000
set_option maxRecDepth 65536

def atMostEight (ts : List Tag) := decide ((ts.filter Prod.snd).length ≤ 8)
def rest := roster.filter atMostEight
def oneOff := [0,1,2,3,4,5,6,7,9,10].map (fun j => ten.set j ((ten[j]?.getD (0,false)).1,false))
def known := ten :: oneOff

theorem counts : roster.length = 386 ∧ rest.length = 375 := by decide +kernel

theorem covered : ∀ ts ∈ roster, atMostEight ts = false → ts ∈ known := by decide +kernel

theorem allCases (small : ∀ ts ∈ rest, pass ts = true)
    (high : ∀ ts ∈ known, pass ts = true) : ∀ ts ∈ roster, pass ts = true := by
  intro ts ht
  cases h : atMostEight ts with
  | true => exact small ts (List.mem_filter.mpr ⟨ht,h⟩)
  | false => exact high ts (covered ts ht h)

#print axioms counts
#print axioms covered
end C1584.Geo.Search
