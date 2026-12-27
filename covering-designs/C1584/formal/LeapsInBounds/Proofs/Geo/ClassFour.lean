import LeapsInBounds.Proofs.Geo.StarTest
namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

def catalogFour : List (List Nat) := addSwaps 4 (addSwaps 2 (addSwaps 0 ([[1429,1514,3610,3685,4777,4822,6438,6489],
  [1493,1626,3498,3629,4841,6489,6502,6806],
  [1493,1962,3674,3685,4329,4790,6502,6937],
  [1493,2406,3674,4822,4841,5546,6427,7717],
  [1685,1770,3354,3429,4521,4566,6694,6745],
  [1749,1770,3418,3429,4566,4585,6681,6694],
  [1749,1770,3418,3877,4585,5014,6246,6713],
  [1749,2662,3418,4566,4585,5802,6683,7461],
  [1749,3418,3429,3754,4585,4710,6550,6685]])))

private theorem p0 (h : CatalogOf 3 catalogFour) : Strict 3 0 :=
  certify h 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6 (h : CatalogOf 3 catalogFour) : Strict 3 6 :=
  certify h 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7 (h : CatalogOf 3 catalogFour) : Strict 3 7 :=
  certify h 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p9 (h : CatalogOf 3 catalogFour) : Strict 3 9 :=
  certify h 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem otherFour_of_catalog (h : CatalogOf 3 catalogFour) : Other 3 :=
  fourth_of_four (p0 h) (p6 h) (p7 h) (p9 h)

#print axioms otherFour_of_catalog
end C1584.Geo
