import LeapsInBounds.Proofs.Geo.StarTest
namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

def catalogSix : List (List Nat) := addSwaps 10 (addSwaps 2 (addSwaps 0 ([[1365,1754,2534,2665,5418,5797,6553,6678],
  [1381,1770,2518,2649,5402,5781,6569,6694],
  [1397,1754,2534,3689,5546,5765,6553,6710],
  [1445,1498,2790,5678,5717,6505,6550,6809],
  [1493,1658,2534,2761,5546,6457,6806,7717],
  [1493,1754,2793,2918,5546,5671,6294,6937],
  [1509,1770,2777,2902,5530,5655,6310,6953],
  [1509,2726,2777,5530,5738,5781,6445,6486]])))

private theorem p0 (h : CatalogOf 5 catalogSix) : Strict 5 0 :=
  certify h 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4 (h : CatalogOf 5 catalogSix) : Strict 5 4 :=
  certify h 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p5 (h : CatalogOf 5 catalogSix) : Strict 5 5 :=
  certify h 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7 (h : CatalogOf 5 catalogSix) : Strict 5 7 :=
  certify h 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem otherSix_of_catalog (h : CatalogOf 5 catalogSix) : Other 5 :=
  sixth_of_four (p0 h) (p4 h) (p5 h) (p7 h)

#print axioms otherSix_of_catalog
end C1584.Geo
