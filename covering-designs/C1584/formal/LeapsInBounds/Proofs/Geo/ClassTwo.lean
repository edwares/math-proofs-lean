import LeapsInBounds.Proofs.Geo.StarTest
namespace C1584.Geo
open StarTable
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false

def catalogTwo : List (List Nat) := addSwaps 7 (addSwaps 4 (addSwaps 2 (addSwaps 0 ([[1237,1882,2406,2793,5290,5925,6425,6806],
  [1749,1882,2793,3430,4901,5294,6806,7449]]))))

private theorem p0 (h : CatalogOf 1 catalogTwo) : Strict 1 0 :=
  certify h 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p2 (h : CatalogOf 1 catalogTwo) : Strict 1 2 :=
  certify h 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p4 (h : CatalogOf 1 catalogTwo) : Strict 1 4 :=
  certify h 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p6 (h : CatalogOf 1 catalogTwo) : Strict 1 6 :=
  certify h 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p7 (h : CatalogOf 1 catalogTwo) : Strict 1 7 :=
  certify h 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p9 (h : CatalogOf 1 catalogTwo) : Strict 1 9 :=
  certify h 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p10 (h : CatalogOf 1 catalogTwo) : Strict 1 10 :=
  certify h 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p11 (h : CatalogOf 1 catalogTwo) : Strict 1 11 :=
  certify h 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem p12 (h : CatalogOf 1 catalogTwo) : Strict 1 12 :=
  certify h 12 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem otherTwo_of_catalog (h : CatalogOf 1 catalogTwo) : Other 1 :=
  second_of_nine (p0 h) (p2 h) (p4 h) (p6 h) (p7 h) (p9 h) (p10 h) (p11 h) (p12 h)

#print axioms otherTwo_of_catalog
end C1584.Geo
