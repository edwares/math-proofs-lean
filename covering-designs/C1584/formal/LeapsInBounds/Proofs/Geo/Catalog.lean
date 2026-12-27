import LeapsInBounds.Proofs.Geo.Packed

namespace C1584.StarTable

/-- Swapping the endpoints of a repeated trace preserves the shared array. -/
def swapPair (i r : Nat) :=
  if r.testBit i == r.testBit (i+1) then r else r ^^^ (3 <<< i)

def addSwaps (i : Nat) (ts : List (List Nat)) := ts ++ ts.map (List.map (swapPair i))

/-- Two templates and twelve exceptional sides, with all three repeated
    pairs permuted independently. The reduction to this list is separate. -/
def catalog : List (List Nat) := addSwaps 4 (addSwaps 2 (addSwaps 0 [
  [725,1894,2394,3305,4778,5913,6437,7318],
  [853,1766,2266,3433,4906,5785,6309,7446],
  [981,1894,3305,3418,5034,5659,6453,7318],
  [981,1894,3305,3418,5034,5661,6453,7318],
  [981,1894,3305,3418,5034,5689,6453,7318],
  [981,1894,3305,3418,5034,5721,6453,7318],
  [981,1894,3305,3418,5034,5785,6453,7318],
  [981,1894,3305,3418,5034,6453,7318,7705],
  [1749,1894,2537,3418,4921,5802,6550,7207],
  [1749,1894,2537,3418,4921,5802,6550,7213],
  [1749,1894,2537,3418,4921,5802,6550,7221],
  [1749,1894,2537,3418,4921,5802,6550,7269],
  [1749,1894,2537,3418,4921,5802,6550,7333],
  [1749,1894,2537,3418,4921,5802,6550,7717]]))

def expand (r : Nat) :=
  if ((List.range 13).filter (r.testBit ·)).length == 6 then
    ((List.range 13).filter fun j => !r.testBit j).map fun j => r ||| 2^j
  else [r]

def FromCatalog (b : Fin 13 → Nat) : Prop :=
  ∃ t ∈ catalog, ∃ g : Nat → Nat, (∀ r ∈ t, g r ∈ expand r) ∧
    ∀ i : Fin 8, ∃ r ∈ t, ∀ j : Fin 13, (b j).testBit i.val = true → (g r).testBit j.val = true

end C1584.StarTable
