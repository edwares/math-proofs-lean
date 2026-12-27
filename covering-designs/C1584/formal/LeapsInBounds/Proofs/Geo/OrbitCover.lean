import LeapsInBounds.Proofs.Geo.Orbit
import LeapsInBounds.Proofs.Geo.OrbitCatalog
import LeapsInBounds.Proofs.Geo.Mask

/-! A rotation of the common rows and labels preserves solvability.
The finite test checks the entire tag list after each proposed move.
It requires no assumption on the order of the rotation. -/
namespace C1584.Geo.CheckAll
open Scan Search
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def selected (k : Fin 6) (pool : Nat) (t : List Tag) : Bool :=
  pool.testBit (bitsOf t) && path k (bitsOf t) == t

def covered (k : Fin 6) (q : Fin 13 → Fin 13) (ms chosen : List Nat) : Bool :=
  let inPool := selected k (bag chosen)
  ms.all fun m =>
    let t := path k m
    let u := move k q t
    inPool t || inPool u || inPool (move k q u)

variable {k : Fin 6} {a : List (List Nat)} {p : I → I} {q qi : Fin 13 → Fin 13}
  {pairs ms chosen : List Nat}

theorem orbitCover (shape : Recognition.Shape a)
    (stable : ∀ i ∈ pairs, Stable k a i)
    (inc : included k pairs ms = true)
    (perm : GoodPerm k p q qi)
    (inv : ∀ j, q (qi j) = j ∧ qi (q j) = j)
    (sym : CatalogSym a q qi)
    (cover : covered k q ms chosen = true)
    (ok : allOK k a chosen) : CatalogOf k a := by
  have back (t : List Tag) : Solved k a (move k q t) → Solved k a t :=
    autoUndo perm (autoCatalog inv sym)
  have single (t : List Tag) (ht : selected k (bag chosen) t = true) : Solved k a t := by
    obtain ⟨m,e⟩ := Bool.and_eq_true_iff.mp ht
    rw [← eq_of_beq e]
    exact solved_of_pass shape (ok _ (bit_mem m))
  apply of_solved stable
  intro t ht
  obtain ⟨ts,hb,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ht)
  obtain ⟨b,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp inc _ hb)
  rw [← eq_of_beq g]
  have u := List.all_eq_true.mp cover _ (bit_mem b)
  simp only [Bool.or_eq_true] at u
  rcases u with (h | h) | h
  · exact single _ h
  · exact back _ (single _ h)
  · exact back _ (back _ (single _ h))

#print axioms orbitCover
end C1584.Geo.CheckAll
