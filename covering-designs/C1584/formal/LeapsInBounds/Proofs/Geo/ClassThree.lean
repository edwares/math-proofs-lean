import LeapsInBounds.Proofs.Geo.C3P0
import LeapsInBounds.Proofs.Geo.C3P1
import LeapsInBounds.Proofs.Geo.C3P2
import LeapsInBounds.Proofs.Geo.C3P3
import LeapsInBounds.Proofs.Geo.C3P4
import LeapsInBounds.Proofs.Geo.C3P5
import LeapsInBounds.Proofs.Geo.C3P6
import LeapsInBounds.Proofs.Geo.C3P7
import LeapsInBounds.Proofs.Geo.C3P8
import LeapsInBounds.Proofs.Geo.C3P9
import LeapsInBounds.Proofs.Geo.C3P10
import LeapsInBounds.Proofs.Geo.C3P11
import LeapsInBounds.Proofs.Geo.C3P12
import LeapsInBounds.Proofs.Geo.Sound
namespace C1584.StarTable.ClassThree
open LocalDemand Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

def data : P → Rows
  | 0 => C3P0.a
  | 1 => C3P1.a
  | 2 => C3P2.a
  | 3 => C3P3.a
  | 4 => C3P4.a
  | 5 => C3P5.a
  | 6 => C3P6.a
  | 7 => C3P7.a
  | 8 => C3P8.a
  | 9 => C3P9.a
  | 10 => C3P10.a
  | 11 => C3P11.a
  | 12 => C3P12.a

def width : P → Nat
  | 0 => 840
  | 1 => 840
  | 2 => 840
  | 3 => 840
  | 4 => 840
  | 5 => 840
  | 6 => 800
  | 7 => 800
  | 8 => 784
  | 9 => 840
  | 10 => 104
  | 11 => 840
  | 12 => 880

def limit : P → Nat
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 2
  | 9 => 3
  | 10 => 3
  | 11 => 2
  | 12 => 2

theorem checked (z : P) : test (data z) (width z) (limit z) = true := by
  have ha : ∀ z : Fin 13, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 := by decide
  rcases ha z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact C3P0.checked
  · exact C3P1.checked
  · exact C3P2.checked
  · exact C3P3.checked
  · exact C3P4.checked
  · exact C3P5.checked
  · exact C3P6.checked
  · exact C3P7.checked
  · exact C3P8.checked
  · exact C3P9.checked
  · exact C3P10.checked
  · exact C3P11.checked
  · exact C3P12.checked

def represented (U : P → Finset (Finset V)) : Prop :=
  ∀ z, ∃ p < width z, ∃ q < width z, completeFor (data z) p q (U z)

theorem target : (∑ z : P, (limit z + 1)) = 49 := by
  have all : (List.finRange 13).toFinset = (univ : Finset P) := by ext; simp
  rw [← all,List.sum_toFinset _ (List.nodup_finRange 13)]
  decide +kernel

/-- The central open premise is representation of the missing triples
    by the encoded stars for every admissible pair of marked links.
    Each family S z is indexed by the six residual rows. The coordinates
    are the twelve remaining labels after deleting the center. -/
theorem noResidual (R : Fin 6 → Finset P) (S : P → Fin 6 → Finset V)
    (U : P → Finset (Finset V))
    (hr : ∀ j, (R j).card = 8)
    (hs : ∀ z, ∀ j ∈ through univ R z, (S z j).card = 7)
    (cov : ∀ z, covers (U z) (through univ R z) (S z))
    (cat : represented U) : False := by
  have point (z : P) : limit z + 1 ≤ (through univ R z).card := by
    obtain ⟨p,hp,q,hq,H⟩ := cat z
    exact exclusion (checked z) hp hq H (cov z) (hs z)
  have b := sum_le_sum (s:=univ) (fun z _ => point z)
  rw [target, total _ R 8 (fun j _ => hr j)] at b
  simp at b

#print axioms checked
#print axioms noResidual
end C1584.StarTable.ClassThree
