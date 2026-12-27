import LeapsInBounds.Proofs.Geo.OneTies

namespace C1584.StarTable.ClassOne
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

theorem checked (z : Fin 13) (hz : z ∈ reps)
    (p : Nat) (hp : p < width z) (q : Nat) (hq : q < width z)
    (U : Finset (Finset V)) (h : completeFor (data z) p q U) :
    LocalDemand.rejects U (cap z) := by
  simp [reps] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forcedSound test0 cover0 hp hq h
  · exact forcedSound test2 cover2 hp hq h
  · exact forcedSound test4 cover4 hp hq h
  · exact Or.inl (sound test6 hp hq h)
  · exact forcedSound test10 cover10 hp hq h
  · exact Or.inl (sound test11 hp hq h)
  · exact Or.inl (sound test12 hp hq h)

private def pass (z : Fin 13) := CatalogTest.test (data z) (width z) catalog z

private theorem pass0 : pass 0 = true := by decide +kernel
private theorem pass2 : pass 2 = true := by decide +kernel
private theorem pass4 : pass 4 = true := by decide +kernel
private theorem pass6 : pass 6 = true := by decide +kernel
private theorem pass10 : pass 10 = true := by decide +kernel
private theorem pass11 : pass 11 = true := by decide +kernel
private theorem pass12 : pass 12 = true := by decide +kernel

theorem fitsPrivate_of_template {b : Fin 13 → Nat} (h : FromCatalog b)
    (z : Fin 13) (hz : z ∈ reps) :
    ∃ p < width z, ∀ i : Fin 8, Matches (data z) p z b i.val := by
  apply CatalogTest.captured h
  simp [reps] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass2
  · exact pass4
  · exact pass6
  · exact pass10
  · exact pass11
  · exact pass12

#print axioms checked
#print axioms fitsPrivate_of_template
end C1584.StarTable.ClassOne
