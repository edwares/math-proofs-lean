import LeapsInBounds.Proofs.Geo.Catalog
import LeapsInBounds.Proofs.Geo.Match

namespace C1584.StarTable
open ClassThree
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536

/-- The set of packed star indices in which some row contains the given
    row with the center deleted. A row missing the center gives no restriction. -/
def candidates (z : Fin 13) (w : Nat) : Nat :=
  if w.testBit z.val then
    unionBits (data z) fun r =>
      (vs.filter fun j => w.testBit (z.succAbove j).val).foldr (fun j x => col r j &&& x)
        (ones (width z))
  else ones (width z)

def allChoices (z : Fin 13) : List Nat → Nat → Bool
  | [], s => s != 0
  | r :: t, s =>
    ((expand r).map (candidates z)).eraseDups.all (fun v => allChoices z t (s &&& v))

def testCatalog (z : Fin 13) := catalog.all fun t => allChoices z t (ones (width z))

private theorem row_match (p n : Nat) (r : Array Nat) (l : List V)
    (h : (l.foldr (fun j x => col r j &&& x) n).testBit p = true) :
    ∀ j ∈ l, (col r j).testBit p = true := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hm
    · exact h.1
    · exact ih h.2 _ hm

private theorem getStar (z : Fin 13) (g : Nat → Nat) (t : List Nat) (s : Nat)
    (hg : ∀ r ∈ t, g r ∈ expand r)
    (ok : allChoices z t s = true) :
    ∃ p, s.testBit p = true ∧ ∀ r ∈ t, (candidates z (g r)).testBit p = true := by
  induction t generalizing s with
  | nil =>
    simp [allChoices] at ok
    by_contra h
    apply ok
    apply Nat.eq_of_testBit_eq
    intro p
    simp only [Nat.zero_testBit]
    cases e : s.testBit p
    · rfl
    · exact False.elim (h ⟨p,e,by simp⟩)
  | cons r t ih =>
    rw [allChoices,List.all_eq_true] at ok
    have ht := ok _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨g r,hg r (by simp),rfl⟩))
    obtain ⟨p,hp,hm⟩ := ih _ (fun i hi => hg i (List.mem_cons_of_mem _ hi)) ht
    rw [Nat.testBit_and,Bool.and_eq_true] at hp
    refine ⟨p,hp.1,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hx
    · exact hp.2
    · exact hm i hx

theorem fitsPrivate_of_pass {b : Fin 13 → Nat} (h : FromCatalog b)
    (pass : ∀ z, testCatalog z = true) : FitsPrivate b := by
  obtain ⟨t,ht,g,hg,sub⟩ := h
  intro z
  obtain ⟨p,hp,inc⟩ := getStar z g t _ hg (List.all_eq_true.mp (pass z) t ht)
  rw [ones,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hp
  refine ⟨p,hp,fun i hi => ?_⟩
  obtain ⟨r,hr,holds⟩ := sub i
  have a := inc _ hr
  rw [candidates,ite_eq_left (holds z hi),unionBit] at a
  obtain ⟨row,rmem,hit⟩ := a
  exact ⟨row,rmem,fun j hj => row_match p _ row _ hit j
    (List.mem_filter.mpr ⟨List.mem_finRange j,holds _ hj⟩)⟩

-- Separate reductions keep peak kernel memory bounded by a single center.
private theorem pass0 : testCatalog 0 = true := by decide +kernel
private theorem pass1 : testCatalog 1 = true := by decide +kernel
private theorem pass2 : testCatalog 2 = true := by decide +kernel
private theorem pass3 : testCatalog 3 = true := by decide +kernel
private theorem pass4 : testCatalog 4 = true := by decide +kernel
private theorem pass5 : testCatalog 5 = true := by decide +kernel
private theorem pass6 : testCatalog 6 = true := by decide +kernel
private theorem pass7 : testCatalog 7 = true := by decide +kernel
private theorem pass8 : testCatalog 8 = true := by decide +kernel
private theorem pass9 : testCatalog 9 = true := by decide +kernel
private theorem pass10 : testCatalog 10 = true := by decide +kernel
private theorem pass11 : testCatalog 11 = true := by decide +kernel
private theorem pass12 : testCatalog 12 = true := by decide +kernel

theorem fitsPrivate_of_template {b : Fin 13 → Nat} (h : FromCatalog b) : FitsPrivate b := by
  apply fitsPrivate_of_pass h
  intro z
  have cases13 : ∀ x : Fin 13, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by decide
  rcases cases13 z with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass0
  · exact pass1
  · exact pass2
  · exact pass3
  · exact pass4
  · exact pass5
  · exact pass6
  · exact pass7
  · exact pass8
  · exact pass9
  · exact pass10
  · exact pass11
  · exact pass12

#print axioms fitsPrivate_of_template
end C1584.StarTable
