import LeapsInBounds.Proofs.Geo.GenericSym

/-! A computable cover of a canonical roster by integer masks.
The presence proof always checks the tag list itself, including its order. -/
namespace C1584.Geo.CheckAll
open Scan Search
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def path (k : Fin 6) (m : Nat) :=
  (List.range 13).map fun j => ((Packed.representatives k)[j]?.getD 0, m.testBit j)

def bitsOf (l : List Tag) := l.foldr (fun t w => (if t.2 then 1 else 0) + 2*w) 0
def bag (ms : List Nat) := ms.foldr (fun i w => (1 <<< i) ||| w) 0

theorem bit_mem {ms : List Nat} {i : Nat} (h : (bag ms).testBit i = true) : i ∈ ms := by
  induction ms with
  | nil => simp [bag] at h
  | cons j ms ih =>
    change (((1 <<< j) ||| bag ms) : Nat).testBit i = true at h
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with e|h
    · subst j; simp
    · exact List.mem_cons_of_mem _ (ih h)

def included (k : Fin 6) (p ms : List Nat) :=
  (roster k).all fun ts =>
    let t := p.foldr twist ts
    (bag ms).testBit (bitsOf t) && path k (bitsOf t) == t

def allOK (k : Fin 6) (a : List (List Nat)) (ms : List Nat) :=
  ∀ m ∈ ms, passWith Pruned.test a (path k m) = true

variable {k : Fin 6} {a : List (List Nat)} {p ms : List Nat}

theorem join {l r : List Nat} (u : allOK k a l) (v : allOK k a r) : allOK k a (l ++ r) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (u m) (v m)

theorem assemble (h : included k p ms = true) (evidence : allOK k a ms) :
    canonicalPass k a p := by
  intro t ht
  obtain ⟨ts,hb,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ht)
  have x := List.all_eq_true.mp h _ hb
  obtain ⟨b,g⟩ := Bool.and_eq_true_iff.mp x
  exact (eq_of_beq g) ▸ evidence _ (bit_mem b)

#print axioms assemble
end C1584.Geo.CheckAll
