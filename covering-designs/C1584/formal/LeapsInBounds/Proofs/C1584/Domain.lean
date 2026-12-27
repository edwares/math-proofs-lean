module
public import LeapsInBounds.Proofs.C1584.Bridge

/-! Domains for a private column. Bit b of a domain records whether
the eight private rows may meet a point in mask b. -/
@[expose] public section
namespace C1584.Scan
open Finset Packed Matrix
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-- A tag gives the known common mask, and whether the total degree is seven. -/
abbrev Tag := ℕ × Bool
abbrev Item := Tag × ℕ

def wt (a : ℕ) : ℕ :=
  let b := a - ((a >>> 1) &&& 85)
  let c := (b &&& 51) + ((b >>> 2) &&& 51)
  (c + (c >>> 4)) &&& 15

def table (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p n then (table p n) ||| (2^n) else table p n

def bits (p : ℕ → Bool) := table p 256

theorem tableBit (p : ℕ → Bool) (n b : ℕ) :
    (table p n).testBit b = true ↔ b < n ∧ p b = true := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [table]
    split <;> simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih] <;> by_cases e : n = b
    all_goals grind

theorem bitsBit (p : ℕ → Bool) (b : ℕ) :
    (bits p).testBit b = true ↔ b < 256 ∧ p b = true := tableBit _ _ _

def choices : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, d => if d = 0 then [] else
    let b := d.log2
    b :: choices n (d % (2^b))

theorem choicesMem {b d n : ℕ} (h : d.testBit b = true) (lt : d < 2^n) :
    b ∈ choices n d := by
  induction n generalizing d with
  | zero =>
    have : d = 0 := by simp at lt; omega
    simp [this] at h
  | succ n ih =>
    have ne : d ≠ 0 := by intro e; simp [e] at h
    have le := (Nat.log2_lt ne).mpr lt
    rw [choices,ite_eq_right ne,List.mem_cons]
    by_cases eq : b = d.log2
    · exact .inl eq
    have bl : b < d.log2 := by
      by_contra! r
      have low : d < 2^b := (Nat.log2_lt ne).mp (by omega)
      rw [Nat.testBit_lt_two_pow low] at h
      contradiction
    apply Or.inr
    apply ih
    · simp [Nat.testBit_mod_two_pow,h,bl]
    · exact (Nat.mod_lt d (Nat.pow_pos (n:=d.log2) (by decide : 0 < 2))).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Branch on a small index so the kernel can reuse closed table entries. -/
def memo : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, f, _ => f 0
  | n+1, f, b => if b < 2^n then memo n f b
                 else memo n (fun k => f (k+2^n)) (b-2^n)

theorem memo_eq (n : ℕ) (f : ℕ → ℕ) (x : ℕ) (h : x < 2^n) : memo n f x = f x := by
  induction n generalizing x f with
  | zero => simp at h; rw [memo,show x = 0 by omega]
  | succ n ih =>
    rw [memo]
    split
    · exact ih f x (by assumption)
    · rw [Nat.pow_succ] at h
      rw [ih _ _ (by omega),Nat.sub_add_cancel (by omega)]

/-- Every row occurs in exactly seven columns. -/
def rowBits (r : ℕ) (yes : Bool) := memo 3 (fun j => bits fun b => b.testBit j == yes) r

def room (used : List Item) (remaining : ℕ) : ℕ :=
  (List.range 8).foldr (fun r d =>
    let count := (used.filter fun u => u.2.testBit r).length
    if count == 7 then d &&& rowBits r false
    else if count + remaining == 7 then d &&& rowBits r true else d) (2^256-1)

def extra (t : Tag) (b : ℕ) := wt t.1 + wt b - (if t.2 then 7 else 8)

def possible (t : Tag) (r : ℕ) : ℕ :=
  if t.2 then memo 4 (fun w => bits (fun b => w + wt b == 7)) (wt t.1)
  else memo 4 (fun w => memo 4 (fun n =>
    bits (fun b => decide (8 ≤ w + wt b) && decide (w + wt b ≤ 8 + n))) r) (wt t.1)

def same (b r : ℕ) := b.testBit r == b.testBit (r+1)

def ascending (u : List Item) (b : ℕ) : Prop :=
  ∀ r ∈ List.range 7, (∀ t ∈ u, same t.2 r = true) →
    b.testBit (r+1) = true → b.testBit r = true

def ties (u : List Item) : ℕ :=
  (List.range 7).foldr (fun r d => if u.all (fun i => same i.2 r) then
    d &&& memo 3 (fun j => bits (fun b => !(b.testBit (j+1)) || b.testBit j)) r else d) (2^256-1)

def hits (b : ℕ) := memo 8 (fun a => bits fun c => a &&& c != 0) b
def equalCost (b z : ℕ) := memo 8 (fun a => memo 4 (fun u => bits fun c => u + wt (a &&& c) == 3) z) b

def restrict (u : List Item) (i : Item) (r mask : ℕ) (v : Item) : Item :=
  let p := i.1.1 &&& v.1.1
  let d := mask &&& v.2 &&& possible v.1 r
  let d := if i.1.2 && v.1.2 then d &&& equalCost i.2 (wt p) else d
  (v.1, u.foldr (fun j m => if j.1.1 &&& p == 0 then m &&& hits (j.2 &&& i.2) else m) d)

def dead : ℕ → List Item → ℕ → List Item → Bool
  | 0, _, _, _ => false
  | _+1, _, _, [] => false
  | fuel+1, u, r, (t,d)::vs =>
    (choices 256 (d &&& ties u)).all fun b =>
      let i := (t,b)
      let rem := r - extra t b
      let rs := vs.map (restrict u i rem (room (i::u) vs.length))
      rs.any (fun v => v.2 == 0) || dead fuel (i::u) rem rs

def budget (path : List Tag) := 7 - (path.filter (fun t => !t.2)).length

def blocked (path : List Tag) : Bool :=
  let r := budget path
  dead 13 [] r (path.map (fun t => (t,possible t r)))

end C1584.Scan
