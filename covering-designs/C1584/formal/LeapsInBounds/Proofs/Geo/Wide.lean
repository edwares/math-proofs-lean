import LeapsInBounds.Proofs.Geo.Fast

/-! Row occupancy counters packed as eight hexadecimal digits, using
the original code for lists too long to exclude overflow. -/
namespace C1584.Geo.Search.Wide
open Scan
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

def spread (b : Nat) :=
  let x := (b ||| (b <<< 12)) &&& 0x000f000f
  let y := (x ||| (x <<< 6)) &&& 0x03030303
  (y ||| (y <<< 3)) &&& 0x11111111

def digits : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + 16 * digits n (fun i => f (i+1))

private lemma read (f : Nat → Nat) (h : ∀ i, f i < 16) {n i : Nat} (hi : i < n) :
    digits n f / 16^i % 16 = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [digits]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0)]
    | succ i =>
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < 16),
          Nat.div_eq_of_lt (h 0),Nat.zero_add]
      exact ih (fun j => f (j+1)) (fun j => h _) (by omega : i < n)

private lemma spreadEq (b : Nat) :
    spread (b%256) = digits 8 (fun i => (b.testBit i).toNat) := by
  have eq : ∀ z ∈ List.range 256, spread z = digits 8 (fun i => (z.testBit i).toNat) :=
    by decide +kernel
  rw [eq (b%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 256)))]
  have bit (i : Nat) (h : i < 8) : (b%256).testBit i = b.testBit i := by
    rw [show 256 = (2:Nat)^8 from rfl,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
  simp [digits,bit _ (by decide : 0 < 8),bit _ (by decide : 1 < 8),bit _ (by decide : 2 < 8),
    bit _ (by decide : 3 < 8),bit _ (by decide : 4 < 8),bit _ (by decide : 5 < 8),
    bit _ (by decide : 6 < 8),bit _ (by decide : 7 < 8)]

private lemma plus (n : Nat) (f g : Nat → Nat) :
    digits n f + digits n g = digits n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [digits,digits,digits,← ih]
    omega

def tally (u : List Item) := u.foldr (fun i a => spread (i.2 % 256) + a) 0

private lemma tallyEq (u : List Item) :
    tally u = digits 8 (fun j => (u.filter fun i => i.2.testBit j).length) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change spread (i.2%256) + tally u = _
    rw [ih,spreadEq,plus]
    congr 1
    funext j
    cases h : i.2.testBit j <;> simp [h,Nat.add_comm]

def row (r : Nat) (b : Bool) := if b then Fast.plane r else Fast.full ^^^ Fast.plane r

def room (u : List Item) (r : Nat) :=
  if u.length < 16 then
    let v := tally u
    (List.range 8).foldr (fun i d =>
      let c := v / 16^i % 16
      if c == 7 then d &&& row i false
      else if c+r == 7 then d &&& row i true else d) Fast.full
  else Scan.room u r

theorem roomEq : room = Scan.room := by
  have rowEq : ∀ i ∈ List.range 8, ∀ b, row i b = Scan.rowBits i b := by decide +kernel
  funext u r
  unfold room
  split
  · rename_i h
    unfold Scan.room
    rw [tallyEq]
    have bound (j : Nat) : (u.filter fun i => i.2.testBit j).length < 16 :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) h
    generalize he : List.range 8 = a
    have sub : ∀ i ∈ a, i ∈ List.range 8 := he ▸ fun _ m => m
    clear he
    induction a with
    | nil => rfl
    | cons i a ih =>
      have p := sub i (by simp)
      simp only [List.foldr_cons,read _ bound (List.mem_range.mp p),rowEq i p]
      rw [ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))]
  · rfl


def differences (u : List Item) :=
  u.foldr (fun i v => v ||| (i.2 ^^^ (i.2 >>> 1))) 0

private lemma diff (u : List Item) (j : Nat) :
    (differences u).testBit j = !(u.all fun i => same i.2 j) := by
  induction u with
  | nil => simp [differences]
  | cons i u ih =>
    change (differences u ||| (i.2 ^^^ (i.2 >>> 1))).testBit j = _
    rw [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight,ih,List.all_cons]
    rw [show same i.2 j = (i.2.testBit j == i.2.testBit (j+1)) from rfl,Nat.add_comm 1 j]
    cases i.2.testBit j <;> cases i.2.testBit (j+1) <;> cases u.all (fun x => same x.2 j) <;> rfl

def permit (i : Nat) := Fast.plane i ||| (Fast.full ^^^ Fast.plane (i+1))
def ties (u : List Item) :=
  let v := differences u
  (List.range 7).foldr (fun j d => if v.testBit j then d else d &&& permit j) Fast.full

theorem tiesEq : ties = Scan.ties := by
  have eq : ∀ i ∈ List.range 7, permit i =
      memo 3 (fun j => bits (fun b => !(b.testBit (j+1)) || b.testBit j)) i := by decide +kernel
  funext u
  unfold ties Scan.ties
  generalize he : List.range 7 = a
  have sub : ∀ i ∈ a, i ∈ List.range 7 := by rw [he]; simp
  clear he
  induction a with
  | nil => rfl
  | cons i a ih =>
    have p := sub i (by simp)
    simp only [List.foldr_cons,diff u i,eq i p]
    rw [ih (fun j hj => sub j (List.mem_cons_of_mem _ hj))]
    cases u.all (fun x => same x.2 i) <;> rfl
def check (done : List Item → Bool) : Nat → List Item → Nat → List Item → Bool
  | 0, u, _, _ => done u.reverse
  | _+1, u, _, [] => done u.reverse
  | fuel+1, u, r, (t,d)::vs =>
    (choices 256 (d &&& ties u)).all fun b =>
      let i := (t,b)
      let rem := r - extra t b
      let rs := vs.map (Fast.narrow u i rem (room (i::u) vs.length))
      rs.any (fun v => v.2 == 0) || check done fuel (i::u) rem rs

def test (done : List Item → Bool) (ts : List Tag) :=
  let r := budget ts
  check done 13 [] r (ts.map fun t => (t,possible t r))

def pass (ts : List Tag) :=
  let o := order ts
  test (leaf o) (o.map fun j => ts[j]?.getD (0,false))


theorem checkEq (done : List Item → Bool) (n : Nat) : check done n = Fast.check done n := by
  induction n with
  | zero => funext u r d; rfl
  | succ n ih =>
    funext u r d
    cases d with
    | nil => rfl
    | cons t ts =>
      obtain ⟨_,_⟩ := t
      rw [check,Fast.check,roomEq,tiesEq,ih]

theorem testEq : test = Fast.test := by
  unfold test Fast.test
  simp only [checkEq]

theorem passEq : pass = Fast.pass := by
  unfold pass
  rw [testEq]
  rfl

#print axioms testEq
#print axioms passEq
end C1584.Geo.Search.Wide
