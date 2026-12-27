import LeapsInBounds.Proofs.Geo.Pruned

/-! All 256 candidate columns are evaluated in parallel. Each dimension
contributes one bit-plane to the count and toggles the parity plane. -/
namespace C1584.Geo.Search.Fast
open Scan
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def full : Nat := 2^256-1
def plane (n : Nat) := (full / (2^(2^n)+1)) <<< (2^n)
def cnt (c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cnt c n + (c.testBit n).toNat

def level (b : Nat) : Nat → Nat → Nat
  | 0, k => if k == 0 then full else 0
  | n+1, k =>
    let v := level b n k
    if b.testBit n then
      (v &&& (full ^^^ plane n)) |||
      (if k == 0 then 0 else level b n (k-1) &&& plane n)
    else v

def parity (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let v := parity b n
    if b.testBit n then v ^^^ plane n else v

def hits (b : Nat) := memo 8 (fun a => full ^^^ level a 8 0) b
def equalCost (b z : Nat) := memo 8 (fun a =>
  memo 4 (fun u => if u ≤ 3 then level a 8 (3-u) else 0) z) b
def oddBits (b z : Nat) := memo 8 (fun a =>
  memo 1 (fun t => if t == 0 then parity a 8 else full ^^^ parity a 8) (z%2)) b

private lemma fullBit (x : Nat) : full.testBit x = decide (x < 256) :=
  Nat.testBit_two_pow_sub_one ..
private lemma planes : ∀ i ∈ List.range 8, plane i = bits (fun b => b.testBit i) :=
  by decide +kernel

private lemma planeBit {n : Nat} (hn : n < 8) (x : Nat) :
    (plane n).testBit x = (decide (x < 256) && x.testBit n) := by
  rw [planes n (List.mem_range.mpr hn)]
  apply Bool.eq_iff_iff.mpr
  rw [bitsBit,Bool.and_eq_true,decide_eq_true_eq]

private lemma levels (b x : Nat) {n : Nat} (hn : n ≤ 8) (k : Nat) :
    (level b n k).testBit x = true ↔ x < 256 ∧ cnt (b &&& x) n = k := by
  induction n generalizing k with
  | zero =>
    rw [level,cnt]
    cases k <;> simp [fullBit]
  | succ n ih =>
    have h : n < 8 := by omega
    specialize ih h.le
    rw [level,cnt,Nat.testBit_and]
    cases hb : b.testBit n
    · simp [ih]
    · simp only [ite_true]
      cases hx : x.testBit n <;> cases k <;>
        simp [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,fullBit,planeBit h,
          hx,ih,Bool.and_eq_true] <;> omega

private lemma odds (b x : Nat) {n : Nat} (hn : n ≤ 8) :
    (parity b n).testBit x = true ↔ x < 256 ∧ cnt (b &&& x) n % 2 = 1 := by
  induction n with
  | zero => simp [cnt,parity]
  | succ n ih =>
    have h : n < 8 := by omega
    specialize ih h.le
    rw [parity,cnt,Nat.testBit_and]
    cases hb : b.testBit n
    · simp [ih]
    · simp only [ite_true,Nat.testBit_xor,planeBit h]
      cases hx : x.testBit n <;> by_cases p : x < 256 <;>
        cases e : (parity b n).testBit x <;> simp [e,p] at ih ⊢ <;> omega

private lemma counts : ∀ x ∈ List.range 256, cnt x 8 = wt x ∧ (wt x = 0 ↔ x = 0) :=
  by decide +kernel

private lemma memoCongr (n : Nat) {f g : Nat → Nat} (h : ∀ x, x < 2^n → f x = g x) :
    memo n f = memo n g := by
  induction n generalizing f g with
  | zero =>
    funext b
    rw [memo,memo,h 0 (by decide)]
  | succ n ih =>
    funext b
    rw [memo,memo]
    split
    · exact congrFun (ih fun x hx => h x (by rw [Nat.pow_succ]; omega)) _
    · apply congrFun
      apply ih
      intro x hx
      exact h _ (by rw [Nat.pow_succ]; omega)

private lemma hitsEq : hits = Scan.hits := by
  unfold hits Scan.hits
  apply memoCongr
  intro b hb
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_xor,fullBit,bitsBit]
  have h := levels b x (Nat.le_refl 8) 0
  obtain ⟨h₁,h₂⟩ := counts (b &&& x) (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left hb))
  rw [h₁,h₂] at h
  by_cases p : x < 256 <;> cases e : (level b 8 0).testBit x <;> simp [p,e] at h ⊢ <;> tauto

private lemma eqEq : equalCost = Scan.equalCost := by
  funext b z
  unfold equalCost Scan.equalCost
  apply congrFun
  apply memoCongr
  intro a ha
  apply congrFun
  apply memoCongr
  intro t ht
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  obtain ⟨h,_⟩ := counts (a &&& x) (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left ha))
  rw [bitsBit,beq_iff_eq]
  split
  · rw [levels _ _ (Nat.le_refl 8),h]
    omega
  · constructor
    · intro v
      simp at v
    · rintro ⟨_,v⟩
      omega

private lemma oddEq : oddBits = Scan.oddBits := by
  funext b z
  unfold oddBits Scan.oddBits
  apply congrFun
  apply memoCongr
  intro a ha
  apply congrFun
  apply memoCongr
  intro t ht
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  have p := odds a x (Nat.le_refl 8)
  obtain ⟨h,_⟩ := counts (a &&& x) (List.mem_range.mpr (Nat.lt_of_le_of_lt Nat.and_le_left ha))
  rw [h] at p
  simp only [bitsBit,beq_iff_eq]
  have h01 : t = 0 ∨ t = 1 := by omega
  rcases h01 with rfl|rfl
  · simpa using p
  · simp only [show ¬ (1:Nat) = 0 by decide,ite_false,Nat.testBit_xor,fullBit]
    by_cases v : x < 256 <;> cases e : (parity a 8).testBit x <;> simp [e,v] at p ⊢ <;> omega
def restrict (u : List Item) (i : Item) (r mask : ℕ) (v : Item) : Item :=
  let p := i.1.1 &&& v.1.1
  let d := mask &&& v.2 &&& possible v.1 r
  let d := if i.1.2 && v.1.2 then d &&& equalCost i.2 (wt p) else d
  (v.1, u.foldr (fun j m => if j.1.1 &&& p == 0 then m &&& hits (j.2 &&& i.2) else m) d)

def ruleMask (i j : Item) (a : ℕ) :=
  let eq := equalCost i.2 (wt (i.1.1 &&& a)) ||| equalCost j.2 (wt (j.1.1 &&& a))
  ((2^256 - 1) ^^^ eq) ||| oddBits (i.2 &&& j.2) (wt (i.1.1 &&& j.1.1 &&& a))

def traceMask (u : List Item) (i : Item) (a : ℕ) :=
  if i.1.2 then u.foldr (fun j v =>
    if j.1.2 && pairSize i j == 3 then v &&& ruleMask i j a else v) (2^256-1)
  else 2^256-1

def narrow (u : List Item) (i : Item) (r m : Nat) (v : Item) : Item :=
  let w := restrict u i r m v
  (w.1,w.2 &&& traceMask u i w.1.1)

def check (done : List Item → Bool) : Nat → List Item → Nat → List Item → Bool
  | 0, u, _, _ => done u.reverse
  | _+1, u, _, [] => done u.reverse
  | fuel+1, u, r, (t,d)::vs =>
    (choices 256 (d &&& ties u)).all fun b =>
      let i := (t,b)
      let rem := r - extra t b
      let rs := vs.map (narrow u i rem (room (i::u) vs.length))
      rs.any (fun v => v.2 == 0) || check done fuel (i::u) rem rs

def test (done : List Item → Bool) (ts : List Tag) :=
  let r := budget ts
  check done 13 [] r (ts.map fun t => (t,possible t r))

def pass (ts : List Tag) :=
  let o := order ts
  test (leaf o) (o.map fun j => ts[j]?.getD (0,false))


private theorem narrowEq : narrow = Pruned.narrow := by
  unfold narrow restrict traceMask ruleMask
  rw [hitsEq,eqEq,oddEq]
  rfl

theorem checkEq (done : List Item → Bool) (n : Nat) : check done n = Pruned.check done n := by
  induction n with
  | zero => funext u r d; rfl
  | succ n ih =>
    funext u r d
    cases d with
    | nil => rfl
    | cons t ts =>
      obtain ⟨_,_⟩ := t
      rw [check,Pruned.check,narrowEq,ih]

theorem testEq : test = Pruned.test := by
  unfold test Pruned.test
  simp only [checkEq]

theorem passEq : pass = Pruned.pass := by
  unfold pass
  rw [testEq]
  rfl

#print axioms testEq
#print axioms passEq
end C1584.Geo.Search.Fast
