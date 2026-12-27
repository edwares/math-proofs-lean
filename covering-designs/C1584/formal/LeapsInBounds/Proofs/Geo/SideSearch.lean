import LeapsInBounds.Proofs.C1584.Domain
import LeapsInBounds.Proofs.Geo.MatrixTest

/-! Extend the original column-domain search with a test at each
surviving leaf. Restore the original label order before comparing rows. -/
namespace C1584.Geo.Search
open Scan
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def labels := List.range 13
def priority (t : Tag) := if t.2 then 10 else wt t.1
def order (ts : List Tag) := labels.insertionSort fun i j =>
  priority (ts[j]?.getD (0,false)) ≤ priority (ts[i]?.getD (0,false))

def position (v : Nat) : List Nat → Nat
  | [] => 0
  | a::t => if a == v then 0 else position v t + 1

theorem position_eq (v : Nat) (l : List Nat) : position v l = l.idxOf v := by
  induction l with
  | nil => rw [position,List.idxOf_nil]
  | cons a t ih => rw [position,List.idxOf_cons,ih]

def restore (o : List Nat) (xs : List Item) (j : Fin 13) :=
  (xs[position j.val o]?.getD ((0,false),0)).2

theorem restore_eq (o : List Nat) (perm : o.Perm labels) (f : Nat → Item) :
    restore o (o.map f) = fun j => (f j.val).2 := by
  funext j
  have ho := perm.mem_iff.mpr (show j.val ∈ labels from List.mem_range.mpr j.isLt)
  simp only [restore,position_eq,List.getElem?_map,List.getElem?_idxOf ho]
  rfl

def leaf (o : List Nat) (xs : List Item) := StarTable.recognizes (restore o xs)

def check (done : List Item → Bool) : Nat → List Item → Nat → List Item → Bool
  | 0, u, _, _ => done u.reverse
  | _+1, u, _, [] => done u.reverse
  | fuel+1, u, r, (t,d)::vs =>
    (choices 256 (d &&& ties u)).all fun b =>
      let i := (t,b)
      let rem := r - extra t b
      let rs := vs.map (restrict u i rem (room (i::u) vs.length))
      rs.any (fun v => v.2 == 0) || check done fuel (i::u) rem rs

def test (done : List Item → Bool) (ts : List Tag) :=
  let r := budget ts
  check done 13 [] r (ts.map fun t => (t,possible t r))

def pass (ts : List Tag) :=
  let o := order ts
  test (leaf o) (o.map fun j => ts[j]?.getD (0,false))

end C1584.Geo.Search
