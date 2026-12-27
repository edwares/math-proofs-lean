import LeapsInBounds.Proofs.Geo.SideSearch
import LeapsInBounds.Proofs.C1584.Eliminate

/-! Adapted from Kernel 03 EnumerationSound.lean. A successful traversal
proves its leaf predicate for any actual assignment in the prescribed order. -/
namespace C1584.Geo.Search
open Scan
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem complete {done : List Item → Bool} (n : Nat) {u xs ds : List Item}
    (h : Legal u xs) (sm : supply xs < 16) (a : List.Forall₂ allows xs ds)
    (len : xs.length ≤ n) (pass : check done n u (supply xs) ds = true) :
    done (u.reverse ++ xs) = true := by
  induction n generalizing u xs ds with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs; simpa [check] using pass
  | succ n ih =>
    cases a with
    | nil => simpa [check] using pass
    | @cons i d xs ds matchHead matchTail =>
      obtain ⟨t,mask⟩ := d
      have tt : i.1 = t := matchHead.1
      subst t
      have bi := (h.ht i (by simp)).1
      have ord := (show Scan.ascending u i.2 ∧ Scan.ordered (i::u) xs from h.order).1
      have remain : Scan.supply (i::xs) = Scan.extra i.1 i.2 + Scan.supply xs := by
        simp [Scan.supply]
      have small : Scan.supply xs < 16 := by omega
      have next := Scan.advance h
      have valid : List.Forall₂ Scan.allows xs
          (ds.map (Scan.restrict u i (Scan.supply xs) (Scan.room (i::u) ds.length))) := by
        rw [← matchTail.length_eq,List.forall₂_map_right_iff]
        apply Scan.strengthen matchTail
        intro x hx d hd
        obtain ⟨t,v⟩ := d
        have eq : x.1 = t := hd.1
        subst t
        refine ⟨rfl,Scan.preserve next.balance hx (next.ht _ hx) ((List.pairwise_cons.mp h.pair).1 x hx)
          ?_ bi small _ hd.2⟩
        intro j hj
        exact h.cover _ (List.mem_append_left _ hj) _ (List.mem_append_right _ (by simp))
          _ (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have take : i.2 ∈ Scan.choices 256 (mask &&& Scan.ties u) := by
        have bit : mask.testBit i.2 = true := matchHead.2
        have lim : Scan.ties u < 2^256 := by
          unfold Scan.ties
          generalize List.range 7 = ns
          induction ns with
          | nil => exact (show 2^256-1 < (2:ℕ)^256 by decide)
          | cons k ks hk =>
            rw [List.foldr_cons]
            split
            · exact Nat.lt_of_le_of_lt Nat.and_le_left hk
            · exact hk
        apply Scan.choicesMem _ (Nat.lt_of_le_of_lt Nat.and_le_right lim)
        simp only [Nat.testBit_and,bit,Scan.tiesAllowed bi ord,Bool.and_self]
      have eq : Scan.supply (i::xs) - extra i.1 i.2 = Scan.supply xs := by
        omega
      rw [check] at pass
      have nextPass := List.all_eq_true.mp pass _ take
      have pair : (i.1,i.2) = i := rfl
      simp only [eq,pair,Scan.noEmpty valid,Bool.false_or] at nextPass
      simpa using ih next small valid (by simpa using len) nextPass

theorem initial {done : List Item → Bool} {xs : List Item} (h : Legal [] xs)
    (len : xs.length = 13) (eq : budget (xs.map Prod.fst) = supply xs)
    (ok : test done (xs.map Prod.fst) = true) : done xs = true := by
  have sm : Scan.supply xs < 16 := by rw [← eq,budget]; omega
  unfold test at ok
  rw [eq] at ok
  apply complete (u := []) 13 h sm _ len.le ok
  rw [List.map_map,List.forall₂_map_right_iff]
  have refl : List.Forall₂ Eq xs xs := by
    clear h eq sm len ok
    induction xs with
    | nil => exact .nil
    | cons i is ih => exact .cons rfl ih
  apply Scan.strengthen refl
  intro i hi j e
  subst j
  exact ⟨rfl,Scan.available (h.ht _ hi) (Scan.flexible hi) sm⟩

#print axioms initial
end C1584.Geo.Search
