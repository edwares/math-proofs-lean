import LeapsInBounds.Proofs.Geo.Trace

/-! Domain pruning after assigning a new low column i. For each previous
low j and prospective column x, either both (i,x) and (j,x) have
multiplicity different from three, or (i,j,x) has odd multiplicity. -/
namespace C1584.Scan
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def oddBits (b z : ℕ) := memo 8 (fun p => memo 1 (fun t =>
  bits (fun q => (wt (p &&& q) + t) % 2 == 1)) (z % 2)) b

def ruleMask (i j : Item) (a : ℕ) :=
  let eq := equalCost i.2 (wt (i.1.1 &&& a)) ||| equalCost j.2 (wt (j.1.1 &&& a))
  ((2^256 - 1) ^^^ eq) ||| oddBits (i.2 &&& j.2) (wt (i.1.1 &&& j.1.1 &&& a))

def traceMask (u : List Item) (i : Item) (a : ℕ) :=
  if i.1.2 then u.foldr (fun j v =>
    if j.1.2 && pairSize i j == 3 then v &&& ruleMask i j a else v) (2^256-1)
  else 2^256-1

private lemma testEqual {i x : Item} (bi : i.2 < 256) (bx : x.2 < 256) :
    (equalCost i.2 (wt (i.1.1 &&& x.1.1))).testBit x.2 = true ↔ pairSize i x = 3 := by
  have bound (n : ℕ) : wt n < 2^4 := by
    unfold wt
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [equalCost,memo_eq _ _ _ bi,memo_eq _ _ _ (bound _),bitsBit]
  simp only [bx,true_and,beq_iff_eq,pairSize]

private lemma rulePass {i j x : Item}
    (bi : i.2 < 256) (bj : j.2 < 256) (bx : x.2 < 256)
    (li : i.1.2 = true) (lj : j.1.2 = true) (p : pairSize i j = 3)
    (a : traceOK i j x) (b : traceOK j i x) : (ruleMask i j x.1.1).testBit x.2 = true := by
  rw [ruleMask,Nat.testBit_or,Bool.or_eq_true]
  by_cases h : pairSize i x = 3 ∨ pairSize j x = 3
  · right
    have odd : let n := wt (i.1.1 &&& j.1.1 &&& x.1.1) + wt (i.2 &&& j.2 &&& x.2)
               n = 1 ∨ n = 3 := by
      rcases h with hx|hx
      · exact a li p hx
      · have p' : pairSize j i = 3 := by
          rw [pairSize,Nat.and_comm j.1.1,Nat.and_comm j.2]
          exact p
        have v := b lj p' hx
        rw [Nat.and_comm j.1.1,Nat.and_comm j.2] at v
        exact v
    have small (n : ℕ) : n % 2 < 2^1 := Nat.mod_lt _ (by decide : 0 < 2)
    rw [oddBits,memo_eq _ _ _ (Nat.lt_of_le_of_lt Nat.and_le_left bi),
      memo_eq 1 _ _ (small _),bitsBit]
    exact ⟨bx,beq_iff_eq.mpr (by dsimp only at odd; omega)⟩
  · left
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true bx,Nat.testBit_or]
    have a1 := Bool.eq_false_iff.mpr (mt (testEqual bi bx).mp (not_or.mp h).1)
    have a2 := Bool.eq_false_iff.mpr (mt (testEqual bj bx).mp (not_or.mp h).2)
    rw [a1,a2]
    rfl

theorem tracePass {u : List Item} {i x : Item}
    (bi : i.2 < 256) (bx : x.2 < 256)
    (h : ∀ j ∈ u, j.2 < 256 ∧ traceOK i j x ∧ traceOK j i x) :
    (traceMask u i x.1.1).testBit x.2 = true := by
  have all : (2^256-1 : ℕ).testBit x.2 = true := by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true bx]
  unfold traceMask
  split
  · rename_i li
    induction u with
    | nil => exact all
    | cons j js ih =>
      have rest := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
      rw [List.foldr_cons]
      split
      · rename_i p
        obtain ⟨lj,eq⟩ := Bool.and_eq_true_iff.mp p
        obtain ⟨bj,a,b⟩ := h j (by simp)
        rw [Nat.testBit_and,rest,Bool.true_and]
        exact rulePass bi bj bx li lj (eq_of_beq eq) a b
      · exact rest
  · exact all

#print axioms tracePass
end C1584.Scan
