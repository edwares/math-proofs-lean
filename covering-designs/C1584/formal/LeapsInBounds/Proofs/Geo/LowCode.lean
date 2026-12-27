import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.BooleanAlgebra
open Finset
open scoped symmDiff
namespace C1584.LowCode

abbrev Row := Fin 15
abbrev Word := Finset Row

/-- The low-column data needed from the marked-link argument. -/
structure Low (L : Finset Word) : Prop where
  many : 7 ≤ L.card
  size : ∀ a ∈ L, a.card = 7
  pair : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card = 3
  triple : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c →
    (a ∩ b ∩ c).card = 1 ∨ (a ∩ b ∩ c).card = 3

/-- Binary span as iterated symmetric differences of the complements. -/
inductive Generated (L : Finset Word) : Word → Prop
  | zero : Generated L ∅
  | step {w a} : Generated L w → a ∈ L → Generated L (w ∆ aᶜ)

variable {L : Finset Word} {a b c w u : Word}

lemma xor_card (s t : Word) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h : Disjoint (s \ t) (t \ s) := by
    rw [disjoint_left]
    exact fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  rw [Finset.symmDiff_def, card_union_of_disjoint h]
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h₂
  omega

lemma xor_inter (s t r : Word) :
    (s ∆ t) ∩ r = (s ∩ r) ∆ (t ∩ r) :=
  inf_symmDiff_distrib_right _ _ _

lemma Low.one (h : Low L) (ha : a ∈ L) : aᶜ.card = 8 := by
  simp [card_compl, h.size a ha, Row]

lemma Low.two (h : Low L) (ha : a ∈ L) (hb : b ∈ L) :
    4 ∣ (aᶜ ∩ bᶜ).card := by
  by_cases e : a = b
  · subst b
    simp [h.one ha]
  rw [← compl_union, card_compl]
  have hs := card_union_add_card_inter a b
  rw [h.pair a ha b hb e, h.size a ha, h.size b hb] at hs
  change 4 ∣ Fintype.card Row - (a ∪ b).card
  rw [Fintype.card_fin]
  omega

lemma Low.three (h : Low L) (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) :
    2 ∣ (aᶜ ∩ bᶜ ∩ cᶜ).card := by
  by_cases ab : a = b
  · subst b
    rw [inter_self]
    have := h.two ha hc
    omega
  by_cases ac : a = c
  · subst c
    rw [inter_comm aᶜ bᶜ, inter_assoc, inter_self]
    have := h.two hb ha
    omega
  by_cases bc : b = c
  · subst c
    rw [inter_assoc, inter_self]
    have := h.two ha hb
    omega
  have h₁ := card_union_add_card_inter a b
  have h₂ := card_union_add_card_inter (a ∩ c) (b ∩ c)
  have h₃ := card_union_add_card_inter (a ∪ b) c
  have e : (a ∪ b) ∩ c = (a ∩ c) ∪ (b ∩ c) := by
    ext
    simp only [mem_union, mem_inter, or_and_right]
  have t : (a ∩ c) ∩ (b ∩ c) = a ∩ b ∩ c := by
    ext
    simp only [mem_inter]
    simp [and_assoc, and_comm, and_left_comm]
  rw [h.pair a ha b hb ab, h.size a ha, h.size b hb] at h₁
  rw [t, h.pair a ha c hc ac, h.pair b hb c hc bc] at h₂
  rw [e, h.size c hc] at h₃
  have := h.triple a ha b hb c hc ab ac bc
  rw [← compl_union, ← compl_union, card_compl]
  change 2 ∣ Fintype.card Row - (a ∪ b ∪ c).card
  rw [Fintype.card_fin]
  omega

/-- Divisibility is preserved by adding a complement, keeping track of
    intersections with one and two generators at the same time. -/
lemma Low.residues (h : Low L) (hw : Generated L w) :
    8 ∣ w.card ∧
    (∀ b ∈ L, 4 ∣ (w ∩ bᶜ).card) ∧
    (∀ b ∈ L, ∀ c ∈ L, 2 ∣ (w ∩ bᶜ ∩ cᶜ).card) := by
  induction hw with
  | zero => simp
  | @step x a _ ha ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · have := xor_card x aᶜ
      have two := h₁ a ha
      have one := h.one ha
      omega
    · intro b hb
      rw [xor_inter]
      have := xor_card (x ∩ bᶜ) (aᶜ ∩ bᶜ)
      have id : (x ∩ bᶜ) ∩ (aᶜ ∩ bᶜ) = x ∩ aᶜ ∩ bᶜ := by
        ext
        simp
      rw [id] at this
      have hx := h₁ b hb
      have ha' := h.two ha hb
      have ht := h₂ a ha b hb
      omega
    · intro b hb c hc
      rw [xor_inter, xor_inter]
      have := xor_card (x ∩ bᶜ ∩ cᶜ) (aᶜ ∩ bᶜ ∩ cᶜ)
      have hx := h₂ b hb c hc
      have ha' := h.three ha hb hc
      omega

theorem Low.weight (h : Low L) (hw : Generated L w) (hne : w ≠ ∅) :
    w.card = 8 := by
  have hd := (h.residues hw).1
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  have hh := card_le_univ w
  rw [Fintype.card_fin] at hh
  omega

lemma Generated.add (hw : Generated L w) (hu : Generated L u) :
    Generated L (w ∆ u) := by
  induction hu with
  | zero =>
    rw [show (∅ : Word) = ⊥ from rfl, symmDiff_bot]
    exact hw
  | step _ ha ih =>
    rw [← symmDiff_assoc]
    exact .step ih ha

noncomputable def span (L : Finset Word) : Finset Word := by
  classical
  exact univ.filter (Generated L)

@[simp] lemma mem_span : w ∈ span L ↔ Generated L w := by
  classical
  simp [span]

lemma zero_mem (L : Finset Word) : ∅ ∈ span L := mem_span.mpr .zero

lemma comp_mem (ha : a ∈ L) : aᶜ ∈ span L := by
  have := Generated.step (Generated.zero (L := L)) ha
  rw [show (∅ : Word) = ⊥ from rfl, bot_symmDiff] at this
  exact mem_span.mpr this

lemma Low.many_words (h : Low L) : L.card + 1 ≤ (span L).card := by
  have hs : insert ∅ (L.image compl) ⊆ span L := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact zero_mem _
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    exact comp_mem ha
  have he : ∅ ∉ L.image compl := by
    intro e
    obtain ⟨a,ha,hz⟩ := mem_image.mp e
    have hc := h.one ha
    rw [hz] at hc
    simp at hc
  simpa only [card_insert_of_notMem he,card_image_of_injective _ compl_injective] using
    card_le_card hs

/-- Append one zero coordinate. -/
abbrev Coord := Option Row
def rows : Finset Coord := insert none (univ.image some)
def liftWord (w : Word) : Finset Coord := w.image some

lemma some_inj : Function.Injective (@some Row) := fun _ _ e => Option.some.inj e

lemma rows_card : rows.card = 16 := by
  have hn : none ∉ (univ : Word).image some := by simp
  rw [rows, card_insert_of_notMem hn, card_image_of_injective _ some_inj, card_univ,
    Fintype.card_fin]

lemma row_mem (i : Coord) : i ∈ rows := by
  cases i <;> simp [rows]

lemma lift_add (w u : Word) : liftWord (w ∆ u) = liftWord w ∆ liftWord u :=
  image_symmDiff _ _ some_inj

def diff (i j : Coord) (w : Word) : Prop := ¬ (i ∈ liftWord w ↔ j ∈ liftWord w)
instance (i j : Coord) (w : Word) : Decidable (diff i j w) := by unfold diff; infer_instance

lemma toggle (i j : Coord) (hv : diff i j u) :
    diff i j (w ∆ u) ↔ ¬ diff i j w := by
  unfold diff at *
  rw [lift_add,mem_symmDiff,mem_symmDiff]
  by_cases hi : i ∈ liftWord u <;> by_cases hj : j ∈ liftWord u <;>
    simp [hi,hj] at hv ⊢ <;> grind

noncomputable def separating (L : Finset Word) (i j : Coord) : Finset Word :=
  (span L).filter (diff i j)

/-- Translation by a separating word switches disagreement and agreement. -/
lemma half (i j : Coord) (hn : (separating L i j).Nonempty) :
    2 * (separating L i j).card = (span L).card := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨hu,hd⟩ := mem_filter.mp hu
  have hbij : (separating L i j).card =
      ((span L).filter fun w => ¬ diff i j w).card := by
    refine card_bij' (fun w _ => w ∆ u) (fun w _ => w ∆ u) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw,hdw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_span.mpr ((mem_span.mp hw).add (mem_span.mp hu)),
        fun h => (toggle i j hd).mp h hdw⟩
    · intro w hw
      obtain ⟨hw,hdw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_span.mpr ((mem_span.mp hw).add (mem_span.mp hu)),
        (toggle i j hd).mpr hdw⟩
    · exact fun _ _ => symmDiff_symmDiff_cancel_right _ _
    · exact fun _ _ => symmDiff_symmDiff_cancel_right _ _
  rw [Nat.two_mul]
  have h := card_filter_add_card_filter_not (s := span L) (diff i j)
  rw [← hbij] at h
  exact h

/-- Rows with the same binary evaluation on the entire span. -/
noncomputable def fiber (L : Finset Word) (i : Coord) : Finset Coord :=
  rows.filter fun j => separating L i j = ∅

lemma fiber_iff (i j : Coord) :
    j ∈ fiber L i ↔ ∀ w ∈ span L, i ∈ liftWord w ↔ j ∈ liftWord w := by
  rw [fiber, mem_filter, and_iff_right (row_mem j), separating, filter_eq_empty_iff]
  simp only [diff,not_not]

lemma Low.disagreements (h : Low L) (i : Coord) (hw : w ∈ span L) :
    (rows.filter fun j => diff i j w).card = if w = ∅ then 0 else 8 := by
  by_cases hz : w = ∅
  · simp [hz,diff,liftWord]
  rw [ite_eq_right hz]
  have hc : (liftWord w).card = 8 :=
    (card_image_of_injective _ some_inj).trans (h.weight (mem_span.mp hw) hz)
  by_cases hi : i ∈ liftWord w
  · have e : (rows.filter fun j => diff i j w) = rows \ liftWord w := by
      ext
      simp [diff,hi]
    have hs : liftWord w ⊆ rows := fun j _ => row_mem j
    rw [e, card_sdiff_of_subset hs, rows_card, hc]
  · have e : (rows.filter fun j => diff i j w) = liftWord w := by
      ext j
      simp [diff,hi,row_mem]
    exact e ▸ hc

lemma Low.sum_disagreements (h : Low L) (i : Coord) :
    ∑ j ∈ rows, (separating L i j).card = ((span L).card - 1) * 8 := by
  calc
    _ = ∑ j ∈ rows, ∑ w ∈ span L, if diff i j w then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp [separating]
    _ = ∑ w ∈ span L, if w = ∅ then (0:ℕ) else 8 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w hw
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
      exact h.disagreements i hw
    _ = ∑ _ ∈ (span L).erase ∅, (8:ℕ) := by
      rw [← sum_erase_add _ _ (zero_mem L)]
      simp only [ite_true,Nat.add_zero]
      apply sum_congr rfl
      intro w hw
      exact ite_eq_right (mem_erase.mp hw).1
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem (zero_mem L)]

/-- A double count of disagreements replaces the character sum.
    Every nonzero word disagrees with a fixed coordinate at eight places.
    Every different evaluation disagrees on half the words. -/
theorem Low.multiplicity (h : Low L) (i : Coord) :
    (fiber L i).card * (span L).card = 16 := by
  have hh : ∀ j ∈ rows, 2 * (separating L i j).card +
      (if separating L i j = ∅ then (span L).card else 0) = (span L).card := by
    intro j _
    split
    · next e => simp [e]
    · next e => rw [Nat.add_zero,half i j (nonempty_iff_ne_empty.mpr e)]
  have eq := sum_congr (rfl : rows = rows) hh
  rw [sum_add_distrib, ← mul_sum, h.sum_disagreements, ← sum_filter, sum_const,
      sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, rows_card] at eq
  have hp := h.many_words
  unfold fiber
  omega

/-- The binary span has eight or sixteen words. After appending the
    zero coordinate, signatures occur in pairs or singly, respectively. -/
theorem Low.geometry (h : Low L) :
    ((span L).card = 8 ∧ ∀ i, (fiber L i).card = 2) ∨
    ((span L).card = 16 ∧ ∀ i, (fiber L i).card = 1) := by
  have lower := h.many_words
  have many := h.many
  have e := h.multiplicity none
  have le := Nat.mul_le_mul_left (fiber L none).card (show 8 ≤ (span L).card by omega)
  have alt : (fiber L none).card = 1 ∨ (fiber L none).card = 2 := by
    have ne : (fiber L none).card ≠ 0 := by
      intro z
      simp [z] at e
    omega
  rcases alt with h₁|h₂
  · rw [h₁, Nat.one_mul] at e
    refine Or.inr ⟨e,fun i => ?_⟩
    have eq := h.multiplicity i
    rw [e] at eq
    omega
  · rw [h₂] at e
    have he : (span L).card = 8 := by omega
    refine Or.inl ⟨he,fun i => ?_⟩
    have eq := h.multiplicity i
    rw [he] at eq
    omega

#print axioms Low.weight
#print axioms Low.geometry
end C1584.LowCode
