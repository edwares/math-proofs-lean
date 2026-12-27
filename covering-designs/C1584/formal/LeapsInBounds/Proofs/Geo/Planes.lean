import LeapsInBounds.Proofs.Geo.LinkBounds
import Mathlib.Data.Finset.Fold
open Finset
open scoped symmDiff

namespace C1584.LowCode

/-- Encode a binary vector by the subset of basis elements with coefficient one. -/
def combine (S : Finset Word) : Word := S.fold (· ∆ ·) ∅ id
def code (B : Finset Word) : Finset Word := B.powerset.image combine

variable {L B S T : Finset Word} {v w : Word}

lemma combine_empty : combine ∅ = ∅ := rfl
lemma combine_insert (h : v ∉ S) : combine (insert v S) = v ∆ combine S := by
  simp only [combine, fold_insert h,id]

lemma mem_code : w ∈ code B ↔ ∃ S ⊆ B, combine S = w := by
  simp [code]

lemma code_zero (B : Finset Word) : ∅ ∈ code B :=
  mem_code.mpr ⟨∅,empty_subset _,combine_empty⟩

lemma code_empty : code ∅ = {∅} := by
  simp [code,combine_empty]

lemma basis_mem (hv : v ∈ B) : v ∈ code B := by
  refine mem_code.mpr ⟨{v},singleton_subset_iff.mpr hv,?_⟩
  change v ∆ (⊥ : Word) = v
  rw [symmDiff_bot]

lemma code_insert (hv : v ∉ B) :
    code (insert v B) = code B ∪ (code B).image (v ∆ ·) := by
  unfold code
  rw [powerset_insert,image_union,image_image,image_image]
  apply congrArg (fun X : Finset Word => B.powerset.image combine ∪ X)
  apply image_congr
  intro S hS
  exact combine_insert (notMem_of_mem_powerset_of_notMem hS hv)

lemma code_add (hv : v ∈ code B) (hw : w ∈ code B) : v ∆ w ∈ code B := by
  induction B using Finset.induction_on generalizing v w with
  | empty =>
    rw [code_empty,mem_singleton] at hv hw
    simp [hv,hw,code_empty]
  | @insert a B ha ih =>
    rw [code_insert ha] at hv hw ⊢
    rcases mem_union.mp hv with hv|hv <;> rcases mem_union.mp hw with hw|hw
    · exact mem_union_left _ (ih hv hw)
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
      exact mem_union_right _ (mem_image.mpr
        ⟨v ∆ t,ih hv ht,(symmDiff_left_comm v a t).symm⟩)
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
      exact mem_union_right _ (mem_image.mpr
        ⟨s ∆ w,ih hs hw,(symmDiff_assoc a s w).symm⟩)
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
      rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, bot_symmDiff]
      exact mem_union_left _ (ih hs ht)

lemma code_extend (hv : v ∉ code B) :
    (code (insert v B)).card = (code B).card * 2 := by
  have hn : v ∉ B := fun e => hv (basis_mem e)
  have hd : Disjoint (code B) ((code B).image (v ∆ ·)) := by
    rw [disjoint_left]
    intro _ hu he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have h := code_add hu hx
    rw [symmDiff_symmDiff_cancel_right] at h
    exact hv h
  rw [code_insert hn,card_union_of_disjoint hd,
    card_image_of_injective _ (symmDiff_right_injective _),Nat.mul_two]

/-- Extend an independent set until it spans. The number of missing words
    decreases strictly each time. -/
lemma extend (L : Finset Word) (fuel : ℕ)
    (hsub : code B ⊆ span L) (hcard : (code B).card = 2 ^ B.card)
    (enough : (span L).card ≤ (code B).card + fuel) :
    ∃ A, code A = span L ∧ (span L).card = 2 ^ A.card := by
  induction fuel generalizing B with
  | zero =>
    have he := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨B,he,he ▸ hcard⟩
  | succ fuel ih =>
    by_cases hs : span L ⊆ code B
    · have he := Subset.antisymm hsub hs
      exact ⟨B,he,he ▸ hcard⟩
    obtain ⟨v,hv,hn⟩ := not_subset.mp hs
    have hn' : v ∉ B := fun e => hn (basis_mem e)
    refine ih (B := insert v B) ?_ ?_ ?_
    · rw [code_insert hn']
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact hsub hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      exact add_mem hv (hsub hw)
    · rw [code_extend hn,hcard,card_insert_of_notMem hn',Nat.pow_succ]
    · have hp := card_pos.mpr (show (code B).Nonempty from ⟨∅,code_zero B⟩)
      rw [code_extend hn]
      omega

lemma basis (L : Finset Word) : ∃ B, code B = span L ∧ (span L).card = 2 ^ B.card := by
  apply extend L (span L).card (B := ∅)
  · rw [code_empty]
    exact singleton_subset_iff.mpr (zero_mem _)
  · simp [code_empty]
  · omega

/-- Binary coordinates indexed by B, hence represented as subsets of B. -/
def label (B : Finset Word) (i : Coord) := B.filter fun w => i ∈ liftWord w

lemma label_none (B : Finset Word) : label B none = ∅ := by
  simp [label,liftWord]

lemma evaluation (i : Coord) (hs : S ⊆ B) :
    i ∈ liftWord (combine S) ↔ (S ∩ label B i).card % 2 = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [combine_empty,liftWord]
  | @insert v S hn ih =>
    have hv := hs (mem_insert_self v S)
    have hs' : S ⊆ B := fun w hw => hs (mem_insert_of_mem hw)
    rw [combine_insert hn, lift_add, mem_symmDiff,ih hs']
    by_cases hi : i ∈ liftWord v
    · have e : (insert v S) ∩ label B i = insert v (S ∩ label B i) := by
        ext x
        by_cases he : x = v
        · simp [he,label,hv,hi]
        · simp [he]
      have nv : v ∉ S ∩ label B i := fun h => hn (mem_inter.mp h).1
      rw [e,card_insert_of_notMem nv]
      simp [hi]
      omega
    · have e : (insert v S) ∩ label B i = S ∩ label B i := by
        ext x
        by_cases he : x = v
        · simp [he,label,hi]
        · simp [he]
      simp [e,hi]

lemma fiber_label (hB : code B = span L) (i : Coord) :
    fiber L i = rows.filter fun j => label B j = label B i := by
  ext j
  rw [fiber_iff,mem_filter,and_iff_right (row_mem j)]
  constructor
  · intro h
    ext w
    rw [label,label,mem_filter,mem_filter]
    by_cases hw : w ∈ B
    · have hmem := basis_mem hw
      rw [hB] at hmem
      simp [hw,h w hmem]
    · simp [hw]
  · intro e w hw
    rw [← hB] at hw
    obtain ⟨S,hS,rfl⟩ := mem_code.mp hw
    rw [evaluation i hS,evaluation j hS,e]

/-- Every binary vector occurs among the augmented rows. -/
lemma all_labels (hB : code B = span L) (hdim : (span L).card = 2 ^ B.card)
    {d : ℕ} (hd : 0 < d) (hsize : (span L).card * d = 16)
    (hf : ∀ i, (fiber L i).card = d) :
    ∀ S ⊆ B, (rows.filter fun i => label B i = S).card = d := by
  let M := rows.image (label B)
  have hit : ∀ S ∈ M, (rows.filter fun i => label B i = S).card = d := by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    rw [← fiber_label hB,hf]
  have eq : M.card * d = 16 := by
    calc
      _ = ∑ _ ∈ M, d := by rw [sum_const, Nat.nsmul_eq_mul]
      _ = ∑ S ∈ M, ∑ i ∈ rows, if label B i = S then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro S hS
        rw [← sum_filter,sum_const,Nat.nsmul_eq_mul, Nat.mul_one,hit S hS]
      _ = ∑ _ ∈ rows, (1:ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        have hi' : label B i ∈ M := mem_image_of_mem _ hi
        simp [hi']
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul, Nat.mul_one,rows_card]
  have sub : M ⊆ B.powerset := by
    intro S hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (filter_subset _ _)
  have card : M.card = B.powerset.card := by
    rw [card_powerset,← hdim]
    exact Nat.mul_right_cancel hd (eq.trans hsize.symm)
  have full := eq_of_subset_of_card_le sub card.ge
  intro S hs
  exact hit S (full.symm ▸ mem_powerset.mpr hs)

/-- The actual labels count only the fifteen genuine coordinates. -/
def frequency (B S : Finset Word) : ℕ :=
  (univ.filter fun i : Row => label B (some i) = S).card

lemma frequency_eq (B S : Finset Word) :
    frequency B S + (if S = ∅ then 1 else 0) =
    (rows.filter fun i => label B i = S).card := by
  rw [rows, filter_insert, label_none, filter_image]
  have hn : none ∉ (univ.filter fun i : Row => label B (some i) = S).image some := by simp
  by_cases he : S = ∅
  · rw [ite_eq_left he,ite_eq_left he.symm,card_insert_of_notMem hn,
        card_image_of_injective _ some_inj]
    rfl
  · rw [ite_eq_right he,ite_eq_right (Ne.symm he),card_image_of_injective _ some_inj]
    rfl

/-- Orthogonality over the binary field in support notation. -/
def plane (B S : Finset Word) : Word :=
  univ.filter fun r => (S ∩ label B (some r)).card % 2 = 0

lemma plane_eq (hs : S ⊆ B) : plane B S = (combine S)ᶜ := by
  ext r
  have he := evaluation (some r) hs
  simp only [liftWord,mem_image,Option.some.injEq,exists_eq_right] at he
  rw [plane, mem_filter, and_iff_right (mem_univ r), mem_compl, he]
  omega

lemma normal (h : Low L) (hB : code B = span L) (hdim : (span L).card = 2 ^ B.card)
    (hv : v ∈ L) : ∃! S, S ⊆ B ∧ S ≠ ∅ ∧ v = plane B S := by
  have inj : Set.InjOn combine B.powerset := by
    rw [← card_image_iff,card_powerset,← hdim,← hB]
    rfl
  have hw := comp_mem hv
  rw [← hB] at hw
  obtain ⟨S,hs,he⟩ := mem_code.mp hw
  have ne : S ≠ ∅ := by
    intro e
    have ht := h.one hv
    rw [← he,e,combine_empty,card_empty] at ht
    contradiction
  refine ⟨S,⟨hs,ne,?_⟩,?_⟩
  · rw [plane_eq hs,he,compl_compl]
  · rintro T ⟨ht,_,e⟩
    rw [plane_eq ht] at e
    apply inj (mem_powerset.mpr ht) (mem_powerset.mpr hs)
    rw [he,e,compl_compl]

/-- Plane coordinates for every low point, with no assumption on the
    existence of a binary basis. Normals and row labels are subsets
    of the same independent set B. Their dot product is intersection
    size modulo two. In rank four the labels are all nonzero vectors
    exactly once; in rank three zero occurs once and others twice. -/
theorem Marked.planes {C : Point → Word} (h : Marked C) :
    ∃ B : Finset Word,
      code B = span ((low C).image C) ∧
      (∀ p ∈ low C, ∃! S, S ⊆ B ∧ S ≠ ∅ ∧ C p = plane B S) ∧
      ((B.card = 3 ∧ (low C).card = 7 ∧
         ∀ S ⊆ B, frequency B S = if S = ∅ then 1 else 2) ∨
       (B.card = 4 ∧ 7 ≤ (low C).card ∧ (low C).card ≤ 11 ∧
         ∀ S ⊆ B, frequency B S = if S = ∅ then 0 else 1)) := by
  obtain ⟨B,hB,hsize⟩ := basis ((low C).image C)
  refine ⟨B,hB,fun p hp => normal h.supports hB hsize (mem_image_of_mem _ hp),?_⟩
  rcases h.bounds.2 with ⟨hl,h₈,hf⟩ | ⟨hlo,hhi,h₁₆,hf⟩
  · have dim : B.card = 3 := (Nat.pow_right_inj (by decide : 1 < 2)).mp
      (hsize.symm.trans h₈)
    refine Or.inl ⟨dim,hl,?_⟩
    intro S hs
    have hh := (frequency_eq B S).trans
      (all_labels hB hsize (by decide : 0 < 2) (by rw [h₈]) hf S hs)
    by_cases hz : S = ∅ <;> simp [hz] at hh ⊢ <;> omega
  · have dim : B.card = 4 := (Nat.pow_right_inj (by decide : 1 < 2)).mp
      (hsize.symm.trans h₁₆)
    refine Or.inr ⟨dim,hlo,hhi,?_⟩
    intro S hs
    have hh := (frequency_eq B S).trans
      (all_labels hB hsize (by decide : 0 < 1) (by rw [h₁₆]) hf S hs)
    by_cases hz : S = ∅ <;> simp [hz] at hh ⊢ <;> omega

#print axioms Marked.planes
end C1584.LowCode
