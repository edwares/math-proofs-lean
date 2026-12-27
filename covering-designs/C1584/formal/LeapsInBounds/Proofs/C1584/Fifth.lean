module
public import LeapsInBounds.Proofs.C1584.Select
public import LeapsInBounds.Proofs.C1584.Realize
public import LeapsInBounds.Proofs.C1584.Exclude0
public import LeapsInBounds.Proofs.C1584.Exclude1
public import LeapsInBounds.Proofs.C1584.Exclude2
public import LeapsInBounds.Proofs.C1584.Exclude3
public import LeapsInBounds.Proofs.C1584.Exclude4
public import LeapsInBounds.Proofs.C1584.Exclude5
public import LeapsInBounds.Proofs.C1584.Exclude6
public import LeapsInBounds.Proofs.C1584.Exclude7
public import LeapsInBounds.Proofs.C1584.Exclude8
public import LeapsInBounds.Proofs.C1584.Exclude9
public import LeapsInBounds.Proofs.C1584.Exclude10
public import LeapsInBounds.Proofs.C1584.Exclude11
public import LeapsInBounds.Proofs.C1584.Exclude12
public import LeapsInBounds.Proofs.C1584.Exclude13
public import LeapsInBounds.Proofs.C1584.Exclude14
public import LeapsInBounds.Proofs.C1584.Exclude15
public import LeapsInBounds.Proofs.C1584.Exclude16

/-! Class five in the supplement has no extension even to one point link.
Indices in Lean start at zero. -/
@[expose] public section
namespace C1584.Scan
open Finset Matrix Packed LeapsInBounds.CoveringDesign
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

theorem excluded : ∀ p ∈ plans, blocked p = true := by
  apply List.all_eq_true.mp
  simp only [plans,List.all_cons,List.all_nil,Bool.and_self,
    exclude0,exclude1,exclude2,exclude3,exclude4,
    exclude5,exclude6,exclude7,exclude8,exclude9,
    exclude10,exclude11,exclude12,exclude13,exclude14,
    exclude15,exclude16,exclude17,exclude18,exclude19,
    exclude20,exclude21,exclude22,exclude23,exclude24,
    exclude25,exclude26,exclude27,exclude28,exclude29,
    exclude30,exclude31,exclude32,exclude33,exclude34,
    exclude35,exclude36,exclude37,exclude38,exclude39,
    exclude40,exclude41,exclude42,exclude43,exclude44 ]

theorem noFifth {x y X r} (h : Side x y X r)
    (table : (field x y).val.map (column r) = ↑(cols 4)) : False := by
  obtain ⟨s,p,g,hp,eq⟩ := normalized h table
  exact Bool.noConfusion ((excluded p hp).symm.trans (realize g eq))

theorem impossible {x y X Y r} (p : PairCase 4 x y X Y r) : False :=
  noFifth ⟨p.left,p.diff,p.inj,p.image.trans p.first.symm⟩ p.table

theorem classFive : ClassGap 4 := fun _ _ _ _ _ p => False.elim (impossible p)

theorem lower_of_five (gap : ∀ k : Fin 6, k ≠ 4 → ClassGap k) : LowerBound 15 8 4 30 := by
  apply lower30_of_six
  intro k
  by_cases b : k = 4
  · exact b.symm ▸ classFive
  · exact gap k b

theorem lower_of_checks (pass : ∀ k : Fin 6, k ≠ 4 → Matrix.check k) :
    LowerBound 15 8 4 30 := by
  intro B h
  by_contra! small
  have size : B.card = 29 := by have := lower29 B h; omega
  obtain ⟨k,x,y,X,Y,r,p,le,_⟩ := remaining h size
  have ne : k ≠ 4 := by rintro rfl; exact impossible p
  obtain ⟨s,hs⟩ := chooseRows p.left (show degree X y = 7 by rw [degree,p.first,p.count])
  obtain ⟨u,hu⟩ := chooseRows p.right (show degree Y x = 7 by rw [degree,p.second,p.count])
  have e : Encoding k x y X Y r s u := ⟨p,hs,hu⟩
  have bad := (pass k ne _ (encValid e)).trans ((scoreLe e).trans le)
  omega

end C1584.Scan
