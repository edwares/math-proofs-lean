import LeapsInBounds.Proofs.Geo.OrbitCover
import LeapsInBounds.Proofs.Geo.MaskLists
import LeapsInBounds.Proofs.Geo.Canonical
import LeapsInBounds.Proofs.Geo.K6B001

namespace C1584.Geo.CheckAll.Rotation6
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def p (i : I) : I := ([0,4,3,6,5,1,2] : List I)[i.val]?.getD 0
def q (j : Fin 13) : Fin 13 := ([2,3,10,11,8,9,4,7,6,12,0,1,5] : List (Fin 13))[j.val]?.getD 0
def qi (j : Fin 13) : Fin 13 := ([10,11,0,1,6,12,8,7,4,5,2,3,9] : List (Fin 13))[j.val]?.getD 0

theorem perm : GoodPerm 5 p q qi := by decide +kernel
theorem inv : ∀ j, q (qi j) = j ∧ qi (q j) = j := by decide +kernel
theorem sym : CatalogSym catalogSix q qi := by decide +kernel

def prefixDone : List Nat := [3551,1167,3207,3213]
def todo : List Nat := [1229,1175,1223,3276,1244,3524,3459,3468,1477,3521,1055,1103,3284,1295,3476,1484,1117,1357,3397,1492,3087,3347,3536,3404,1365,3412,1372,3395,1503,1183,1231,1245,3525,1485,3215,1423,1493,1495,3484,3487,3475,3532,1500,3540,1439,3485,3479,3103,1311,3357,1359,3413,3231,3548,3411,3423,3421,3359]
theorem accounts : covered 5 q list6 (prefixDone ++ todo) = true := by decide +kernel
theorem done : allOK 5 catalogSix prefixDone :=
  passK6B001

theorem conclude (remaining : allOK 5 catalogSix todo) : CatalogOf 5 catalogSix :=
  orbitCover shape6 stable6 cover6 perm inv sym accounts (join done remaining)

#print axioms sym
#print axioms accounts
#print axioms conclude
end C1584.Geo.CheckAll.Rotation6
