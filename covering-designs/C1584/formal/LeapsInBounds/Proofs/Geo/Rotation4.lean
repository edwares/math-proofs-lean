import LeapsInBounds.Proofs.Geo.OrbitCover
import LeapsInBounds.Proofs.Geo.MaskLists
import LeapsInBounds.Proofs.Geo.Canonical
import LeapsInBounds.Proofs.Geo.K4B001

namespace C1584.Geo.CheckAll.Rotation4
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def p (i : I) : I := ([1,3,5,0,2,4,6] : List I)[i.val]?.getD 0
def q (j : Fin 13) : Fin 13 := ([4,5,0,1,2,3,6,10,7,11,8,12,9] : List (Fin 13))[j.val]?.getD 0
def qi (j : Fin 13) : Fin 13 := ([2,3,4,5,0,1,6,8,10,12,7,9,11] : List (Fin 13))[j.val]?.getD 0

theorem perm : GoodPerm 3 p q qi := by decide +kernel
theorem inv : ∀ j, q (qi j) = j ∧ qi (q j) = j := by decide +kernel
theorem sym : CatalogSym catalogFour q qi := by decide +kernel

def prefixDone : List Nat := [1535,95,125,119]
def todo : List Nat := [1117,221,1141,1103,1268,476,1148,380,500,1244,1265,1237,461,1055,63,159,287,1181,1520,1309,1333,1167,1295,1436,1460,1492,1340,1429,1527,1269,477,253,381,1493,247,127,1245,511,463,1495,508,499,1500,1524,509,479,503,445,439,1341,1461,191,255,1487,1468,1471,1439,447]
theorem accounts : covered 3 q list4 (prefixDone ++ todo) = true := by decide +kernel
theorem done : allOK 3 catalogFour prefixDone :=
  passK4B001

theorem conclude (remaining : allOK 3 catalogFour todo) : CatalogOf 3 catalogFour :=
  orbitCover shape4 stable4 cover4 perm inv sym accounts (join done remaining)

#print axioms sym
#print axioms accounts
#print axioms conclude
end C1584.Geo.CheckAll.Rotation4
