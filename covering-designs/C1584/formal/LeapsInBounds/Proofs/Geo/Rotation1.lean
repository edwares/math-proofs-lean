import LeapsInBounds.Proofs.Geo.OrbitCover
import LeapsInBounds.Proofs.Geo.MaskLists
import LeapsInBounds.Proofs.Geo.Canonical
import LeapsInBounds.Proofs.Geo.K1B001
import LeapsInBounds.Proofs.Geo.K1B002
import LeapsInBounds.Proofs.Geo.K1B003
import LeapsInBounds.Proofs.Geo.K1B004
import LeapsInBounds.Proofs.Geo.K1B005
import LeapsInBounds.Proofs.Geo.K1B006
import LeapsInBounds.Proofs.Geo.K1B007
import LeapsInBounds.Proofs.Geo.K1B008
import LeapsInBounds.Proofs.Geo.K1B009
import LeapsInBounds.Proofs.Geo.K1B010
import LeapsInBounds.Proofs.Geo.K1B011
import LeapsInBounds.Proofs.Geo.K1B012
import LeapsInBounds.Proofs.Geo.K1B013
import LeapsInBounds.Proofs.Geo.K1B014
import LeapsInBounds.Proofs.Geo.K1B015
import LeapsInBounds.Proofs.Geo.K1B016
import LeapsInBounds.Proofs.Geo.K1B017
import LeapsInBounds.Proofs.Geo.K1B018
import LeapsInBounds.Proofs.Geo.K1B019
import LeapsInBounds.Proofs.Geo.K1B020
import LeapsInBounds.Proofs.Geo.K1B021
import LeapsInBounds.Proofs.Geo.K1B022
import LeapsInBounds.Proofs.Geo.K1B023
import LeapsInBounds.Proofs.Geo.K1B024

namespace C1584.Geo.CheckAll.Rotation1
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def p (i : I) : I := ([0,2,1,3,4,6,5] : List I)[i.val]?.getD 0
def q (j : Fin 13) : Fin 13 := ([0,1,2,3,7,8,9,4,5,6,10,11,12] : List (Fin 13))[j.val]?.getD 0
def qi (j : Fin 13) : Fin 13 := ([0,1,2,3,7,8,9,4,5,6,10,11,12] : List (Fin 13))[j.val]?.getD 0

theorem perm : GoodPerm 0 p q qi := by decide +kernel
theorem inv : ∀ j, q (qi j) = j ∧ qi (q j) = j := by decide +kernel
theorem sym : CatalogSym StarTable.ClassOne.catalog q qi := by decide +kernel

def prefixDone : List Nat := [63,95,119,159,183,207,215,399,407,455,500,543,567,591,599,655,663,711,756,903,948,1055,1079,1103,1111,1167,1175,1223,1268,1415,1460,1551,1559,1607,1652,1671,1716,1968,243,245,252,435,437,444,627,629,636,691,693,700,945,1008,1139,1141,1148,1203,1205,1212,1457,1520,1587,1589,1596,1713,1776,1923,1925,1932,1937,1988,2000,125,189,497,573,753,909,915,972,1085,1265,1421,1427,1484,1940,917,924,963,965,977,980,1429,1436,1475,1477,1489,1492,413,461,467,476,1235,1619,1683,1731,469,723,1649,1985,1181,2047,221,669,1117,1244,1677,1692,1229,1565,1237,1685,605,717,725,732,1745,1733,1621,1748,1613,1628,1740,2045,2039,1791,2015,727,757,981,733,719,764,988,607,755,979,631,637,967,973,671,695,701,1749,471,477]
def todo : List Nat := [253,1239,247,1245,1023,1615,949,1747,1269,1717,1651,508,1735,575,1741,415,439,445,947,1012,1231,1679,1437,1183,1431,1653,1276,1756,1267,127,1777,1780,1715,1524,1461,1143,1009,1479,1149,1485,1500,1969,1423,1468,1660,1783,1759,2037,2032,1459,1983,1789,1781,1757,767,765,759,1751,735,1021,1015,1013,1788,639,1743,1973,1020,1247,1663,1661,1779,1011,1277,1271,1719,1725,2035,703,951,957,2044,2036,255,1655,1279,1727,1975,1981,2033,1463,1971,1439,1469,1151,1487,1532,959,447,1471]
theorem accounts : covered 0 q list1 (prefixDone ++ todo) = true := by decide +kernel
theorem done : allOK 0 StarTable.ClassOne.catalog prefixDone :=
  (join (join (join (join passK1B001 (join passK1B002 passK1B003)) (join passK1B004 (join passK1B005 passK1B006))) (join (join passK1B007 (join passK1B008 passK1B009)) (join passK1B010 (join passK1B011 passK1B012)))) (join (join (join passK1B013 (join passK1B014 passK1B015)) (join passK1B016 (join passK1B017 passK1B018))) (join (join passK1B019 (join passK1B020 passK1B021)) (join passK1B022 (join passK1B023 passK1B024)))))

theorem conclude (remaining : allOK 0 StarTable.ClassOne.catalog todo) : CatalogOf 0 StarTable.ClassOne.catalog :=
  orbitCover shape1 stable1 cover1 perm inv sym accounts (join done remaining)

#print axioms sym
#print axioms accounts
#print axioms conclude
end C1584.Geo.CheckAll.Rotation1
