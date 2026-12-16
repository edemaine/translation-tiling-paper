import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option Elab.async false
attribute [local irreducible] slotPrimeInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


theorem markerCountThree : 18 ≤ (slotPrimeInterval 1024 1151).length := by
  let witnesses : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151]
  have hw : certified 1024 1151 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem markerCountSix : 36 ≤ (slotPrimeInterval 1024 1283).length := by
  let witnesses : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283]
  have hw : certified 1024 1283 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem markerCountTwelve : 72 ≤ (slotPrimeInterval 1024 1549).length := by
  let witnesses : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549]
  have hw : certified 1024 1549 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCountTwelve : 24 ≤ (slotPrimeInterval 388799 389089).length := by
  let witnesses : List ℕ := [388813, 388823, 388837, 388859, 388879, 388891, 388897, 388901, 388903, 388931, 388933, 388937, 388961, 388963, 388991, 389003, 389023, 389027, 389029, 389041, 389047, 389057, 389083, 389089]
  have hw : certified 388799 389089 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker1Part0 : 32 ≤ (slotPrimeInterval 1024 1249).length := by
  let witnesses : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249]
  have hw : certified 1024 1249 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker1Part1 : 32 ≤ (slotPrimeInterval 1249 1487).length := by
  let witnesses : List ℕ := [1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487]
  have hw : certified 1249 1487 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker1Part2 : 32 ≤ (slotPrimeInterval 1487 1721).length := by
  let witnesses : List ℕ := [1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721]
  have hw : certified 1487 1721 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker1Part3 : 32 ≤ (slotPrimeInterval 1721 1987).length := by
  let witnesses : List ℕ := [1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]
  have hw : certified 1721 1987 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker1Part4 : 32 ≤ (slotPrimeInterval 1987 2237).length := by
  let witnesses : List ℕ := [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237]
  have hw : certified 1987 2237 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker1Part5 : 14 ≤ (slotPrimeInterval 2237 2339).length := by
  let witnesses : List ℕ := [2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339]
  have hw : certified 2237 2339 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem markerCount1 : 174 ≤ (slotPrimeInterval 1024 2339).length :=
  (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) marker1Part0 (interval_count_append (by decide) (by decide) marker1Part1 marker1Part2)) (interval_count_append (by decide) (by decide) marker1Part3 (interval_count_append (by decide) (by decide) marker1Part4 marker1Part5)))


private theorem low1Part0 : 32 ≤ (slotPrimeInterval 587089 587473).length := by
  let witnesses : List ℕ := [587101, 587107, 587117, 587123, 587131, 587137, 587143, 587149, 587173, 587179, 587189, 587201, 587219, 587263, 587267, 587269, 587281, 587287, 587297, 587303, 587341, 587371, 587381, 587387, 587413, 587417, 587429, 587437, 587441, 587459, 587467, 587473]
  have hw : certified 587089 587473 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low1Part1 : 26 ≤ (slotPrimeInterval 587473 587749).length := by
  let witnesses : List ℕ := [587497, 587513, 587519, 587527, 587533, 587539, 587549, 587551, 587563, 587579, 587599, 587603, 587617, 587621, 587623, 587633, 587659, 587669, 587677, 587687, 587693, 587711, 587731, 587737, 587747, 587749]
  have hw : certified 587473 587749 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCount1 : 58 ≤ (slotPrimeInterval 587089 587749).length :=
  (interval_count_append (by decide) (by decide) low1Part0 low1Part1)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
