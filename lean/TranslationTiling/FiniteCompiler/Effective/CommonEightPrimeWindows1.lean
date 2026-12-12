import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option Elab.async false
attribute [local irreducible] slotPrimeInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


private theorem old1Part0 : 32 ≤ (slotPrimeInterval 2208 2437).length := by
  let witnesses : List ℕ := [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437]
  have hw : certified 2208 2437 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old1Part1 : 32 ≤ (slotPrimeInterval 2437 2699).length := by
  let witnesses : List ℕ := [2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]
  have hw : certified 2437 2699 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old1Part2 : 32 ≤ (slotPrimeInterval 2699 2953).length := by
  let witnesses : List ℕ := [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953]
  have hw : certified 2699 2953 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old1Part3 : 32 ≤ (slotPrimeInterval 2953 3229).length := by
  let witnesses : List ℕ := [2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229]
  have hw : certified 2953 3229 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old1Part4 : 32 ≤ (slotPrimeInterval 3229 3499).length := by
  let witnesses : List ℕ := [3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499]
  have hw : certified 3229 3499 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old1Part5 : 14 ≤ (slotPrimeInterval 3499 3593).length := by
  let witnesses : List ℕ := [3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593]
  have hw : certified 3499 3593 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem oldCount1 : 174 ≤ (slotPrimeInterval 2208 3593).length :=
  (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) old1Part0 (interval_count_append (by decide) (by decide) old1Part1 old1Part2)) (interval_count_append (by decide) (by decide) old1Part3 (interval_count_append (by decide) (by decide) old1Part4 old1Part5)))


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


private theorem low1Part0 : 32 ≤ (slotPrimeInterval 6332288 6332771).length := by
  let witnesses : List ℕ := [6332297, 6332299, 6332311, 6332317, 6332341, 6332363, 6332369, 6332393, 6332399, 6332413, 6332437, 6332441, 6332477, 6332503, 6332507, 6332539, 6332549, 6332563, 6332591, 6332603, 6332611, 6332621, 6332629, 6332657, 6332663, 6332693, 6332699, 6332723, 6332741, 6332747, 6332761, 6332771]
  have hw : certified 6332288 6332771 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low1Part1 : 26 ≤ (slotPrimeInterval 6332771 6333127).length := by
  let witnesses : List ℕ := [6332803, 6332849, 6332861, 6332863, 6332867, 6332869, 6332881, 6332899, 6332923, 6332927, 6332939, 6332951, 6332971, 6333013, 6333017, 6333029, 6333043, 6333053, 6333059, 6333071, 6333077, 6333079, 6333101, 6333113, 6333121, 6333127]
  have hw : certified 6332771 6333127 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCount1 : 58 ≤ (slotPrimeInterval 6332288 6333127).length :=
  (interval_count_append (by decide) (by decide) low1Part0 low1Part1)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
