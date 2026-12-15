import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option Elab.async false
attribute [local irreducible] slotPrimeInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


private theorem marker2Part0 : 32 ≤ (slotPrimeInterval 1024 1249).length := by
  let witnesses : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249]
  have hw : certified 1024 1249 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part1 : 32 ≤ (slotPrimeInterval 1249 1487).length := by
  let witnesses : List ℕ := [1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487]
  have hw : certified 1249 1487 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part2 : 32 ≤ (slotPrimeInterval 1487 1721).length := by
  let witnesses : List ℕ := [1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721]
  have hw : certified 1487 1721 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part3 : 32 ≤ (slotPrimeInterval 1721 1987).length := by
  let witnesses : List ℕ := [1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987]
  have hw : certified 1721 1987 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part4 : 32 ≤ (slotPrimeInterval 1987 2237).length := by
  let witnesses : List ℕ := [1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237]
  have hw : certified 1987 2237 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part5 : 32 ≤ (slotPrimeInterval 2237 2459).length := by
  let witnesses : List ℕ := [2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459]
  have hw : certified 2237 2459 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part6 : 32 ≤ (slotPrimeInterval 2459 2713).length := by
  let witnesses : List ℕ := [2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713]
  have hw : certified 2459 2713 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part7 : 32 ≤ (slotPrimeInterval 2713 2969).length := by
  let witnesses : List ℕ := [2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969]
  have hw : certified 2713 2969 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part8 : 32 ≤ (slotPrimeInterval 2969 3257).length := by
  let witnesses : List ℕ := [2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257]
  have hw : certified 2969 3257 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part9 : 32 ≤ (slotPrimeInterval 3257 3527).length := by
  let witnesses : List ℕ := [3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527]
  have hw : certified 3257 3527 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part10 : 32 ≤ (slotPrimeInterval 3527 3767).length := by
  let witnesses : List ℕ := [3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767]
  have hw : certified 3527 3767 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part11 : 32 ≤ (slotPrimeInterval 3767 4021).length := by
  let witnesses : List ℕ := [3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021]
  have hw : certified 3767 4021 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part12 : 32 ≤ (slotPrimeInterval 4021 4283).length := by
  let witnesses : List ℕ := [4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283]
  have hw : certified 4021 4283 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part13 : 32 ≤ (slotPrimeInterval 4283 4583).length := by
  let witnesses : List ℕ := [4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583]
  have hw : certified 4283 4583 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part14 : 32 ≤ (slotPrimeInterval 4583 4871).length := by
  let witnesses : List ℕ := [4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871]
  have hw : certified 4583 4871 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part15 : 32 ≤ (slotPrimeInterval 4871 5113).length := by
  let witnesses : List ℕ := [4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113]
  have hw : certified 4871 5113 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part16 : 32 ≤ (slotPrimeInterval 5113 5419).length := by
  let witnesses : List ℕ := [5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419]
  have hw : certified 5113 5419 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part17 : 32 ≤ (slotPrimeInterval 5419 5683).length := by
  let witnesses : List ℕ := [5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683]
  have hw : certified 5419 5683 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part18 : 32 ≤ (slotPrimeInterval 5683 5939).length := by
  let witnesses : List ℕ := [5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939]
  have hw : certified 5683 5939 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part19 : 32 ≤ (slotPrimeInterval 5939 6247).length := by
  let witnesses : List ℕ := [5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247]
  have hw : certified 5939 6247 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part20 : 32 ≤ (slotPrimeInterval 6247 6529).length := by
  let witnesses : List ℕ := [6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529]
  have hw : certified 6247 6529 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem marker2Part21 : 6 ≤ (slotPrimeInterval 6529 6571).length := by
  let witnesses : List ℕ := [6547, 6551, 6553, 6563, 6569, 6571]
  have hw : certified 6529 6571 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem markerCount2 : 678 ≤ (slotPrimeInterval 1024 6571).length :=
  (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) marker2Part0 marker2Part1) (interval_count_append (by decide) (by decide) marker2Part2 (interval_count_append (by decide) (by decide) marker2Part3 marker2Part4))) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) marker2Part5 (interval_count_append (by decide) (by decide) marker2Part6 marker2Part7)) (interval_count_append (by decide) (by decide) marker2Part8 (interval_count_append (by decide) (by decide) marker2Part9 marker2Part10)))) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) marker2Part11 marker2Part12) (interval_count_append (by decide) (by decide) marker2Part13 (interval_count_append (by decide) (by decide) marker2Part14 marker2Part15))) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) marker2Part16 (interval_count_append (by decide) (by decide) marker2Part17 marker2Part18)) (interval_count_append (by decide) (by decide) marker2Part19 (interval_count_append (by decide) (by decide) marker2Part20 marker2Part21)))))


private theorem low2Part0 : 32 ≤ (slotPrimeInterval 1649321 1649693).length := by
  let witnesses : List ℕ := [1649327, 1649341, 1649359, 1649363, 1649369, 1649377, 1649381, 1649393, 1649411, 1649419, 1649429, 1649443, 1649449, 1649489, 1649507, 1649521, 1649533, 1649539, 1649567, 1649587, 1649591, 1649597, 1649611, 1649621, 1649639, 1649647, 1649651, 1649657, 1649671, 1649677, 1649689, 1649693]
  have hw : certified 1649321 1649693 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part1 : 32 ≤ (slotPrimeInterval 1649693 1650101).length := by
  let witnesses : List ℕ := [1649707, 1649737, 1649743, 1649759, 1649771, 1649773, 1649783, 1649797, 1649801, 1649803, 1649807, 1649819, 1649831, 1649861, 1649863, 1649887, 1649917, 1649927, 1649959, 1649981, 1649987, 1649993, 1650001, 1650023, 1650031, 1650041, 1650059, 1650079, 1650083, 1650091, 1650097, 1650101]
  have hw : certified 1649693 1650101 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part2 : 32 ≤ (slotPrimeInterval 1650101 1650557).length := by
  let witnesses : List ℕ := [1650107, 1650109, 1650133, 1650137, 1650157, 1650167, 1650179, 1650191, 1650199, 1650221, 1650263, 1650281, 1650287, 1650293, 1650301, 1650317, 1650331, 1650349, 1650353, 1650371, 1650379, 1650401, 1650413, 1650427, 1650437, 1650463, 1650487, 1650491, 1650521, 1650529, 1650553, 1650557]
  have hw : certified 1650101 1650557 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part3 : 32 ≤ (slotPrimeInterval 1650557 1650983).length := by
  let witnesses : List ℕ := [1650563, 1650569, 1650577, 1650589, 1650601, 1650611, 1650613, 1650617, 1650629, 1650637, 1650647, 1650659, 1650667, 1650673, 1650703, 1650743, 1650757, 1650763, 1650769, 1650793, 1650823, 1650877, 1650881, 1650889, 1650907, 1650911, 1650923, 1650931, 1650937, 1650949, 1650959, 1650983]
  have hw : certified 1650557 1650983 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part4 : 32 ≤ (slotPrimeInterval 1650983 1651477).length := by
  let witnesses : List ℕ := [1650991, 1651007, 1651019, 1651033, 1651073, 1651093, 1651151, 1651163, 1651171, 1651183, 1651201, 1651207, 1651211, 1651213, 1651219, 1651229, 1651259, 1651267, 1651283, 1651291, 1651297, 1651313, 1651343, 1651361, 1651369, 1651379, 1651387, 1651409, 1651411, 1651457, 1651471, 1651477]
  have hw : certified 1650983 1651477 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part5 : 32 ≤ (slotPrimeInterval 1651477 1651981).length := by
  let witnesses : List ℕ := [1651493, 1651511, 1651513, 1651541, 1651547, 1651553, 1651571, 1651589, 1651591, 1651597, 1651609, 1651621, 1651667, 1651681, 1651691, 1651693, 1651723, 1651747, 1651757, 1651781, 1651787, 1651801, 1651829, 1651843, 1651847, 1651861, 1651877, 1651891, 1651921, 1651943, 1651961, 1651981]
  have hw : certified 1651477 1651981 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part6 : 32 ≤ (slotPrimeInterval 1651981 1652503).length := by
  let witnesses : List ℕ := [1652011, 1652033, 1652039, 1652047, 1652051, 1652081, 1652089, 1652129, 1652137, 1652141, 1652171, 1652237, 1652243, 1652263, 1652267, 1652279, 1652291, 1652317, 1652347, 1652351, 1652353, 1652359, 1652363, 1652369, 1652377, 1652407, 1652419, 1652459, 1652479, 1652489, 1652491, 1652503]
  have hw : certified 1651981 1652503 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part7 : 2 ≤ (slotPrimeInterval 1652503 1652513).length := by
  let witnesses : List ℕ := [1652509, 1652513]
  have hw : certified 1652503 1652513 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCount2 : 226 ≤ (slotPrimeInterval 1649321 1652513).length :=
  (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) low2Part0 low2Part1) low2Part2) low2Part3) low2Part4) low2Part5) low2Part6) low2Part7)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
