import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option Elab.async false
attribute [local irreducible] slotPrimeInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


private theorem old2Part0 : 32 ≤ (slotPrimeInterval 2208 2437).length := by
  let witnesses : List ℕ := [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437]
  have hw : certified 2208 2437 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part1 : 32 ≤ (slotPrimeInterval 2437 2699).length := by
  let witnesses : List ℕ := [2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699]
  have hw : certified 2437 2699 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part2 : 32 ≤ (slotPrimeInterval 2699 2953).length := by
  let witnesses : List ℕ := [2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953]
  have hw : certified 2699 2953 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part3 : 32 ≤ (slotPrimeInterval 2953 3229).length := by
  let witnesses : List ℕ := [2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229]
  have hw : certified 2953 3229 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part4 : 32 ≤ (slotPrimeInterval 3229 3499).length := by
  let witnesses : List ℕ := [3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499]
  have hw : certified 3229 3499 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part5 : 32 ≤ (slotPrimeInterval 3499 3733).length := by
  let witnesses : List ℕ := [3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733]
  have hw : certified 3499 3733 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part6 : 32 ≤ (slotPrimeInterval 3733 4007).length := by
  let witnesses : List ℕ := [3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007]
  have hw : certified 3733 4007 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part7 : 32 ≤ (slotPrimeInterval 4007 4261).length := by
  let witnesses : List ℕ := [4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261]
  have hw : certified 4007 4261 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part8 : 32 ≤ (slotPrimeInterval 4261 4549).length := by
  let witnesses : List ℕ := [4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549]
  have hw : certified 4261 4549 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part9 : 32 ≤ (slotPrimeInterval 4549 4817).length := by
  let witnesses : List ℕ := [4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817]
  have hw : certified 4549 4817 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part10 : 32 ≤ (slotPrimeInterval 4817 5099).length := by
  let witnesses : List ℕ := [4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099]
  have hw : certified 4817 5099 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part11 : 32 ≤ (slotPrimeInterval 5099 5407).length := by
  let witnesses : List ℕ := [5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407]
  have hw : certified 5099 5407 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part12 : 32 ≤ (slotPrimeInterval 5407 5657).length := by
  let witnesses : List ℕ := [5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657]
  have hw : certified 5407 5657 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part13 : 32 ≤ (slotPrimeInterval 5657 5903).length := by
  let witnesses : List ℕ := [5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903]
  have hw : certified 5657 5903 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part14 : 32 ≤ (slotPrimeInterval 5903 6217).length := by
  let witnesses : List ℕ := [5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217]
  have hw : certified 5903 6217 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part15 : 32 ≤ (slotPrimeInterval 6217 6481).length := by
  let witnesses : List ℕ := [6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481]
  have hw : certified 6217 6481 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part16 : 32 ≤ (slotPrimeInterval 6481 6781).length := by
  let witnesses : List ℕ := [6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781]
  have hw : certified 6481 6781 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part17 : 32 ≤ (slotPrimeInterval 6781 7039).length := by
  let witnesses : List ℕ := [6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039]
  have hw : certified 6781 7039 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part18 : 32 ≤ (slotPrimeInterval 7039 7351).length := by
  let witnesses : List ℕ := [7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351]
  have hw : certified 7039 7351 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part19 : 32 ≤ (slotPrimeInterval 7351 7639).length := by
  let witnesses : List ℕ := [7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639]
  have hw : certified 7351 7639 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part20 : 32 ≤ (slotPrimeInterval 7639 7927).length := by
  let witnesses : List ℕ := [7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927]
  have hw : certified 7639 7927 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem old2Part21 : 6 ≤ (slotPrimeInterval 7927 7993).length := by
  let witnesses : List ℕ := [7933, 7937, 7949, 7951, 7963, 7993]
  have hw : certified 7927 7993 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem oldCount2 : 678 ≤ (slotPrimeInterval 2208 7993).length :=
  (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) old2Part0 old2Part1) (interval_count_append (by decide) (by decide) old2Part2 (interval_count_append (by decide) (by decide) old2Part3 old2Part4))) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) old2Part5 (interval_count_append (by decide) (by decide) old2Part6 old2Part7)) (interval_count_append (by decide) (by decide) old2Part8 (interval_count_append (by decide) (by decide) old2Part9 old2Part10)))) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) old2Part11 old2Part12) (interval_count_append (by decide) (by decide) old2Part13 (interval_count_append (by decide) (by decide) old2Part14 old2Part15))) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) old2Part16 (interval_count_append (by decide) (by decide) old2Part17 old2Part18)) (interval_count_append (by decide) (by decide) old2Part19 (interval_count_append (by decide) (by decide) old2Part20 old2Part21)))))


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


private theorem low2Part0 : 32 ≤ (slotPrimeInterval 19412096 19412539).length := by
  let witnesses : List ℕ := [19412143, 19412149, 19412153, 19412177, 19412179, 19412189, 19412203, 19412209, 19412219, 19412227, 19412291, 19412303, 19412333, 19412353, 19412369, 19412377, 19412381, 19412387, 19412389, 19412399, 19412401, 19412411, 19412423, 19412429, 19412441, 19412443, 19412461, 19412473, 19412501, 19412507, 19412537, 19412539]
  have hw : certified 19412096 19412539 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part1 : 32 ≤ (slotPrimeInterval 19412539 19413103).length := by
  let witnesses : List ℕ := [19412563, 19412567, 19412641, 19412663, 19412669, 19412741, 19412747, 19412761, 19412777, 19412779, 19412807, 19412843, 19412857, 19412863, 19412867, 19412873, 19412881, 19412917, 19412933, 19412941, 19412957, 19412993, 19413001, 19413007, 19413011, 19413059, 19413071, 19413083, 19413089, 19413091, 19413101, 19413103]
  have hw : certified 19412539 19413103 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part2 : 32 ≤ (slotPrimeInterval 19413103 19413619).length := by
  let witnesses : List ℕ := [19413113, 19413139, 19413143, 19413179, 19413187, 19413217, 19413221, 19413239, 19413241, 19413257, 19413259, 19413263, 19413293, 19413299, 19413323, 19413341, 19413343, 19413349, 19413353, 19413367, 19413379, 19413389, 19413467, 19413487, 19413503, 19413509, 19413551, 19413571, 19413593, 19413599, 19413607, 19413619]
  have hw : certified 19413103 19413619 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part3 : 32 ≤ (slotPrimeInterval 19413619 19414207).length := by
  let witnesses : List ℕ := [19413637, 19413661, 19413671, 19413701, 19413707, 19413727, 19413733, 19413767, 19413809, 19413827, 19413829, 19413833, 19413841, 19413857, 19413893, 19413931, 19413971, 19413997, 19414019, 19414039, 19414049, 19414081, 19414111, 19414117, 19414141, 19414147, 19414151, 19414163, 19414177, 19414183, 19414201, 19414207]
  have hw : certified 19413619 19414207 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part4 : 32 ≤ (slotPrimeInterval 19414207 19414693).length := by
  let witnesses : List ℕ := [19414211, 19414217, 19414223, 19414247, 19414249, 19414261, 19414267, 19414273, 19414309, 19414313, 19414327, 19414379, 19414387, 19414393, 19414403, 19414433, 19414469, 19414471, 19414477, 19414489, 19414511, 19414517, 19414541, 19414559, 19414567, 19414583, 19414621, 19414627, 19414651, 19414669, 19414673, 19414693]
  have hw : certified 19414207 19414693 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part5 : 32 ≤ (slotPrimeInterval 19414693 19415213).length := by
  let witnesses : List ℕ := [19414709, 19414721, 19414723, 19414739, 19414741, 19414757, 19414763, 19414781, 19414817, 19414819, 19414859, 19414873, 19414883, 19414909, 19414931, 19414937, 19414939, 19414951, 19414963, 19414981, 19414999, 19415009, 19415029, 19415041, 19415051, 19415057, 19415063, 19415113, 19415159, 19415161, 19415177, 19415213]
  have hw : certified 19414693 19415213 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part6 : 32 ≤ (slotPrimeInterval 19415213 19415867).length := by
  let witnesses : List ℕ := [19415237, 19415251, 19415273, 19415281, 19415311, 19415323, 19415351, 19415369, 19415399, 19415453, 19415483, 19415497, 19415521, 19415531, 19415551, 19415563, 19415567, 19415573, 19415621, 19415623, 19415647, 19415651, 19415677, 19415687, 19415699, 19415801, 19415807, 19415821, 19415839, 19415849, 19415857, 19415867]
  have hw : certified 19415213 19415867 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

private theorem low2Part7 : 2 ≤ (slotPrimeInterval 19415867 19415911).length := by
  let witnesses : List ℕ := [19415881, 19415911]
  have hw : certified 19415867 19415911 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCount2 : 226 ≤ (slotPrimeInterval 19412096 19415911).length :=
  (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) low2Part0 low2Part1) (interval_count_append (by decide) (by decide) low2Part2 low2Part3)) (interval_count_append (by decide) (by decide) (interval_count_append (by decide) (by decide) low2Part4 low2Part5) (interval_count_append (by decide) (by decide) low2Part6 low2Part7)))

end TranslationTiling.FiniteCompiler.Packed.CommonEight
