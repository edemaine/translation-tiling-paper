import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option Elab.async false
attribute [local irreducible] slotPrimeInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


private theorem old0Part0 : 32 ≤ (slotPrimeInterval 2208 2437).length := by
  let witnesses : List ℕ := [2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437]
  have hw : certified 2208 2437 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)


private theorem old0Part1 : 16 ≤ (slotPrimeInterval 2437 2591).length := by
  let witnesses : List ℕ := [2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591]
  have hw : certified 2437 2591 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem oldCount0 : 48 ≤ (slotPrimeInterval 2208 2591).length :=
  (interval_count_append (by decide) (by decide) old0Part0 old0Part1)


private theorem marker0Part0 : 32 ≤ (slotPrimeInterval 1024 1249).length := by
  let witnesses : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249]
  have hw : certified 1024 1249 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)


private theorem marker0Part1 : 16 ≤ (slotPrimeInterval 1249 1373).length := by
  let witnesses : List ℕ := [1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373]
  have hw : certified 1249 1373 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem markerCount0 : 48 ≤ (slotPrimeInterval 1024 1373).length :=
  (interval_count_append (by decide) (by decide) marker0Part0 marker0Part1)


private theorem low0Part0 : 16 ≤ (slotPrimeInterval 3062336 3062621).length := by
  let witnesses : List ℕ := [3062341, 3062359, 3062377, 3062399, 3062407, 3062461, 3062467, 3062483, 3062497, 3062509, 3062531, 3062539, 3062551, 3062557, 3062561, 3062621]
  have hw : certified 3062336 3062621 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCount0 : 16 ≤ (slotPrimeInterval 3062336 3062621).length :=
  low0Part0


def firstMarkers : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307]
theorem firstMarkers_prime : ∀ p ∈ firstMarkers, p.Prime ∧ 1024 < p := by
  have h : certified 1024 1307 firstMarkers = true := by decide +kernel
  intro p hp
  have hp₁ : p.Prime ∧ 1024 < p ∧ p ≤ 1307 :=
    mem_certified h hp
  exact ⟨hp₁.1,hp₁.2.1⟩
theorem firstMarkers_increasing : firstMarkers.Pairwise (· < ·) := by decide +kernel
theorem lowCountSeven : 14 ≤ (slotPrimeInterval 3062336 3062557).length := by
  have h : certified 3062336 3062557 [3062341, 3062359, 3062377, 3062399, 3062407, 3062461, 3062467, 3062483, 3062497, 3062509, 3062531, 3062539, 3062551, 3062557] = true := by decide +kernel
  exact interval_count_of_certified h (by decide +kernel)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
