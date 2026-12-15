import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option Elab.async false
attribute [local irreducible] slotPrimeInterval
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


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


def firstMarkers : List ℕ := [1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307]
theorem firstMarkers_prime : ∀ p ∈ firstMarkers, p.Prime ∧ 1024 < p := by
  have h : certified 1024 1307 firstMarkers = true := by decide +kernel
  intro p hp
  have hp₁ : p.Prime ∧ 1024 < p ∧ p ≤ 1307 :=
    mem_certified h hp
  exact ⟨hp₁.1,hp₁.2.1⟩
theorem firstMarkers_increasing : firstMarkers.Pairwise (· < ·) := by decide +kernel
private theorem low0Part0 : 16 ≤ (slotPrimeInterval 344623 344819).length := by
  let witnesses : List ℕ := [344629, 344639, 344653, 344671, 344681, 344683, 344693, 344719, 344749, 344753, 344759, 344791, 344797, 344801, 344807, 344819]
  have hw : certified 344623 344819 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCount0 : 16 ≤ (slotPrimeInterval 344623 344819).length :=
  low0Part0

private theorem lowSevenPart0 : 14 ≤ (slotPrimeInterval 328057 328249).length := by
  let witnesses : List ℕ := [328061, 328063, 328067, 328093, 328103, 328109, 328121, 328127, 328129, 328171, 328177, 328213, 328243, 328249]
  have hw : certified 328057 328249 witnesses = true := by decide +kernel
  exact interval_count_of_certified hw (by decide +kernel)

theorem lowCountSeven : 14 ≤ (slotPrimeInterval 328057 328249).length :=
  lowSevenPart0

end TranslationTiling.FiniteCompiler.Packed.CommonEight
