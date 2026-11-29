import TranslationTiling.Compiler.RankedAxisDeckCode

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed FiniteCompiler.Packed.RankedAxisParameters
open FiniteCompiler FiniteCompiler.Effective Compiler.Effective

private theorem flatMap_length_bound {A B : Type*} (xs : List A) (f : A → List B) (n : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  rw [List.length_flatMap]
  exact (listSumMap_le h).trans_eq (by simp)

private theorem localMasks_length (N k m p g : ℕ) (rows : List ℕ) :
    (numericalLocalMasks N k m p g rows).length ≤ 21+2*(2*k*m)+8*m := by
  unfold numericalLocalMasks
  simp only [List.length_cons,List.length_map]
  have h := List.length_filter_le (l := List.range (20+2*(2*k*m)+8*m))
    (p := fun i => decide (i ∉ rows))
  rw [List.length_range] at h
  omega

theorem rankedDeckWithGuards_length (guards : List CyclicTile) (k m w : ℕ)
    (hG : guards.length ≤ 2313+72*((RankedAxis.radix m w)^k)^2*2^(2*k*m)) :
    (rankedDeckWithGuards guards k m w).length ≤ rankedDeckCap k m ((RankedAxis.radix m w)^k) := by
  let N := numericalOrder k m
  let S := 2*k*m
  let Q := 21+2*S+8*m
  change guards.length ≤ 2313+72*((RankedAxis.radix m w)^k)^2*2^S at hG
  have hAr : (rankedArithmeticCodes N k m).length = 424 := by
    simp only [rankedArithmeticCodes,List.length_map]
    decide +kernel
  have hAn : (numericalAnchorMasks N k m).length ≤ 20*(2*S+8*m) := by
    unfold numericalAnchorMasks
    apply (flatMap_length_bound _ _ (2*S+8*m) _).trans_eq
    · simp
    · intro i _
      simp only [List.length_map]
      have he : (List.range (20+2*S+8*m)).filter (fun j => decide (20 ≤ j)) =
          List.range' 20 (2*S+8*m) := by
        apply List.Perm.eq_of_sortedLE
        · exact ((List.sortedLT_range _).pairwise.filter _).sortedLT.sortedLE
        · exact List.sortedLE_range' 20 _ 1
        · have hsrc : ((List.range (20+2*S+8*m)).filter (fun j => decide (20 ≤ j))).Nodup :=
            List.nodup_range.filter _
          have hdst := (List.sortedLT_range' 20 (2*S+8*m) (by decide : (1 : ℕ) ≠ 0)).nodup
          apply (List.perm_ext_iff_of_nodup hsrc hdst).mpr
          intro x
          simp only [List.mem_filter,List.mem_range,decide_eq_true_eq,List.mem_range'_1]
          omega
      rw [he,List.length_range']
  have hM : (numericalMarkerMasks N k m).length ≤ 5*S*Q := by
    unfold numericalMarkerMasks
    calc
      _ ≤ [false,true].length*(k*(m*(5*Q))) := by
        apply flatMap_length_bound
        intro g _
        refine (flatMap_length_bound _ _ (m*(5*Q)) ?_).trans_eq (by simp)
        intro d _
        refine (flatMap_length_bound _ _ (5*Q) ?_).trans_eq (by simp)
        intro i _
        refine (flatMap_length_bound _ _ (Q) ?_).trans_eq (by simp)
        intro j _
        exact localMasks_length ..
      _ = _ := by simp [S]; ring
  have hF : (numericalFallbackMasks N k m).length ≤ 4*m*Q := by
    unfold numericalFallbackMasks
    calc
      _ ≤ [false,true].length*(m*(2*Q)) := by
        apply flatMap_length_bound
        intro g _
        refine (flatMap_length_bound _ _ (2*Q) ?_).trans_eq (by simp)
        intro i _
        refine (flatMap_length_bound _ _ (Q) ?_).trans_eq (by simp)
        intro a _
        exact localMasks_length ..
      _ = _ := by simp; ring
  have hA : (rankedActivationCodes k m w).length ≤ 2*k*5^m := by
    unfold rankedActivationCodes
    calc
      _ ≤ [false,true].length*(k*5^m) := by
        apply flatMap_length_bound
        intro g _
        refine (flatMap_length_bound _ _ (5^m) ?_).trans_eq (by simp)
        intro d _
        simp only [List.length_map]
        exact (List.length_filter_le ..).trans_eq (List.length_range)
      _ = _ := by simp; ring
  have hSeed : (rankedSeedCodes k m).length ≤ 180 := by
    simpa only [rankedSeedCodes,List.length_map] using tailSeedTests_length 0
  unfold rankedDeckWithGuards rankedDeckCap
  simp only [List.length_cons,List.length_append]
  change (rankedArithmeticCodes N k m).length + (numericalAnchorMasks N k m).length +
    (numericalMarkerMasks N k m).length + (numericalFallbackMasks N k m).length +
    (rankedActivationCodes k m w).length+(rankedSeedCodes k m).length+
    guards.length+1 ≤ _
  change _ ≤ 3000+20*(2*S+8*m)+2*S+(5*S+4*m)*(Q+k)+2*k*5^m+
    72*((RankedAxis.radix m w)^k)^2*2^S
  have he : 5*S*Q+4*m*Q = (5*S+4*m)*Q := (Nat.add_mul ..).symm
  have hf : (5*S+4*m)*Q ≤ (5*S+4*m)*(Q+k) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  omega

theorem rankedDeck_length (T : LeanWang.TileSet) (k m w : ℕ) :
    (rankedDeckCodes T k m w).length ≤ rankedDeckCap k m ((RankedAxis.radix m w)^k) := by
  let S := 2*k*m
  have hG : (rankedGuardCodes T k m w).length ≤ 2313+72*((RankedAxis.radix m w)^k)^2*2^S := by
    unfold rankedGuardCodes
    simp only [List.length_append,List.length_map]
    have har : arithmeticMasks.length = 2313 := by decide +kernel
    rw [har]
    apply Nat.add_le_add_left
    have hb := rawGuardedMasks_length T ((RankedAxis.radix m w)^k)
    have hdrop :
        ((rawGuardedMasks T ((RankedAxis.radix m w)^k)).drop 2313).length ≤
          72*((RankedAxis.radix m w)^k)^2 := by
      rw [List.length_drop]
      omega
    exact (flatMap_length_bound _ _ (2^S) (by intro p _; simp [S])).trans
      (Nat.mul_le_mul_right _ hdrop)
  exact rankedDeckWithGuards_length _ k m w hG

end TranslationTiling.Compiler.Size
