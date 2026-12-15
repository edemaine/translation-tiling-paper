import TranslationTiling.FiniteCompiler.Effective.SlotPrimeSelection

namespace TranslationTiling.FiniteCompiler.Packed

theorem slotPrimeInterval_increasing (t C : ℕ) : List.Pairwise (· < ·) (slotPrimeInterval t C) := by
  unfold slotPrimeInterval
  apply List.Pairwise.filter
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  grind

private theorem slotPrimeAt_eq_getElem {t c i : ℕ} (hi : i<c) :
    slotPrimeAt t c i = (slotPrimePool t c)[i]'(hi.trans_le (slotPrimePool_length t c)) := by
  rw [slotPrimeAt,List.getD_eq_getElem _ _ (hi.trans_le (slotPrimePool_length t c))]

theorem slotPrimeAt_le_of_distinct {t c i B : ℕ} (hi : i<c)
    (candidates : List ℕ) (hn : candidates.Nodup) (hlen : i<candidates.length)
    (hpr : ∀ p ∈ candidates, p.Prime ∧ t<p ∧ p≤B) : slotPrimeAt t c i ≤ B := by
  let L := slotPrimePool t c
  have hlenL : i<L.length := hi.trans_le (slotPrimePool_length t c)
  have horder : L.Pairwise (· < ·) := slotPrimeInterval_increasing ..
  by_contra! hb
  have hbound := (slotPrimeAt_spec (threshold:=t) hi).2.2
  have hsubset : candidates.toFinset ⊆ (L.take i).toFinset := by
    intro p hp
    rw [List.mem_toFinset] at hp ⊢
    have hpc := hpr p hp
    have hpL : p∈L := (slotPrimePool_mem ..).mpr
      ⟨hpc.1,hpc.2.1,hpc.2.2.trans (hb.le.trans hbound)⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hpL
    have he : j < i := by
      by_contra! hge
      have hh : L[i] ≤ L[j] := by
        rcases hge.eq_or_lt with rfl|hne
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp horder i j hlenL hj hne).le
      rw [slotPrimeAt_eq_getElem hi] at hb
      exact (hb.trans_le hh).not_ge hpc.2.2
    apply List.mem_iff_getElem.mpr
    refine ⟨j,by simp [List.length_take,he,hj],?_⟩
    simp
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hn] at hcard
  exact (hlen.trans_le hcard).not_ge
    ((List.toFinset_card_le _).trans (by simp [List.length_take]))

theorem slotPrimeAt_le_window {t c i B : ℕ} (hi : i<c)
    (hw : c ≤ (slotPrimeInterval t B).length) : slotPrimeAt t c i ≤ B :=
  slotPrimeAt_le_of_distinct hi _ (slotPrimeInterval_nodup ..) (hi.trans_le hw)
    (fun p hp => mem_slotPrimeInterval.mp hp)

theorem slotPrimeAt_index_mono {t c i j : ℕ} (hi : i<c) (hj : j<c) (h : i≤j) :
    slotPrimeAt t c i ≤ slotPrimeAt t c j := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  rw [slotPrimeAt_eq_getElem hi, slotPrimeAt_eq_getElem hj]
  exact (List.pairwise_iff_getElem.mp (slotPrimeInterval_increasing ..) i j
    (hi.trans_le (slotPrimePool_length t c)) (hj.trans_le (slotPrimePool_length t c)) h).le

theorem slotPrimeAt_threshold_mono {t u c i : ℕ} (htu : t≤u) (hi : i<c) :
    slotPrimeAt t c i ≤ slotPrimeAt u c i := by
  let L := slotPrimePool u c
  have hlen : i<L.length := hi.trans_le (slotPrimePool_length u c)
  have hs : L.Pairwise (· < ·) := slotPrimeInterval_increasing ..
  apply slotPrimeAt_le_of_distinct hi (L.take (i+1))
    ((slotPrimeInterval_nodup ..).sublist (List.take_sublist ..)) (by simp [List.length_take,hlen])
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hp
  rw [List.getElem_take]
  have hj' : j<L.length := by simp only [List.length_take] at hj; omega
  have hji : j ≤ i := by simp only [List.length_take] at hj; omega
  have hpr := (slotPrimePool_mem ..).mp (List.getElem_mem (l:=L) hj')
  refine ⟨hpr.1,htu.trans_lt hpr.2.1,?_⟩
  rw [slotPrimeAt_eq_getElem hi]
  rcases hji.eq_or_lt with rfl|hl
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hs j i hj' hlen hl).le

end TranslationTiling.FiniteCompiler.Packed
