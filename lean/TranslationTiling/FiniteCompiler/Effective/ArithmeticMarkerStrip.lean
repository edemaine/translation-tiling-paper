import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerDeck

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Compiler Compiler.Effective Compiler.StripLift Packed SharedCoordinates
open scoped Classical
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem radius_bound (i : Ordinary) :
    (baseFrame.read i).modulus / 2 ≤ radii.getD (slope i) 0 := by
  have he : (baseFrame.read i).moduliList = outputModuli i := by
    apply List.ext_getElem
    · simp [Read.moduliList,count,outputModuli]
    · intro j hj hj'
      have hjc : j < count i := by simpa [Read.moduliList] using hj
      have hh := (baseFrame.read i).moduliList_get (j : ZMod (count i))
      rw [ZMod.val_natCast_of_lt hjc,List.getD_eq_getElem _ _ hj] at hh
      rw [hh]
      change (outputModuli i).getD (j : ZMod (count i)).val 0 = _
      rw [ZMod.val_natCast_of_lt hjc,List.getD_eq_getElem _ _ hj']
  change layout.lowSize (ordinaryRow i) * (baseFrame.read i).moduliList.prod / 2 ≤ _
  rw [he,low_ordinary i]
  exact (by decide +kernel : ∀ i : Ordinary,
    low i * (outputModuli i).prod / 2 ≤ radii.getD (slope i) 0) i

private theorem activation_support (i : Ordinary) (f : CyclicPoint)
    (hf : f ∈ shiftCyclicMask (center i) (rowActivation i)) :
    TestSupportAt 35 (fun j => radii.getD j 0) f.1 := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hg' : g ∈ (baseFrame.read i).codes (slope i) := by
    apply List.mem_toFinset.mp
    rw [← rowActivation_eq]
    exact List.mem_toFinset.mpr hg
  rw [Read.codes,congruenceBatchDeck,Read.records,List.flatMap_map] at hg'
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hg'
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
  refine Or.inr ⟨slope i,(by decide +kernel : ∀ j : Ordinary, slope j < 17) i,?_,?_⟩
  · let M := (baseFrame.read i).modulus
    let a := (baseFrame.read i).offset v
    have h := (baseFrame.read i).offset_lt v
    change a < M at h
    change ((a : ℤ) + -(M/2 : ℕ)).natAbs ≤ _
    exact (show ((a : ℤ) + -(M/2 : ℕ)).natAbs ≤ M/2 by omega).trans (radius_bound i)
  · simp only [Read.horizontal,center,Prod.fst_add,Prod.snd_add]
    ring

set_option allowUnsafeReducibility true in
attribute [local irreducible] ownCode lineCode in
theorem baseline_strip :
    ∀ A ∈ baseline, ∀ f ∈ A, TestSupportAt 35 (fun j => radii.getD j 0) f.1 := by
  let H := fun j => radii.getD j 0
  have hz : TestSupportAt 35 H 0 := Or.inl ⟨Nat.zero_le _,by decide⟩
  have hinv (N : ℕ) (rs : List ℕ) (a b : ℕ) (h : Plane) (cs : CongruenceList)
      (hh : TestSupportAt 35 H h) (f : CyclicPoint) (hf : f ∈ invarianceCodes N rs a b h cs) :
      TestSupportAt 35 H f.1 := by
    unfold invarianceCodes at hf
    rcases List.mem_append.mp hf with hf|hf
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
      exact hz
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
      exact hh
  intro A h f hf
  simp only [baseline,dependenceMasks,List.mem_append,List.mem_map,List.mem_finRange,true_and] at h
  rcases h with (((hl|⟨i,rfl⟩)|hs)|⟨i,rfl⟩)|⟨t,rfl⟩
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    unfold ownCode at hf
    exact hinv _ _ _ _ _ _ hz _ hf
  · unfold lineCode at hf
    have ha : (1 : ℤ).natAbs ≤ H 0 := by decide
    exact hinv _ _ _ _ _ _ (Or.inl ⟨ha,by
      simpa using (by decide +kernel : ∀ j : Ordinary, slope j ≤ 35) i⟩) _ hf
  · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> unfold ownCode at hf
    · exact hinv _ _ _ _ _ _ (Or.inl ⟨by decide,by decide⟩) _ hf
    · exact hinv _ _ _ _ _ _ (Or.inl ⟨by decide,by decide⟩) _ hf
  · exact activation_support i f hf
  · unfold SeedRows.seedRaw seedCodes at hf
    obtain ⟨j,hj,hf'⟩ := List.mem_flatMap.mp hf
    have hh := activationBatch_horizontal _ hf'
    have ha : layout.firstSize (boardSeeds.row t) ≤ 3 := by fin_cases t <;> decide
    have hb : layout.secondSize (boardSeeds.row t) ≤ 1229 := by fin_cases t <;> decide
    have hr : layout.lowSize (boardSeeds.row t) ≤ 1231 := by fin_cases t <;> decide
    have ho : layout.firstSize (boardSeeds.row (otherSeed t)) ≤ 3 := by fin_cases t <;> decide
    have hs := seedFirst_bound _ _ _ _ j ha hb hr ho hj
    rw [hh]
    exact Or.inl ⟨hs.1.trans (by decide),by simpa using hs.2.le⟩

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
