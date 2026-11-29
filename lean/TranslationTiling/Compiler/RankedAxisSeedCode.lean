import TranslationTiling.Compiler.RankedAxisPatternCode

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Effective FiniteCompiler.Packed
open FiniteCompiler.Packed.RankedAxisParameters FiniteCompiler.SharedCoordinates Compiler.Effective
open PairSmall GuardedCompiler RankedAxis
open scoped Classical
noncomputable section
local instance rankedAxisSeedCodeFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((radix m w)^k))
local instance rankedAxisSeedCodeDecEq :
    DecidableEq (SharedCoordinates.Ambient (parameters k m).layout) :=
  fun a b => Classical.propDecidable (a = b)
local instance rankedAxisSeedCodeAlphabet : AlphabetFamily (system c) := GuardedCompiler.alphabet c

private def numericalSeedAssignments (t : Fin 2) (i : Fin 18)
    (a : Letter (system c) (arithmeticColumn i)) : GuardedAssignments :=
  [(18+t.val,0),(i.val,a.val)]

private theorem arithmeticSeedTemplate (t : Fin 2) (i : Fin 18)
    (a : Letter (system c) (arithmeticColumn i)) :
    (t.val,i.val,a.val) ∈ seedTestTemplates ↔ ¬ LetterSeedSet (system c) t (arithmeticColumn i) a := by
  have hx : (radixLayoutProfile 3 1).arity i.val =
      (rowDigits (fourValueRows 0) (arithmeticRow i)).length :=
    (by decide +kernel : ∀ i : Fin 18, (radixLayoutProfile 3 1).arity i.val =
      (rowDigits (fourValueRows 0) (arithmeticRow i)).length) i
  rw [seedTest_template (k := 1) (r := 3) (by decide) t (by have := i.isLt; omega)
      (by rw [hx,arithmetic_arity]; exact a.isLt),originalSeed_matches c]
  rfl

private theorem seedTemplateValid {t i v : ℕ} (h : (t,i,v) ∈ seedTestTemplates) :
    t < 2 ∧ ∃ i' : Fin 18, i'.val = i ∧
      v < arity ((radix m w)^k) (arithmeticColumn i') := by
  simp only [seedTestTemplates,List.mem_flatMap,List.mem_append,List.mem_map,
    Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq] at h
  obtain ⟨⟨j,b⟩,h⟩ := h
  rcases h with ⟨u,_,rfl,rfl,rfl⟩ | ⟨u,_,rfl,rfl,rfl⟩
  · refine ⟨j.isLt,⟨b.val,by have := b.isLt; omega⟩,rfl,?_⟩
    change (pEquiv u).val < arity _ (atP b)
    simpa only [arity_p] using (pEquiv u).isLt
  · refine ⟨j.isLt,⟨9+b.val,by have := b.isLt; omega⟩,rfl,?_⟩
    change (qEquiv u).val < arity _ (atQ b)
    simpa only [arity_q] using (qEquiv u).isLt

theorem rankedSeeds_lists (xs : GuardedAssignments) :
    xs ∈ tailSeedTests 0 ↔
      ∃ (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)),
        ¬ LetterSeedSet (system c) t (arithmeticColumn i) a ∧
        numericalSeedAssignments c t i a = xs := by
  simp only [tailSeedTests,List.mem_map]
  constructor
  · rintro ⟨⟨t,i,v⟩,h,rfl⟩
    obtain ⟨ht,j,rfl,hv⟩ := seedTemplateValid (m := m) (w := w) (k := k) h
    exact ⟨⟨t,ht⟩,j,⟨v,hv⟩,(arithmeticSeedTemplate c ⟨t,ht⟩ j ⟨v,hv⟩).mp h,rfl⟩
  · rintro ⟨t,i,a,h,rfl⟩
    exact ⟨(t.val,i.val,a.val),(arithmeticSeedTemplate c t i a).mpr h,rfl⟩

theorem rankedSeedCodes_correct (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ rankedSeedCodes k m, G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
      ∃ (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)),
        ¬ LetterSeedSet (system c) t (arithmeticColumn i) a ∧
        F = (parameters k m).guardMask ((parameters k m).blocksOfRoles (RankedAxisParameters.seedCycle c t i a)) := by
  let s := parameters k m
  have hspec (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
      (numericalGuard k m ((numericalSeedAssignments c t i a).reverse.map
        (fun (i,a) => arithmeticReadCode i a))).toFinset.image (decodePoint s.layout) =
        s.guardMask (s.blocksOfRoles (RankedAxisParameters.seedCycle c t i a)) := by
    have he : ((numericalSeedAssignments c t i a).reverse.map
        (fun (i,a) => arithmeticReadCode i a)) = roleCycleCodes (RankedAxisParameters.seedCycle c t i a) := by
      unfold roleCycleCodes
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
      change [arithmeticReadCode i.val a.val,arithmeticReadCode (18+t.val) 0] =
        [arithmeticReadCode i.val a.val,arithmeticReadCode (fourValueSeedRow 0 t).val 0]
      exact congrArg (fun r => [arithmeticReadCode i.val a.val,arithmeticReadCode r 0])
        (fourValueSeedRow_val 0 t).symm
    rw [he]
    exact numericalGuard_correct _ _ (roleMoves_match _ (RankedAxisParameters.seedCycle_distinct c t i a))
  simp only [rankedSeedCodes,List.mem_map]
  constructor
  · rintro ⟨G,⟨xs,hxs,rfl⟩,hF⟩
    obtain ⟨t,i,a,h,rfl⟩ := (rankedSeeds_lists c xs).mp hxs
    exact ⟨t,i,a,h,hF.symm.trans (hspec t i a)⟩
  · rintro ⟨t,i,a,h,rfl⟩
    exact ⟨_,⟨_,(rankedSeeds_lists c _).mpr ⟨t,i,a,h,rfl⟩,rfl⟩,hspec t i a⟩

end
end TranslationTiling.Compiler.Size
