import TranslationTiling.FiniteCompiler.Effective.RankedAxisPatternRoles
import TranslationTiling.FiniteCompiler.Effective.RankedAxisActivationModel

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open PairSmall GuardedCompiler SharedCoordinates Effective RankedAxis
open AxisParameters (columnIndex columnIndex_bijective seedLabel)
open scoped Classical
noncomputable section
local instance rankedAxisGuardedDeckFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((radix m w)^k))
local instance rankedAxisGuardedDeckAlphabet : AlphabetFamily (system c) := GuardedCompiler.alphabet c
variable (s : RankedAxisParameters k m)

def seedRole (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
    Bool → GuardRole k m
  | true => .arithmetic (fourValueSeedRow 0 t) (seedLabel t)
  | false => .arithmetic (arithmeticRow i) (arithmeticLetterEquiv c i a)

theorem seed_role_distinct (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
    Function.Injective (fun b => (seedRole c t i a b).row) := by
  intro x y he
  have hd : (arithmeticRow i).val < (fourValueSeedRow 0 t).val := by
    change i.val < (fourValueSeedRow 0 t).val
    rw [fourValueSeedRow_val]
    have := i.isLt
    omega
  cases x <;> cases y
  · rfl
  · exact (hd.ne (congrArg Fin.val (Sum.inl.inj he))).elim
  · exact (hd.ne (congrArg Fin.val (Sum.inl.inj he)).symm).elim
  · rfl

def seedCycle (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
    ZMod 2 → GuardRole k m :=
  seedRole c t i a ∘ finTwoEquiv ∘ (ZMod.finEquiv 2).symm

theorem seedCycle_distinct (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
    Function.Injective (fun b => (seedCycle c t i a b).row) :=
  (seed_role_distinct c t i a).comp (finTwoEquiv.injective.comp (ZMod.finEquiv 2).symm.injective)

theorem seed_active_iff (o : SharedCoordinates.Outputs s.layout) (t : Fin 2) (x : Plane) :
    s.arithmeticActive o x (fourValueSeedRow 0 t) (seedLabel t) ↔
      DigitActive (fourValuePrivateAt (s.oldSlice o 0) x (fourValueSeedRow 0 t)) ⊤ := by
  have ht : fourValueDigitSubgroup (fourValueSeedRow 0 t) (seedLabel t) = ⊤ := by
    ext z
    simp only [fourValueDigitSubgroup_iff,AddSubgroup.mem_top,iff_true]
    intro j hj
    exfalso
    apply hj
    apply Fin.ext
    have hh := j.isLt
    have hd := seedRow_digits (k := 0) t
    change j.val = 0
    omega
  unfold arithmeticActive
  rw [ht]

theorem seed_cycle_iff (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o)
    (t : Fin 2) (i : Fin 18) (a : Letter (system c) (arithmeticColumn i)) :
    Tiles (s.guardMask (s.blocksOfRoles (seedCycle c t i a))) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x, ¬ (s.arithmeticActive o x (fourValueSeedRow 0 t) (seedLabel t) ∧
        s.arithmeticActive o x (arithmeticRow i) (arithmeticLetterEquiv c i a)) := by
  let R := seedCycle c t i a
  have hR := seedCycle_distinct c t i a
  let e := (ZMod.finEquiv 2).symm.toEquiv.trans finTwoEquiv
  have he (j : ZMod 2) : R j = seedRole c t i a (e j) := rfl
  constructor
  · intro h x hx
    apply s.witnesses_combine R hR o hd x _ h
    intro j
    rw [he]
    cases e j
    · exact s.arithmetic_witness o hd _ _ x hx.2
    · exact s.arithmetic_witness o hd _ _ x hx.1
  · intro h
    apply s.role_guard_of_break R hR o hd
    intro x
    by_cases hs : s.arithmeticActive o x.1 (fourValueSeedRow 0 t) (seedLabel t)
    · refine ⟨e.symm false,?_⟩
      rw [he,Equiv.apply_symm_apply]
      exact s.arithmetic_break o hd _ _ x (fun he => h x.1 ⟨hs,he⟩)
    · refine ⟨e.symm true,?_⟩
      rw [he,Equiv.apply_symm_apply]
      exact s.arithmetic_break o hd _ _ x hs

def SeedTestsHold (o : SharedCoordinates.Outputs s.layout) : Prop :=
  ∀ t i a, ¬ LetterSeedSet (system c) t (arithmeticColumn i) a →
    Tiles (s.guardMask (s.blocksOfRoles (seedCycle c t i a))) (Set.range (SharedCoordinates.point s.layout o))

theorem ranked_constraints_select (tests : List (PartialTest (system c)))
    (o : SharedCoordinates.Outputs s.layout) (hw : w ≤ 3*m)
    (hd : s.GuardDependencies o) (hf : s.FallbackDepends o) (ha : s.ActivationHolds o hw)
    (hs : s.SeedTestsHold c o)
    (hg : ∀ p ∈ tests, ∀ v : WangSlot k m → Bool,
      ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport c p),
        Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
          (Set.range (SharedCoordinates.point s.layout o))) :
    ∃ W : WordArray (system c),
      (∀ t : Fin 2, ∃ x : Plane, ∀ i, LetterSeedSet (system c) t i
        (W i (lineValue (system c) i x))) ∧
      ∀ x p, p ∈ tests → ¬ p.Matches (fun i => W i (lineValue (system c) i x)) := by
  obtain ⟨W,hW⟩ := s.decode_letters c o hw hd.1 hd.2.2 hf ha
  refine ⟨W,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := s.arithmetic_seed_active o hd.1 t
    refine ⟨x,fun n => ?_⟩
    obtain ⟨i,rfl⟩ := columnIndex_bijective.2 n
    rcases i with i | g
    · by_contra hn
      exact (s.seed_cycle_iff c o hd t i _).mp (hs _ _ _ hn) x
        ⟨(s.seed_active_iff o t x).mpr hx,hW x (.inl i)⟩
    · exact wang_has_all_seed_labels c g t _
  · intro x p hp hh
    -- The numerical compiler uses one ordering of the support for all variants.
    -- A witness is local to each block, so it is independent of this ordering.
    have hMatch (i : Fin 18 ⊕ Bool) (hi : columnIndex i ∈ p.columns) :
        s.letterActive c o x i (p.label ⟨columnIndex i,hi⟩) := by
      simpa only [hh ⟨columnIndex i,hi⟩] using hW x i
    obtain ⟨v,hv⟩ := s.pattern_witnesses c p o hd x hMatch
    obtain ⟨t,inst,e,he⟩ := hg p hp v
    letI : NeZero t := inst
    exact s.witnesses_combine _ ((patternRole_injective c p v).comp e.injective) o hd x
      (fun i => hv (e i)) he

theorem ranked_constraints_sound (o : SharedCoordinates.Outputs s.layout) (hw : w ≤ 3*m)
    (hd : s.GuardDependencies o) (hf : s.FallbackDepends o) (ha : s.ActivationHolds o hw)
    (hs : s.SeedTestsHold c o)
    (hg : ∀ p ∈ patterns c, ∀ v : WangSlot k m → Bool,
      ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport c p),
        Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
          (Set.range (SharedCoordinates.point s.layout o))) : LeanWang.TilesPlane T := by
  obtain ⟨W,hseed,havoid⟩ := s.ranked_constraints_select c (patterns c) o hw hd hf ha hs hg
  exact guarded_of_slot_selection c W hseed (fun x p hp _ => havoid x p hp)

theorem sudoku_model_dependencies (W : WordArray (system c)) :
    s.GuardDependencies (s.sudokuModel c W) := by
  let pick := arithmeticPicker c W
  let old := fourValueModel pick
  let out := s.sudokuModel c W
  refine ⟨?_,?_,s.model_markerDepends old (wordPicker c W)⟩
  · intro F hF
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hF
    apply (s.oldTileLift_iff _ out).mpr
    intro v
    change fourValueHolds 0 old G
    obtain ⟨⟨d,G⟩,hrecord,rfl⟩ := List.mem_map.mp hG
    apply (SlotParameters.fourValueHolds_shift d G old).mpr
    apply fourValueBaseline_holds 0 pick G
    apply List.mem_cons_of_mem
    rw [← arithmeticMaskRecords_original]
    exact List.mem_map.mpr ⟨(d,G),hrecord,rfl⟩
  · intro F hF
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hF
    apply (productInvariance_iff _ _ _ out).mpr
    intro x
    change old.privateOutput (s.oldBase (x-lowStep s.layout (.inr j))) i =
      old.privateOutput (s.oldBase x) i
    have he : s.oldBase (x-lowStep s.layout (.inr j)) = s.oldBase x := by
      refine Prod.ext (by simp [oldBase,lowStep]) (funext fun a => ?_)
      simp [oldBase,lowStep]
      rfl
    rw [he]

theorem sudoku_model_activations (W : WordArray (system c)) (hw : w ≤ 3*m) :
    s.ActivationHolds (s.sudokuModel c W) hw := by
  intro g d v hv
  have := count_neZero hv hw
  change Tiles (s.mask g d v) _
  apply s.model_mask
  intro x
  let letter := wangLetterEquiv c g (W (wangColumn g) (AxisParameters.slotLine g x)) d
  exact model_hits letter v hv

theorem ranked_constraints_complete_for (hw : w ≤ 3*m)
    (tests : List (PartialTest (system c))) (W : WordArray (system c))
    (hW : ∀ p ∈ tests, ∀ x,
      ¬ p.Matches (fun i => W i (lineValue (system c) i x)))
    (hs : ∀ t i x, SharedSeed.residue (system c) x ∈ seedActiveRegion (system c) t →
      LetterSeedSet (system c) t i (W i (lineValue (system c) i x))) :
    ∃ o : SharedCoordinates.Outputs s.layout,
      s.GuardDependencies o ∧ s.FallbackDepends o ∧ s.ActivationHolds o hw ∧ s.SeedTestsHold c o ∧
        ∀ p ∈ tests, ∀ v : WangSlot k m → Bool,
          ∀ (t : ℕ) [NeZero t] (e : ZMod t ≃ PatternSupport c p),
            Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
              (Set.range (SharedCoordinates.point s.layout o)) := by
  let out := s.sudokuModel c W
  have hd := s.sudoku_model_dependencies c W
  refine ⟨out,hd,s.model_fallbackDepends _ _,s.sudoku_model_activations c W hw,?_,?_⟩
  · intro t i a ha
    apply (s.seed_cycle_iff c out hd t i a).mpr
    intro x hx
    have hz := (s.seed_active_iff out t x).mp hx.1
    change DigitActive (fourValuePrivateAt (fourValueModel (arithmeticPicker c W)) x
      (fourValueSeedRow 0 t)) ⊤ at hz
    have hr := (fourValueModel_seed_active (arithmeticPicker c W) t x).mp hz
    have he := (s.model_arithmetic_active c W x i a).mp hx.2
    exact ha (he.symm ▸ hs t (arithmeticColumn i) x hr)
  · intro p hp v t inst e
    exact s.pattern_model_of_avoids c p e v W (hW p hp) hd


theorem ranked_constraints_complete (hw : w ≤ 3*m) (h : LeanWang.TilesPlane T) :
    ∃ o : SharedCoordinates.Outputs s.layout,
      s.GuardDependencies o ∧ s.FallbackDepends o ∧ s.ActivationHolds o hw ∧ s.SeedTestsHold c o ∧
        ∀ p ∈ patterns c, ∀ v : WangSlot k m → Bool,
          ∀ (t : ℕ) [NeZero t] (e : ZMod t ≃ PatternSupport c p),
            Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
              (Set.range (SharedCoordinates.point s.layout o)) := by
  obtain ⟨W,hW,hs⟩ := exists_wordArray_of_wang c h
  exact s.ranked_constraints_complete_for c hw (patterns c) W
    (fun p hp x => patterns_sound c p hp _ (hW x)) hs


end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
