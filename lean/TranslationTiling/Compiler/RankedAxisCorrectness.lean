import TranslationTiling.Compiler.RankedQuotient
import TranslationTiling.Compiler.RankedAxisActivationDeck
import TranslationTiling.Compiler.RankedAxisDeckCount
import TranslationTiling.Compiler.RankedAxisNumericalArithmetic
import TranslationTiling.Compiler.RankedAxisSeedCode
import TranslationTiling.FiniteCompiler.Effective.RankedAxisDeckAssembly
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalKernel

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Effective FiniteCompiler.Packed
open FiniteCompiler.Packed.RankedAxisParameters FiniteCompiler.SharedCoordinates Compiler.Effective
open PairSmall GuardedCompiler RankedAxis
open scoped Classical
noncomputable section
local instance rankedAxisCorrectnessFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet}

local instance rankedAxisCorrectnessAlphabet {D : ℕ} (C : Code T D) :
    AlphabetFamily (system C) := GuardedCompiler.alphabet C

local instance rankedAxisCorrectnessDecEq :
    DecidableEq (SharedCoordinates.Ambient (parameters k m).layout) :=
  fun a b => Classical.propDecidable (a = b)

abbrev rankedTestsFor (k m w : ℕ) (guards : List CyclicTile) :=
  rankedArithmeticCodes (order (parameters k m).layout) k m ++
  numericalAnchorMasks (order (parameters k m).layout) k m ++
  numericalMarkerMasks (order (parameters k m).layout) k m ++
  numericalFallbackMasks (order (parameters k m).layout) k m ++
  rankedActivationCodes k m w ++ rankedSeedCodes k m ++ guards

private abbrev tests (T : LeanWang.TileSet) (k m w : ℕ) :=
  rankedTestsFor k m w (rankedGuardCodes T k m w)

theorem ranked_tests_match_for (C : Code T ((radix m w)^k)) (hw : w ≤ 3*m)
    (patterns' : List (PartialTest (system C))) (guards : List CyclicTile)
    (guardComplete : ∀ p ∈ patterns', ∀ v : WangSlot k m → Bool,
      ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p), ∃ G ∈ guards,
        G.toFinset.image (decodePoint (parameters k m).layout) =
          (parameters k m).guardMask ((parameters k m).blocksOfRoles (patternRole C p v ∘ e)))
    (guardSound : ∀ G ∈ guards,
      ∃ (p : PartialTest (system C)) (_ : p ∈ patterns') (v : WangSlot k m → Bool)
        (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p),
        G.toFinset.image (decodePoint (parameters k m).layout) =
          (parameters k m).guardMask ((parameters k m).blocksOfRoles (patternRole C p v ∘ e))) :
    (parameters k m).DeckMembers C hw patterns' (rankedTestsFor k m w guards) ∧
      ∀ G ∈ rankedTestsFor k m w guards, (parameters k m).DeckKind C hw patterns'
        (G.toFinset.image (decodePoint (parameters k m).layout)) := by
  let s := parameters k m
  let ds (G : CyclicTile) := G.toFinset.image (decodePoint s.layout)
  have har := rankedArithmeticCodes_correct (k := k) (m := m)
  have han := numericalAnchorMasks_correct (k := k) (m := m)
  have hmk := numericalMarkerMasks_correct (k := k) (m := m)
  have hfb := numericalFallbackMasks_correct (k := k) (m := m)
  have hac := rankedActivationCodes_correct (k := k) (m := m) hw
  have hsd := rankedSeedCodes_correct C
  constructor
  · constructor
    · intro F hF
      obtain ⟨G,h,he⟩ := (har F).mpr hF
      exact ⟨G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; exact Or.inl h,he⟩
    · intro F hF
      obtain ⟨G,h,he⟩ := (han F).mpr hF
      exact ⟨G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; exact Or.inr (Or.inl h),he⟩
    · intro j a F hF
      obtain ⟨G,h,he⟩ := (hmk F).mpr ⟨j.1,j.2.1,j.2.2,a,hF⟩
      exact ⟨G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; exact Or.inr (Or.inr (Or.inl h)),he⟩
    · intro g i a F hF
      obtain ⟨G,h,he⟩ := (hfb F).mpr ⟨g,i,a,hF⟩
      exact ⟨G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; right; right; right; exact Or.inl h,he⟩
    · intro g d v hv
      obtain ⟨G,h,he⟩ := (hac _).mpr ⟨g,d,v,hv,rfl⟩
      exact ⟨G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; right; right; right; right; exact Or.inl h,he⟩
    · intro t i a ha
      obtain ⟨G,h,he⟩ := (hsd _).mpr ⟨t,i,a,ha,rfl⟩
      exact ⟨G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; right; right; right; right; right; exact Or.inl h,he⟩
    · intro p hp v
      obtain ⟨t,inst,e,G,h,he⟩ := guardComplete p hp v
      exact ⟨t,inst,e,G,by simp only [rankedTestsFor,List.mem_append,or_assoc]; right; right; right; right; right; exact Or.inr h,he⟩
  · intro G hG
    simp only [rankedTestsFor,List.mem_append,or_assoc] at hG
    rcases hG with harG | hanG | hmkG | hfbG | hacG | hsdG | hgdG
    · exact DeckKind.arithmetic ((har (ds G)).mp ⟨G,harG,rfl⟩)
    · exact DeckKind.anchor ((han (ds G)).mp ⟨G,hanG,rfl⟩)
    · obtain ⟨g,d,i,a,h⟩ := (hmk (ds G)).mp ⟨G,hmkG,rfl⟩
      exact DeckKind.marker (g,d,i) a h
    · obtain ⟨g,i,a,h⟩ := (hfb (ds G)).mp ⟨G,hfbG,rfl⟩
      exact DeckKind.fallback g i a h
    · obtain ⟨g,d,v,hv,he⟩ := (hac (ds G)).mp ⟨G,hacG,rfl⟩
      change s.DeckKind C hw patterns' (ds G)
      rw [he]
      exact DeckKind.activation g d v hv
    · obtain ⟨t,i,a,ha,h⟩ := (hsd (ds G)).mp ⟨G,hsdG,rfl⟩
      change s.DeckKind C hw patterns' (ds G)
      rw [h]
      exact DeckKind.seed t i a ha
    · obtain ⟨p,hp,v,t,inst,e,h⟩ := guardSound G hgdG
      letI : NeZero t := inst
      change s.DeckKind C hw patterns' (ds G)
      have he : ds G = s.guardMask (s.blocksOfRoles (patternRole C p v ∘ e)) := h
      rw [he]
      exact DeckKind.pattern p hp v t e

private theorem tests_match (hw : w ≤ 3*m)
    (hn : 0 < T.length) (hc : T.length ≤ (radix m w)^k) :
    (parameters k m).DeckMembers (Packed.code T _ hn hc) hw (patterns (Packed.code T _ hn hc)) (tests T k m w) ∧
      ∀ G ∈ tests T k m w, (parameters k m).DeckKind (Packed.code T _ hn hc) hw (patterns (Packed.code T _ hn hc))
        (G.toFinset.image (decodePoint (parameters k m).layout)) := by
  exact ranked_tests_match_for _ hw _ _
    (rankedGuardCodes_of_pattern hn hc) (rankedGuardCodes_sound hn hc)

theorem rankedWordArray_nonempty (C : Code T ((radix m w)^k)) (h : 0 < (radix m w)^k) :
    Nonempty (FiniteCompiler.WordArray (system C)) := by
  classical
  have hletter (i : FiniteCompiler.Column (system C)) : Nonempty (Letter (system C) i) := by
    obtain ⟨j,rfl⟩ := AxisParameters.columnIndex_bijective.2 i
    rcases j with j | g
    · have hp : 0 < (rowDigits (fourValueRows 0) (arithmeticRow j)).length :=
        (by decide +kernel : ∀ j : Fin 18, 0 < (rowDigits (fourValueRows 0) (arithmeticRow j)).length) j
      exact ⟨(arithmeticLetterEquiv C j).symm ⟨0,hp⟩⟩
    · cases g <;> exact ⟨⟨0,h⟩⟩
  exact ⟨fun i _ => Classical.choice (hletter i)⟩

theorem compileRankedAxis_correct (T : LeanWang.TileSet) (hn : 0 < T.length) :
    compileRankedAxis T ≠ [] ∧ FaceConnected (compileRankedAxis T) ∧
      (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles (compileRankedAxis T)) ∧
      scaledCubeCount (compileRankedAxis T) ≤ rankedEstimate (rankedDigits T.length (7*axisLengthParameter T.length))
        (7*axisLengthParameter T.length) := by
  let m := 7*axisLengthParameter T.length
  let w := peakWeight m
  let k := rankedDigits T.length m
  let s := parameters k m
  let K := SlotParameters.numericalKernel (order s.layout) s.period
  let Fs := tests T k m w
  let P := primeCap m (2*k*m)
  let H := rankedRadius P m
  let X := SlotParameters.stackTestCap P (K::Fs).length
  let U := quotientAssembly (((order s.layout,P,X),s.period,H),K::Fs)
  have hm : 0 < m := Nat.mul_pos (by decide) ((by decide : 0 < 1).trans_le (le_max_left ..))
  have hw := peakWeight_le m
  have hc : T.length ≤ (radix m w)^k := by
    exact (Nat.le_pow_clog (ranked_radix_one_lt hm) _).trans
      (Nat.pow_le_pow_right (by have := ranked_radix_one_lt hm; omega) (le_max_right ..))
  let C := Packed.code T ((radix m w)^k) hn hc
  obtain ⟨W⟩ := rankedWordArray_nonempty C (hn.trans_le hc)
  obtain ⟨hmem,hall⟩ := tests_match hw hn hc
  have hbp := parameters_base_le m (2*k*m)
  have hpr := s.primeBound hbp (parameters_prime_le k m)
  have hP : 3 < P := (by decide : 3 < SlotParameters.slotBasePrimeCap).trans_le hbp
  have hDeck : rankedDeckCodes T k m w = K::Fs := by
    simp only [rankedDeckCodes,RankedAxisParameters.numericalOrder_eq,numericalPeriod_eq,K,Fs,s,tests,rankedTestsFor]
  have hU : compileRankedAxis T = U := by
    change quotientAssembly (((RankedAxisParameters.numericalOrder k m,P,
      SlotParameters.stackTestCap P (rankedDeckCodes T k m w).length),
      (numericalLows k m).prod,H),rankedDeckCodes T k m w) = U
    rw [RankedAxisParameters.numericalOrder_eq,numericalPeriod_eq,hDeck]
  have hK : K.toFinset.image (decodePoint s.layout) = productKernel s.layout := by
    rw [← s.numericalKernel_decodes]
    ext v
    simp only [Finset.mem_image,K]
  have hq : QuotientReady (order s.layout) s.period (K::Fs) := by
    rw [← hDeck]
    exact RankedAxisParameters.quotientReady w _ (rankedGuardCodes_full T w)
  obtain ⟨hne,hconn,hiff,hvol⟩ := s.ranked_polycube_decoded C hw W hpr hP
    (parameters_prime_le k m) K Fs hq hK hmem hall
  have hcount := rankedDeck_length T k m w
  rw [hDeck] at hcount
  have hX : X ≤ SlotParameters.stackTestCap P (rankedDeckCap k m ((radix m w)^k)) := by
    unfold X SlotParameters.stackTestCap
    gcongr
  have hsize := ranked_size_from_volume s.period_pos
    (Nat.div_mul_le_self _ _) (rfl : P = _) hX (rfl : H = _) (ranked_order_le s
      (parameters_fallback_le k m) (parameters_prime_le k m))
  rw [hU]
  exact ⟨hne,hconn,hiff,hvol.trans hsize⟩

end
end TranslationTiling.Compiler.Size
