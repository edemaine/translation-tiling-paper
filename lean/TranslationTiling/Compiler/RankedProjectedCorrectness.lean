import TranslationTiling.Compiler.RankedAxisCorrectness
import TranslationTiling.Compiler.RankedAxisComputability
import TranslationTiling.Compiler.RankedAxisLogEstimates
import TranslationTiling.FiniteCompiler.Effective.ProjectedGuardMasks

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Effective FiniteCompiler.Packed
open FiniteCompiler.Packed.RankedAxisParameters FiniteCompiler.SharedCoordinates Compiler.Effective
open GuardedCompiler PairSmall RankedAxis
open scoped Classical
noncomputable section

local instance rankedProjectedFrame : SeedFrame := compactSeedFrame

private theorem flatMap_length_bound {A B : Type*} (xs : List A) (f : A → List B) (n : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length*n := by
  rw [List.length_flatMap]
  exact (listSumMap_le h).trans_eq (by simp)

private theorem rawProjectedQueries_length (T : LeanWang.TileSet)
    (out inc : List Sudoku.PairBoard.ColorPair) (d : ℕ) :
    (rawProjectedQueries T out inc d).length ≤ 72*d^2 := by
  have hG : guardTemplates.length = 72 := by
    simp only [guardTemplates,List.length_map,Finset.length_toList,Finset.card_univ,
      QueryPhase,Fintype.card_prod,Fintype.card_fin]
    rw [Fintype.card_congr pEquiv,Fintype.card_congr qEquiv]
    norm_num
  unfold rawProjectedQueries
  rw [← hG]
  apply flatMap_length_bound
  rintro ⟨j,s⟩ _
  apply (flatMap_length_bound _ _ d ?_).trans_eq (by simp [pow_two])
  intro a _
  simpa only [List.length_map,List.length_range] using
    List.length_filter_le (projectedFails T out inc j a) (List.range d)

/-- The same ranked compiler with separate indices for the two color-pair alphabets. -/
def compileRankedProjectedWith (T : LeanWang.TileSet)
    (out inc : List Sudoku.PairBoard.ColorPair) (k m w : ℕ) : Tile 3 :=
  let D := (radix m w)^k
  let guards := rankedGuardCodesFor (rawProjectedQueries T out inc D) k m w
  let deck := rankedDeckWithGuards guards k m w
  let P := primeCap m (2*k*m)
  quotientAssembly (((numericalOrder k m,P,SlotParameters.stackTestCap P deck.length),
    (numericalLows k m).prod,rankedRadius P m),deck)

private abbrev CompileArgs :=
  LeanWang.TileSet × List Sudoku.PairBoard.ColorPair × List Sudoku.PairBoard.ColorPair × ℕ × ℕ × ℕ

section
attribute [local irreducible] Primrec PrimrecPred Computable
attribute [local irreducible] compileRankedProjectedWith rawProjectedQueries rankedGuardCodesFor
  rankedDeckWithGuards primeCap RankedAxisParameters.numericalOrder numericalLows quotientAssembly radix

theorem compileRankedProjectedWith_computable :
    Computable (fun z : CompileArgs =>
      compileRankedProjectedWith z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  let k (z : CompileArgs) := z.2.2.2.1
  let m (z : CompileArgs) := z.2.2.2.2.1
  let w (z : CompileArgs) := z.2.2.2.2.2
  let D (z : CompileArgs) := (radix (m z) (w z))^k z
  let P (z : CompileArgs) := primeCap (m z) (2*k z*m z)
  let Q (z : CompileArgs) := rawProjectedQueries z.1 z.2.1 z.2.2.1 (D z)
  let G (z : CompileArgs) := rankedGuardCodesFor (Q z) (k z) (m z) (w z)
  let deck (z : CompileArgs) := rankedDeckWithGuards (G z) (k z) (m z) (w z)
  let X (z : CompileArgs) := SlotParameters.stackTestCap (P z) (deck z).length
  have hk : Primrec k := by unfold k; fun_prop
  have hm : Primrec m := by unfold m; fun_prop
  have hw : Primrec w := by unfold w; fun_prop
  have hparams : Primrec (fun z => (k z,m z,w z)) := hk.pair (hm.pair hw)
  have hD : Primrec D :=
    (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (RankedAxis.radix_primrec.comp (hm.pair hw)) hk
  have hQ : Primrec Q := rawProjectedQueries_primrec.comp
    (show Primrec (fun z : CompileArgs => (z.1,z.2.1,z.2.2.1,D z)) by fun_prop)
  have hG : Primrec G := rankedGuardCodesFor_primrec.comp (hQ.pair hparams)
  have hdeck : Primrec deck := rankedDeckWithGuards_primrec.comp (hG.pair hparams)
  have hp : Primrec P := primeCap_primrec.comp
    (hm.pair (show Primrec (fun z => 2*k z*m z) by fun_prop))
  have hh : Primrec (fun z => rankedRadius (P z) (m z)) :=
    Primrec.nat_max.comp (Primrec.const (fourValueRadius 0))
      ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hp (natMul (Primrec.const 11) hm))
  have hn := numericalOrder_primrec.comp (hk.pair hm)
  have hr := product_primrec.comp (numericalLows_primrec.comp (hk.pair hm))
  have hx : Primrec X :=
    Primrec.nat_max.comp (Primrec.const 2313) (Primrec.nat_max.comp hp (Primrec.list_length.comp hdeck))
  let args (z : CompileArgs) : GuardedAssemblyData :=
    (((RankedAxisParameters.numericalOrder (k z) (m z),P z,X z),(numericalLows (k z) (m z)).prod,
      rankedRadius (P z) (m z)),deck z)
  have hargs : Primrec args := ((hn.pair (hp.pair hx)).pair (hr.pair hh)).pair hdeck
  have h : Computable (quotientAssembly ∘ args) := quotientAssembly_computable.comp hargs.to_comp
  exact h.of_eq (by intro z; unfold Function.comp args compileRankedProjectedWith; rfl)

end

theorem compileRankedProjectedWith_correct (T : LeanWang.TileSet)
    (out inc : List Sudoku.PairBoard.ColorPair) (k m w : ℕ)
    (hw : w ≤ 3*m) (hpeak : w = peakWeight m) (hD : 0 < (radix m w)^k)
    (hT : 0 < T.length)
    (hOut : ∀ t : LeanWang.TileIn T, ∃ i : Fin ((radix m w)^k),
      pairAt out i.val = Sudoku.PairBoard.outgoing t.val)
    (hInc : ∀ t : LeanWang.TileIn T, ∃ i : Fin ((radix m w)^k),
      pairAt inc i.val = Sudoku.PairBoard.incoming t.val) :
    let F := compileRankedProjectedWith T out inc k m w
    F ≠ [] ∧ FaceConnected F ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles F) ∧
      scaledCubeCount F ≤ rankedEstimate k m := by
  let D := (radix m w)^k
  let t : LeanWang.WangTile := ⟨0,0,0,0⟩
  let C : Code [t] D := Packed.code [t] D (by simp) (Nat.succ_le_of_lt hD)
  let orig := Packed.code T T.length hT le_rfl
  let s := parameters k m
  let : DecidableEq (SharedCoordinates.Ambient s.layout) :=
    fun a b => Classical.propDecidable (a = b)
  let queries := rawProjectedQueries T out inc D
  let guards := rankedGuardCodesFor queries k m w
  let tests := projectedPatterns C T (fun i => pairAt out i.val) (fun i => pairAt inc i.val)
  let Fs := rankedTestsFor k m w guards
  let K := SlotParameters.numericalKernel (order s.layout) s.period
  let P := primeCap m (2*k*m)
  let H := rankedRadius P m
  let X := SlotParameters.stackTestCap P (K::Fs).length
  let : AlphabetFamily (system C) := alphabet C
  have hraw (raw : RawMask) : raw ∈ arithmeticMasks ++ queries ↔
      ∃ p ∈ tests, testMask C p = raw := rawProjectedMask_membership C T out inc raw
  have hpos (p : PartialTest (system C)) (hp : p ∈ tests) : Nonempty (PatternSupport C p) := by
    obtain ⟨i,hi,hm⟩ := projectedPatterns_has_arithmetic C T _ _ p hp
    exact ⟨.inl ⟨⟨i.val,hi⟩,hm⟩⟩
  have hMatch := ranked_tests_match_for C hw tests guards
    (fun p hp v => rankedGuardCodesFor_of_pattern C p queries
      ((hraw _).mpr ⟨p,hp,rfl⟩) (hpos p hp) v)
    (rankedGuardCodesFor_sound C queries tests (fun p => (hraw p).mp) hpos)
  obtain ⟨V⟩ := rankedWordArray_nonempty C hD
  have hbp := parameters_base_le m (2*k*m)
  have hpr := s.primeBound hbp (parameters_prime_le k m)
  have hP : 3 < P := (by decide : 3 < SlotParameters.slotBasePrimeCap).trans_le hbp
  have hK : K.toFinset.image (decodePoint s.layout) = productKernel s.layout := by
    rw [← s.numericalKernel_decodes]
    ext v
    simp only [Finset.mem_image,K]
  have hDeck : rankedDeckWithGuards guards k m w = K::Fs := by
    simp only [rankedDeckWithGuards,RankedAxisParameters.numericalOrder_eq,numericalPeriod_eq,
      K,Fs,s,rankedTestsFor]
  have hq : QuotientReady (order s.layout) s.period (K::Fs) := by
    rw [← hDeck]
    exact RankedAxisParameters.quotientReady w _ (rankedGuardCodesFor_full _ w)
  choose a ha using hOut
  choose b hb using hInc
  obtain ⟨hne,hconn,hiff,hvol⟩ := s.ranked_polycube_decoded_for C hw tests V
    (LeanWang.TilesPlane T)
    (fun ht => by
      obtain ⟨W,hs,hp⟩ := exists_projected_selection C (fun i : Fin D => pairAt out i.val)
        (fun i : Fin D => pairAt inc i.val) a b orig ha hb ht
      exact ⟨W,hs,fun p hp' x => hp x p hp'⟩)
    (fun W hs hp => projected_of_selection C T _ _ W hs hp)
    hpr hP (parameters_prime_le k m) K Fs hq hK hMatch.1 hMatch.2
  have hG : guards.length ≤ 2313+72*D^2*2^(2*k*m) := by
    unfold guards rankedGuardCodesFor
    simp only [List.length_append,List.length_map]
    rw [show arithmeticMasks.length = 2313 by decide +kernel]
    exact Nat.add_le_add_left ((flatMap_length_bound _ _ (2^(2*k*m))
      (by intro p _; simp)).trans (Nat.mul_le_mul_right _ (rawProjectedQueries_length T out inc D))) _
  have hcount := rankedDeckWithGuards_length guards k m w hG
  rw [hDeck] at hcount
  have hX : X ≤ SlotParameters.stackTestCap P (rankedDeckCap k m D) := by
    unfold X SlotParameters.stackTestCap
    gcongr
  have hX' : X ≤ SlotParameters.stackTestCap P (rankedDeckCap k m ((radix m (peakWeight m))^k)) := by
    simpa only [D,hpeak] using hX
  have hsize := ranked_size_from_volume s.period_pos (Nat.div_mul_le_self _ _)
    (rfl : P = _) hX' (rfl : H = _)
    (ranked_order_le s (parameters_fallback_le k m) (parameters_prime_le k m))
  have hU : compileRankedProjectedWith T out inc k m w =
      quotientAssembly (((order s.layout,P,X),s.period,H),K::Fs) := by
    change quotientAssembly (((numericalOrder k m,P,
      SlotParameters.stackTestCap P (rankedDeckWithGuards guards k m w).length),
      (numericalLows k m).prod,H),rankedDeckWithGuards guards k m w) = _
    rw [RankedAxisParameters.numericalOrder_eq,numericalPeriod_eq,hDeck]
  dsimp only
  rw [hU]
  exact ⟨hne,hconn,hiff,hvol.trans hsize⟩


/-- The logarithmic estimate depends on the common alphabet budget, independent
of the number of Wang tiles whose pair membership the mask tests. -/
theorem projected_large_bound (T : LeanWang.TileSet)
    (out inc : List Sudoku.PairBoard.ColorPair) (n : ℕ)
    (hn : 4 ≤ n) (hb : 48 ≤ axisInputLog n) (hT : 0 < T.length)
    (hout : ∀ t : LeanWang.TileIn T, ∃ i < n,
      pairAt out i = Sudoku.PairBoard.outgoing t.val)
    (hinc : ∀ t : LeanWang.TileIn T, ∃ i < n,
      pairAt inc i = Sudoku.PairBoard.incoming t.val) :
    let m := 7 * axisLengthParameter n
    let F := compileRankedProjectedWith T out inc (rankedDigits n m) m (peakWeight m)
    F ≠ [] ∧ FaceConnected F ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles F) ∧
      (scaledCubeCount F : ℝ) ≤ (n+4)^(4.607245*(Real.logb 2 (Real.logb 2 (n+4)) +
        Real.logb 2 (Real.logb 2 (Real.logb 2 (n+4))))+21) := by
  let m := 7 * axisLengthParameter n
  let k := rankedDigits n m
  let w := peakWeight m
  have hm : 0 < m := Nat.mul_pos (by decide) ((by decide : 0 < 1).trans_le (le_max_left ..))
  have hr := ranked_radix_one_lt hm
  have hcap : n ≤ (radix m w)^k := (Nat.le_pow_clog hr _).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  have hD : 0 < (radix m w)^k := pow_pos (lt_trans Nat.zero_lt_one hr) k
  obtain ⟨hne,hconn,hiff,hvol⟩ := compileRankedProjectedWith_correct T out inc k m w
    (peakWeight_le m) rfl hD hT
    (fun t => let ⟨i,hi,he⟩ := hout t; ⟨⟨i,hi.trans_le hcap⟩,he⟩)
    (fun t => let ⟨i,hi,he⟩ := hinc t; ⟨⟨i,hi.trans_le hcap⟩,he⟩)
  refine ⟨hne,hconn,hiff,?_⟩
  let x := (n : ℝ)+4
  let g := Real.logb 2 (Real.logb 2 x)
  have hx : 0 < x := by dsimp [x]; positivity
  have hp : 0 < (scaledCubeCount (compileRankedProjectedWith T out inc k m w) : ℝ) := by
    exact_mod_cast scaledCubeCount_pos hne
  change _ ≤ x^(4.607245*(g+Real.logb 2 g)+21)
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (Real.rpow_pos_of_pos hx _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hx]
  have h := (lg_mono hp (Nat.cast_le.mpr hvol)).trans (rankedEstimate_log hn hb)
  simpa only [x,g,mul_comm] using h

end
end TranslationTiling.Compiler.Size
