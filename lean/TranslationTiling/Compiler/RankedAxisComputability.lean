import TranslationTiling.Compiler.RankedAxisDeckCode

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Packed FiniteCompiler.Packed.RankedAxisParameters
open FiniteCompiler.SharedCoordinates FiniteCompiler.Effective Compiler.Effective
open SlotParameters (numericalKernel_primrec numericalArithmeticLift_primrec)
set_option maxHeartbeats 2000000
attribute [local irreducible] Primrec PrimrecPred Computable
attribute [local irreducible] slotSearchCap slotPrimeAt primeAt RankedAxisParameters.numericalOrder
  arithmeticMasks arithmeticBaseline tailSeedTests rawGuardedMasks guardRows numericalGuard
  rankedReadCodes rankedGuardCodes rankedSeedCodes rankedActivationCodes rankedArithmeticCodes
  numericalActivation numericalMarkerMasks numericalFallbackMasks numericalAnchorMasks
  rankedDeckCodes RankedAxis.radix RankedAxis.numericalWord wangReadCodes primeCap quotientAssembly

private abbrev ReadArguments := ℕ × ℕ × ℕ × RawMask × ℕ
private abbrev ReadSlotIndex := (((ReadArguments × Bool) × ℕ) × ℕ) × ℕ
private abbrev ActIndex := ((ℕ × ℕ × ℕ) × Bool) × ℕ

private def indexedArithmetic (p : RawMask) : List ReadCode :=
  (AxisParameters.indexedLabels (List.range 18) (fun i => p.getD i none)).map
    (fun (i,j) => arithmeticReadCode i j)

private theorem indexedArithmetic_primrec : Primrec indexedArithmetic := by
  unfold indexedArithmetic AxisParameters.indexedLabels
  apply mapList
  · have hlabel : Primrec (fun z : RawMask × ℕ => z.1.getD z.2 none) :=
      (Primrec.list_getD none).comp Primrec.fst Primrec.snd
    have hpair : Primrec₂ (fun (z : RawMask × ℕ) (v : ℕ) => (z.2,v)) :=
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂
    exact (Primrec.listFilterMap (Primrec.const (List.range 18))
      (Primrec.option_map hlabel hpair).to₂)
  · exact arithmeticReadCode_primrec.comp Primrec.snd

private theorem rankedReadCodes_primrec :
    Primrec (fun z : ReadArguments => rankedReadCodes z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold rankedReadCodes
  apply appendList
  · exact indexedArithmetic_primrec.comp
      (show Primrec (fun z : ReadArguments => z.2.2.2.1) by fun_prop)
  apply flatMapList (Primrec.const [false,true])
  let col (z : ReadArguments × Bool) := if z.2 then (18:ℕ) else 19
  have hc : Primrec col := (Primrec.dom_bool fun a => if a then (18:ℕ) else 19).comp Primrec.snd
  let get (z : ReadArguments × Bool) := z.1.2.2.2.1.getD (col z) none
  have hg : Primrec get := (Primrec.list_getD none).comp (by fun_prop) hc
  have hb : Primrec (fun p : (ReadArguments × Bool) × ℕ =>
      (List.range p.1.1.1).flatMap fun d =>
        (List.range p.1.1.2.1).flatMap fun i =>
          let row := SlotParameters.wangCode p.1.1.1 p.1.1.2.1 p.1.2 d i
          let base := RankedAxis.radix p.1.1.2.1 p.1.1.2.2.1
          let state := RankedAxis.numericalWord p.1.1.2.1 p.1.1.2.2.1 (p.2/base^d%base) i
          wangReadCodes p.1.1.1 p.1.1.2.1 row state (decide (p.1.1.2.2.2.2/2^row%2 = 1))) := by
    refine flatMapList (show Primrec (fun p : (ReadArguments × Bool) × ℕ => List.range p.1.1.1) by fun_prop) ?_
    refine flatMapList (show Primrec (fun p : ((ReadArguments × Bool) × ℕ) × ℕ =>
      List.range p.1.1.1.2.1) by fun_prop) ?_
    have hk : Primrec (fun p : ReadSlotIndex => p.1.1.1.1.1) := by fun_prop
    have hm : Primrec (fun p : ReadSlotIndex => p.1.1.1.1.2.1) := by fun_prop
    have hg : Primrec (fun p : ReadSlotIndex => p.1.1.1.2) := by fun_prop
    have hw : Primrec (fun p : ReadSlotIndex => p.1.1.1.1.2.2.1) := by fun_prop
    have hd : Primrec (fun p : ReadSlotIndex => p.1.2) := by fun_prop
    have hi : Primrec (fun p : ReadSlotIndex => p.2) := Primrec.snd
    have hv : Primrec (fun p : ReadSlotIndex => p.1.1.1.1.2.2.2.2) := by fun_prop
    have ha : Primrec (fun p : ReadSlotIndex => p.1.1.2) := by fun_prop
    have hr := AxisParameters.wangCode_primrec.comp (hk.pair (hm.pair (hg.pair (hd.pair hi))))
    have hD := RankedAxis.radix_primrec.comp (hm.pair hw)
    have had := Primrec.nat_mod.comp (Primrec.nat_div.comp ha ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hD hd)) hD
    have hs := RankedAxis.numericalWord_primrec.comp (hm.pair (hw.pair (had.pair hi)))
    have hbit := Primrec.nat_mod.comp
      (Primrec.nat_div.comp hv ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (Primrec.const 2) hr)) (Primrec.const 2)
    have hshort := (equalValues hbit (Primrec.const 1)).decide
    exact wangReadCodes_primrec.comp (hk.pair (hm.pair (hr.pair (hs.pair hshort))))
  exact (Primrec.option_getD.comp (Primrec.option_map hg hb.to₂) (Primrec.const [])).of_eq (by
    intro z
    unfold get col
    cases h : z.1.2.2.2.1.getD (if z.2 then (18:ℕ) else 19) none <;>
      simp only [h, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some])

private abbrev DeckArgs := LeanWang.TileSet × ℕ × ℕ × ℕ

private abbrev QueryArgs := List RawMask × ℕ × ℕ × ℕ

theorem rankedGuardCodesFor_primrec :
    Primrec (fun z : QueryArgs => rankedGuardCodesFor z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold rankedGuardCodesFor
  apply appendList
  · apply mapList (Primrec.const arithmeticMasks)
    have ha : Primrec (fun z : QueryArgs × RawMask =>
      rankedReadCodes z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2 0) := rankedReadCodes_primrec.comp
        (show Primrec (fun z : QueryArgs × RawMask =>
          (z.1.2.1,z.1.2.2.1,z.1.2.2.2,z.2,0)) by fun_prop)
    exact numericalGuard_primrec.comp
      ((by fun_prop : Primrec (fun z : QueryArgs × RawMask => z.1.2.1)).pair
        ((by fun_prop : Primrec (fun z : QueryArgs × RawMask => z.1.2.2.1)).pair ha))
  · refine flatMapList Primrec.fst ?_
    refine mapList (show Primrec (fun z : QueryArgs × RawMask => List.range (2^(2*z.1.2.1*z.1.2.2.1))) by fun_prop) ?_
    have ha : Primrec (fun z : (QueryArgs × RawMask) × ℕ =>
      rankedReadCodes z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.1.2 z.2) :=
        rankedReadCodes_primrec.comp
          (show Primrec (fun z : (QueryArgs × RawMask) × ℕ =>
            (z.1.1.2.1,z.1.1.2.2.1,z.1.1.2.2.2,z.1.2,z.2)) by fun_prop)
    exact numericalGuard_primrec.comp
      ((by fun_prop : Primrec (fun z : (QueryArgs × RawMask) × ℕ => z.1.1.2.1)).pair
        ((by fun_prop : Primrec (fun z : (QueryArgs × RawMask) × ℕ => z.1.1.2.2.1)).pair ha))

@[fun_prop] private theorem rankedGuardCodes_primrec :
    Primrec (fun z : DeckArgs => rankedGuardCodes z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let D (z : DeckArgs) := RankedAxis.radix z.2.2.1 z.2.2.2
  have hD : Primrec D := RankedAxis.radix_primrec.comp (by fun_prop)
  have hk : Primrec (fun z : DeckArgs => z.2.1) := by fun_prop
  have hraw : Primrec (fun z : DeckArgs => rawGuardedMasks z.1 ((D z)^z.2.1)) :=
    rawGuardedMasks_primrec.comp (Primrec.fst.pair ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hD hk))
  have hq := Primrec.list_drop.comp (Primrec.const arithmeticMasks.length) hraw
  exact (rankedGuardCodesFor_primrec.comp (hq.pair Primrec.snd)).of_eq
    (by intro z; unfold rankedGuardCodesFor rankedGuardCodes; rfl)

@[fun_prop] private theorem rankedSeedCodes_primrec :
    Primrec (fun z : ℕ × ℕ => rankedSeedCodes z.1 z.2) := by
  unfold rankedSeedCodes
  apply mapList (Primrec.const (tailSeedTests 0))
  have h : Primrec (fun z : (ℕ × ℕ) × GuardedAssignments =>
      z.2.reverse.map (fun i => arithmeticReadCode i.1 i.2)) :=
    mapList (Primrec.list_reverse.comp Primrec.snd) (arithmeticReadCode_primrec.comp Primrec.snd)
  exact numericalGuard_primrec.comp
    ((Primrec.fst.comp Primrec.fst).pair ((Primrec.snd.comp Primrec.fst).pair h))

@[fun_prop] private theorem capWeight_primrec :
    Primrec (fun z : ℕ × ℕ => numericalCapWeight z.1 z.2) := by
  unfold numericalCapWeight
  have hstep : Primrec (fun p : List ℕ × (ℕ × ℕ) => p.2.1+p.2.2) := by fun_prop
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const (0:ℕ)) hstep.to₂
  have hs : Primrec (List.sum : List ℕ → ℕ) := h.of_eq (by intro l; induction l <;> simp_all)
  exact hs.comp (mapList (by fun_prop) (by fun_prop))

@[fun_prop] private theorem rankedActivationCodes_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => rankedActivationCodes z.1 z.2.1 z.2.2) := by
  unfold rankedActivationCodes
  dsimp only
  apply flatMapList (Primrec.const [false,true])
  apply flatMapList (by fun_prop)
  have hp : PrimrecPred (fun z : ActIndex × ℕ => numericalCapWeight z.1.1.1.2.1 z.2 < z.1.1.1.2.2) :=
    Primrec.nat_lt.comp
      (capWeight_primrec.comp (show Primrec (fun z : ActIndex × ℕ => (z.1.1.1.2.1,z.2)) by fun_prop))
      (show Primrec (fun z : ActIndex × ℕ => z.1.1.1.2.2) by fun_prop)
  apply mapList (filterList (p := fun z : ActIndex => fun c => numericalCapWeight z.1.1.2.1 c < z.1.1.2.2) (by fun_prop) hp)
  exact numericalActivation_primrec.comp
    (show Primrec (fun z : ActIndex × ℕ => (z.1.1.1.1,z.1.1.1.2.1,z.1.1.2,z.1.2,z.2)) by fun_prop)

@[fun_prop] private theorem rankedExtraLows_primrec :
    Primrec (fun z : ℕ × ℕ => rankedExtraLows z.1 z.2) := by
  unfold rankedExtraLows
  apply mapList (by fun_prop)
  exact Primrec.fst.comp (numericalRow_primrec.comp (show Primrec
    (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.1.2,20+z.2)) by fun_prop))

@[fun_prop] private theorem rankedArithmeticCodes_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => rankedArithmeticCodes z.1 z.2.1 z.2.2) := by
  unfold rankedArithmeticCodes
  apply mapList (Primrec.const arithmeticBaseline)
  exact numericalArithmeticLift_primrec.comp
    (show Primrec (fun z : (ℕ × ℕ × ℕ) × CyclicTile =>
      ((z.1.1,order (fourValueLayout 0),rankedExtraLows z.1.2.1 z.1.2.2),z.2)) by fun_prop)

theorem rankedDeckWithGuards_primrec :
    Primrec (fun z : List CyclicTile × ℕ × ℕ × ℕ => rankedDeckWithGuards z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold rankedDeckWithGuards
  dsimp only
  apply consList
  · exact numericalKernel_primrec.comp
      (show Primrec (fun z : List CyclicTile × ℕ × ℕ × ℕ =>
        (RankedAxisParameters.numericalOrder z.2.1 z.2.2.1,(numericalLows z.2.1 z.2.2.1).prod)) by
        have h := product_primrec.comp (numericalLows_primrec.comp
          (show Primrec (fun z : List CyclicTile × ℕ × ℕ × ℕ => (z.2.1,z.2.2.1)) by fun_prop))
        fun_prop)
  · have hArgs : Primrec (fun z : List CyclicTile × ℕ × ℕ × ℕ => (z.2.1,z.2.2.1)) := by fun_prop
    have hN := numericalOrder_primrec.comp hArgs
    have hk : Primrec (fun z : List CyclicTile × ℕ × ℕ × ℕ => z.2.1) := by fun_prop
    have hm : Primrec (fun z : List CyclicTile × ℕ × ℕ × ℕ => z.2.2.1) := by fun_prop
    have h := hN.pair (hk.pair hm)
    have ha := rankedArithmeticCodes_primrec.comp h
    have hb := numericalAnchorMasks_primrec.comp h
    have hc := numericalMarkerMasks_primrec.comp h
    have hd := numericalFallbackMasks_primrec.comp h
    exact appendList (appendList (appendList (appendList (appendList (appendList ha hb) hc) hd)
      (rankedActivationCodes_primrec.comp Primrec.snd))
        (rankedSeedCodes_primrec.comp hArgs)) Primrec.fst

@[fun_prop] private theorem rankedDeckCodes_primrec :
    Primrec (fun z : DeckArgs => rankedDeckCodes z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  (rankedDeckWithGuards_primrec.comp (rankedGuardCodes_primrec.pair Primrec.snd)).of_eq
    (by intro z; unfold rankedDeckWithGuards rankedDeckCodes; rfl)

theorem rankedWidth_primrec : Primrec (fun n : ℕ => 7*axisLengthParameter n) := by
  unfold axisLengthParameter
  have h := natLog_primrec 2 (by decide)
  fun_prop

theorem rankedDigits_primrec :
    Primrec (fun z : ℕ × ℕ => rankedDigits z.1 z.2) := by
  unfold rankedDigits
  have h : Primrec (fun z : ℕ × ℕ => (z.2,RankedAxis.peakWeight z.2)) := by fun_prop
  have hD := RankedAxis.radix_primrec.comp h
  have hc := clog_primrec.comp (hD.pair Primrec.fst)
  fun_prop

theorem compileRankedAxis_computable : Computable compileRankedAxis := by
  let m (T : LeanWang.TileSet) := 7*axisLengthParameter T.length
  let k (T : LeanWang.TileSet) := rankedDigits T.length (m T)
  let w (T : LeanWang.TileSet) := RankedAxis.peakWeight (m T)
  let P (T : LeanWang.TileSet) := primeCap (m T) (2*k T*m T)
  let H (T : LeanWang.TileSet) := rankedRadius (P T) (m T)
  let N (T : LeanWang.TileSet) := RankedAxisParameters.numericalOrder (k T) (m T)
  let R (T : LeanWang.TileSet) := (numericalLows (k T) (m T)).prod
  let deck (T : LeanWang.TileSet) := rankedDeckCodes T (k T) (m T) (w T)
  let X (T : LeanWang.TileSet) := SlotParameters.stackTestCap (P T) (deck T).length
  have hm : Primrec m := rankedWidth_primrec.comp Primrec.list_length
  have hk : Primrec k := rankedDigits_primrec.comp (Primrec.list_length.pair hm)
  have hw : Primrec w := RankedAxis.peakWeight_primrec.comp hm
  have hs : Primrec (fun T : LeanWang.TileSet => 2*k T*m T) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) hm
  have hp : Primrec P := primeCap_primrec.comp (hm.pair hs)
  have hExp := Primrec.nat_mul.comp (Primrec.const 11) hm
  have hh : Primrec H := Primrec.nat_max.comp (Primrec.const (fourValueRadius 0)) ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp hp hExp)
  have hn : Primrec N := numericalOrder_primrec.comp (hk.pair hm)
  have hr : Primrec R := product_primrec.comp (numericalLows_primrec.comp (hk.pair hm))
  have hd : Primrec deck := rankedDeckCodes_primrec.comp (Primrec.id.pair (hk.pair (hm.pair hw)))
  have hx : Primrec X :=
    Primrec.nat_max.comp (Primrec.const 2313) (Primrec.nat_max.comp hp (Primrec.list_length.comp hd))
  let args (T : LeanWang.TileSet) : GuardedAssemblyData := (((N T,P T,X T),R T,H T),deck T)
  have hargs : Primrec args := ((hn.pair (hp.pair hx)).pair (hr.pair hh)).pair hd
  have h : Computable (quotientAssembly ∘ args) := quotientAssembly_computable.comp hargs.to_comp
  have he (T : LeanWang.TileSet) : (quotientAssembly ∘ args) T = compileRankedAxis T := rfl
  exact h.of_eq he

end TranslationTiling.Compiler.Size
