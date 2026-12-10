import TranslationTiling.FiniteCompiler.Effective.QuotientAssembly
import TranslationTiling.Compiler.RankedAxisEstimate
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalActivation
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalGuards
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalDependencies
import TranslationTiling.FiniteCompiler.Effective.AxisSlotNumericalDeck

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed FiniteCompiler.Packed.RankedAxisParameters
open FiniteCompiler FiniteCompiler.SharedCoordinates FiniteCompiler.Effective Compiler.Effective
noncomputable section

def rankedReadCodes (k m w : ℕ) (p : RawMask) (short : ℕ) : List ReadCode :=
  (AxisParameters.indexedLabels (List.range 18) (fun i => p.getD i none)).map
      (fun (i,j) => arithmeticReadCode i j) ++
    [false,true].flatMap fun g =>
      match p.getD (if g then 18 else 19) none with
      | none => []
      | some a =>
        (List.range k).flatMap fun d =>
          (List.range m).flatMap fun i =>
            let row := SlotParameters.wangCode k m g d i
            let base := RankedAxis.radix m w
            let state := RankedAxis.numericalWord m w (a/base^d%base) i
            wangReadCodes k m row state (decide (short/2^row%2 = 1))

def rankedGuardCodesFor (queries : List RawMask) (k m w : ℕ) : List CyclicTile :=
  (arithmeticMasks.map fun p => numericalGuard k m (rankedReadCodes k m w p 0)) ++
    queries.flatMap fun p =>
      (List.range (2^(2*k*m))).map fun v => numericalGuard k m (rankedReadCodes k m w p v)

def rankedGuardCodes (T : LeanWang.TileSet) (k m w : ℕ) : List CyclicTile :=
  (arithmeticMasks.map fun p => numericalGuard k m (rankedReadCodes k m w p 0)) ++
    ((rawGuardedMasks T ((RankedAxis.radix m w)^k)).drop arithmeticMasks.length).flatMap fun p =>
      (List.range (2^(2*k*m))).map fun v => numericalGuard k m (rankedReadCodes k m w p v)

def rankedSeedCodes (k m : ℕ) : List CyclicTile :=
  (tailSeedTests 0).map fun p => numericalGuard k m (p.reverse.map fun (i,a) => arithmeticReadCode i a)

def rankedActivationCodes (k m w : ℕ) : List CyclicTile :=
  let caps := (List.range (5^m)).filter fun c => decide (numericalCapWeight m c < w)
  [false,true].flatMap fun g =>
    (List.range k).flatMap fun d => caps.map (numericalActivation k m g d)

def rankedExtraLows (k m : ℕ) : List ℕ :=
  (List.range (2*(2*k*m)+8*m)).map fun i => (numericalRow k m (20+i)).1

def rankedArithmeticCodes (N k m : ℕ) : List CyclicTile :=
  arithmeticBaseline.map
    (SlotParameters.numericalArithmeticLift N (order (fourValueLayout 0)) (rankedExtraLows k m))

def rankedDeckWithGuards (guards : List CyclicTile) (k m w : ℕ) : List CyclicTile :=
  let N := numericalOrder k m
  SlotParameters.numericalKernel N (numericalLows k m).prod ::
    (rankedArithmeticCodes N k m ++ numericalAnchorMasks N k m ++ numericalMarkerMasks N k m ++
      numericalFallbackMasks N k m ++ rankedActivationCodes k m w ++ rankedSeedCodes k m ++ guards)

def rankedDeckCodes (T : LeanWang.TileSet) (k m w : ℕ) : List CyclicTile :=
  let N := numericalOrder k m
  SlotParameters.numericalKernel N (numericalLows k m).prod ::
    (rankedArithmeticCodes N k m ++ numericalAnchorMasks N k m ++ numericalMarkerMasks N k m ++
      numericalFallbackMasks N k m ++ rankedActivationCodes k m w ++ rankedSeedCodes k m ++
        rankedGuardCodes T k m w)

def compileRankedAxis (T : LeanWang.TileSet) : Tile 3 :=
  let m := 7*axisLengthParameter T.length
  let k := rankedDigits T.length m
  let w := RankedAxis.peakWeight m
  let P := primeCap m (2*k*m)
  let H := rankedRadius P m
  let N := numericalOrder k m
  let deck := rankedDeckCodes T k m w
  let X := SlotParameters.stackTestCap P deck.length
  quotientAssembly (((N,P,X),(numericalLows k m).prod,H),deck)

end
end TranslationTiling.Compiler.Size
