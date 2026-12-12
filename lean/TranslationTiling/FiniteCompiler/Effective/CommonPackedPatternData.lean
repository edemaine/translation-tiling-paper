import TranslationTiling.FiniteCompiler.EightGuardedSystem
import TranslationTiling.FiniteCompiler.Effective.PackedPatternData
import TranslationTiling.FiniteCompiler.PackedCompiler
import TranslationTiling.FiniteCompiler.Effective.GuardedNumericalCorrect
import TranslationTiling.FiniteCompiler.Effective.BitCode

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler.Effective
open Effective
open EightSmall (rawSelection digits queryLabels Units5 Units7)
open scoped Classical

attribute [local fun_prop] LeanWang.WangTile.n_primrec LeanWang.WangTile.s_primrec
  LeanWang.WangTile.e_primrec LeanWang.WangTile.w_primrec

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

local instance packedPatternDataPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance packedPatternDataPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev RawMask := List (Option ℕ)

/-- The arithmetic-only patterns do not depend on Wang tiles. -/
def arithmeticMasks : List RawMask :=
  (Sudoku.EightPartialWord.codes5.map (fun m =>
    List.ofFn (rawSelection (d:=1) (digits 5 m) (fun _ => none) (fun _ => none)))) ++
  (Sudoku.EightPartialWord.codes7.map (fun m =>
    List.ofFn (rawSelection (d:=1) (fun _ => none) (digits 7 m) (fun _ => none))))

abbrev QueryPhase := Fin 3 × Units5 × Units7

/-- Each mask starts with the arithmetic symbols that identify its query type. -/
def guardTemplates : List (ℕ × RawMask) :=
  (Finset.univ : Finset QueryPhase).toList.map fun z =>
    (z.1.val, (List.ofFn (rawSelection (d:=1) (queryLabels 5 z.1 z.2.1)
      (queryLabels 7 z.1 z.2.2) (fun _ => none))).take 16)

open Packed (rawBadQuery rawBadQuery_primrec)

def rawGuardedMasks (T : LeanWang.TileSet) (D : ℕ) : List RawMask :=
  let fill := T.getD 0 ⟨0,0,0,0⟩
  arithmeticMasks ++ guardTemplates.flatMap fun (j,s) =>
    (List.range D).flatMap fun a =>
      ((List.range D).filter (fun b => decide (rawBadQuery j (T.getD a fill) (T.getD b fill)))).map
        fun b => s ++ [some a,some b]

@[local fun_prop] private theorem variableListDefault {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → ℕ} {d : α → β}
    (hf : Primrec f) (hg : Primrec g) (hd : Primrec d) :
    Primrec (fun z => (f z).getD (g z) (d z)) :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp hf hg) hd).of_eq
    (fun _ => List.getD_eq_getElem?_getD.symm)

private abbrev MaskContext := (LeanWang.TileSet × ℕ) × (ℕ × RawMask)
private abbrev MaskRow := MaskContext × ℕ

theorem rawGuardedMasks_primrec :
    Primrec (fun z : LeanWang.TileSet × ℕ => rawGuardedMasks z.1 z.2) := by
  unfold rawGuardedMasks
  apply appendList (Primrec.const arithmeticMasks)
  apply flatMapList (Primrec.const guardTemplates)
  change Primrec (fun z : MaskContext =>
    (List.range z.1.2).flatMap fun a =>
      ((List.range z.1.2).filter (fun b =>
        decide (rawBadQuery z.2.1 (z.1.1.getD a (z.1.1.getD 0 ⟨0,0,0,0⟩))
          (z.1.1.getD b (z.1.1.getD 0 ⟨0,0,0,0⟩))))).map
            fun b => z.2.2 ++ [some a,some b])
  apply flatMapList (show Primrec (fun z : MaskContext => List.range z.1.2) by fun_prop)
  have htest : PrimrecPred (fun z : MaskRow × ℕ =>
      rawBadQuery z.1.1.2.1 (z.1.1.1.1.getD z.1.2 (z.1.1.1.1.getD 0 ⟨0,0,0,0⟩))
        (z.1.1.1.1.getD z.2 (z.1.1.1.1.getD 0 ⟨0,0,0,0⟩))) :=
    rawBadQuery_primrec.comp (show Primrec (fun z : MaskRow × ℕ =>
      (z.1.1.2.1,z.1.1.1.1.getD z.1.2 (z.1.1.1.1.getD 0 ⟨0,0,0,0⟩),
        z.1.1.1.1.getD z.2 (z.1.1.1.1.getD 0 ⟨0,0,0,0⟩))) by fun_prop)
  apply mapList (filterList (show Primrec (fun z : MaskRow => List.range z.1.1.2) by fun_prop) htest)
  fun_prop


end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
