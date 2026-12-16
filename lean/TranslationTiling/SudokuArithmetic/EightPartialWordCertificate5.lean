import TranslationTiling.SudokuArithmetic.EightPartialWordSoundness
import TranslationTiling.SudokuArithmetic.NinePatchCertificate

namespace TranslationTiling.Sudoku.EightPartialWord
open Mathlib.Tactic
open Lean Elab Meta

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def codes5 : List ℕ := [
  153, 185, 205, 226, 268, 327, 352, 403, 428, 490, 605, 615, 647, 745, 800, 850, 880, 901, 1128,
  1129, 1269, 1280, 1285, 1304, 1351, 1353, 1425, 1505, 1626, 1760, 1892, 1897, 1904, 1970, 1990,
  1995, 2005, 2015, 2508, 2512, 2560, 2576, 2895, 2950, 3025, 3075, 3201, 3209, 3377, 3575, 3825,
  4000, 4131, 4250, 4390, 5650, 5729, 6268, 6277, 6330, 6340, 6395, 6400, 6515, 8160, 8203, 8230,
  8755, 8765, 9434, 9435, 9445, 9492, 9510, 9675, 9880, 10075, 10700, 11500, 12250, 12513, 12530,
  12571, 12590, 12603, 12629, 12800, 12850, 12880, 13005, 14750, 15001, 15125, 15274, 15375, 15636,
  15637, 15646, 15665, 15703, 15729, 15752, 15754, 15900, 16005, 16015, 16150, 16260, 16270, 16879,
  17575, 18225, 18770, 18800, 20625, 21925, 23125, 25125, 26252, 26878, 28625, 31274, 31276, 31277,
  31301, 31328, 31335, 31360, 31370, 31377, 31675, 31800, 31879, 31900, 32503, 32520, 33200, 33375,
  34000, 34500, 37600, 38125, 40630, 40643, 46881, 46915, 46927, 46940, 46954, 46979, 47025, 47075,
  47135, 47251, 47378, 47875, 48500, 48755, 48760, 49450, 49475, 50020, 53137, 53145, 56275, 56750,
  59450, 59875, 62526, 62552, 62554, 62610, 62725, 62754, 62950, 62975, 63050, 63150, 63753, 63762,
  63770, 64376, 64750, 64875, 65635, 65648, 68125, 69000, 69250, 74375, 75002, 75075, 75250]

def cover5 : List Pattern := codes5.map (decode 5)

elab "check_eight_partial_word_5" cnf:term:max ppSpace lrat:term:max : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let cnf ← unsafe Term.evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe Term.evalTerm String (mkConst ``String) lrat
    let name := ns ++ Name.mkSimple "eightPartial5"
    let pf ← NinePatch.namedFromLRAT cnf lrat name
    let type := mkApp2 (mkConst ``Sat.Fmla.proof)
      (mkApp2 (mkConst ``formula) (mkNatLit 5) (mkConst ``cover5)) (Sat.buildClause #[])
    addDecl <| Declaration.thmDecl {
      name := name ++ Name.mkSimple "unsat", levelParams := [], type, value := pf }

check_eight_partial_word_5
  (include_str "Certificates/eightpartial5.cnf")
  (include_str "Certificates/eightpartial5.lrat")

theorem cover5_safe : cover5.all (fun p => (legal 5).all (clashes p)) = true := by
  decide +kernel

end TranslationTiling.Sudoku.EightPartialWord
