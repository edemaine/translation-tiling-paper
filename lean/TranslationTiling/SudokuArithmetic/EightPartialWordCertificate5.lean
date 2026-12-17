import TranslationTiling.SudokuArithmetic.EightPartialWordSoundness
import TranslationTiling.SudokuArithmetic.NinePatchCertificate

namespace TranslationTiling.Sudoku.EightPartialWord
open Mathlib.Tactic
open Lean Elab Meta

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def codes5 : List ℕ := [
  32, 34, 57, 81, 98, 123, 137, 146, 153, 180, 185, 201, 203, 229, 230, 274, 276, 301, 335, 360, 415,
  440, 454, 470, 479, 509, 526, 545, 552, 595, 602, 665, 678, 715, 731, 745, 754, 760, 770, 900, 1002,
  1005, 1021, 1133, 1340, 1351, 1353, 1379, 1392, 1501, 1503, 1675, 1710, 1753, 1800, 1902, 1904,
  1935, 1943, 1957, 2002, 2075, 2200, 2252, 2376, 2390, 2521, 2549, 2560, 2570, 2577, 2725, 2753,
  2759, 2766, 2950, 2975, 3147, 3149, 3181, 3198, 3209, 3240, 3300, 3425, 3454, 3503, 3635, 3754,
  3760, 3825, 4400, 5021, 5125, 5375, 5650, 6125, 6272, 6277, 6288, 6303, 6304, 6330, 6600, 6628,
  6637, 6778, 6850, 6904, 6990, 7000, 7125, 7525, 7565, 8002, 8126, 8140, 8203, 8751, 8765, 9383,
  9414, 9445, 9451, 9452, 9478, 9525, 9602, 9627, 9630, 9760, 9775, 9800, 9885, 10004, 10629, 11015,
  11350, 11515, 12375, 12506, 12508, 12535, 12554, 12571, 12582, 12640, 12752, 12754, 13075, 13225,
  13510, 13803, 14250, 14450, 14475, 15015, 15145, 15510]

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
