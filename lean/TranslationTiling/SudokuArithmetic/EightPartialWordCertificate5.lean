import TranslationTiling.SudokuArithmetic.EightPartialWordSoundness
import TranslationTiling.SudokuArithmetic.NinePatchCertificate

namespace TranslationTiling.Sudoku.EightPartialWord
open Mathlib.Tactic
open Lean Elab Meta

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def codes5 : List ℕ := [
  41, 64, 74, 98, 118, 123, 137, 165, 180, 229, 230, 267, 272, 276, 335, 360, 415, 479, 522, 552, 652,
  678, 770, 1005, 1258, 1263, 1280, 1305, 1346, 1351, 1392, 1800, 1892, 1897, 1935, 1951, 2025, 2255,
  2260, 2508, 2530, 2560, 2570, 2576, 2577, 2610, 2725, 2975, 3005, 3015, 3141, 3252, 3325, 4125,
  6315, 6400, 6525, 6770, 6880, 6885, 7625, 8751, 9640, 9850, 9950, 9975, 10375, 12512, 12529, 12570,
  12850, 12878, 13625, 14875, 15075, 15636, 15677, 15694, 15745, 15753, 16254, 16325, 16890, 17625,
  18002, 18379, 19000, 25631, 31259, 31268, 31269, 31272, 31303, 31330, 31358, 31376, 31501, 33203,
  34395, 34400, 35637, 38000, 44250, 46887, 46896, 47143, 47275, 47378, 47379, 47510, 47575, 48129,
  48200, 48755, 48850, 48878, 49750, 50125, 50390, 53128, 56375, 62513, 62519, 62535, 62590, 62601,
  63025, 63075, 63130, 63250, 64380, 65145, 65379, 68800, 75010, 78143, 78149, 78160, 78170, 78176,
  78177, 78325, 78380, 78575, 78725, 78850, 79425, 81353, 81765, 84475, 90626, 90640, 91875, 94250,
  95625, 109400, 125625, 126875, 131254, 150000, 156268, 156285, 156315, 156352, 156354, 156504,
  156505, 156700, 156760, 157575, 158129, 158763, 159400, 159875, 165650, 165675, 168125, 168751,
  168770, 171876, 171895, 180630, 187875, 188125, 203128, 203175, 218800, 225626, 234399, 234401,
  234403, 234428, 234460, 234501, 234675, 234751, 234752, 234975, 235025, 235125, 236264, 236750,
  237550, 240875, 246300, 247000, 250025, 250075, 265627, 266875, 271875, 281254, 281350, 296880,
  306271, 312506, 312578, 312579, 312605, 312615, 312754, 312800, 312890, 312895, 313128, 313129,
  313625, 313760, 313770, 314377, 314875, 315025, 315725, 315900, 318755, 321877, 321900, 325027,
  328126, 331250, 343752, 356263, 375050, 376250]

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
