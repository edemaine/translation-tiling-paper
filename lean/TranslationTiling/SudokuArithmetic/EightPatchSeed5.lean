import TranslationTiling.SudokuArithmetic.EightPatchSeed

namespace TranslationTiling.Sudoku.EightPatch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

six_seed_certificate 5
  (include_str "Certificates/sixseed5.cnf")
  (include_str "Certificates/sixseed5.lrat")

end TranslationTiling.Sudoku.EightPatch
