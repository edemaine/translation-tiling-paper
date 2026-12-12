import TranslationTiling.SudokuArithmetic.EightPatchCertificate

namespace TranslationTiling.Sudoku.EightPatch
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

eight_patch_certificate 5
  (include_str "Certificates/eightpatch5.cnf")
  (include_str "Certificates/eightpatch5.lrat")

end TranslationTiling.Sudoku.EightPatch
