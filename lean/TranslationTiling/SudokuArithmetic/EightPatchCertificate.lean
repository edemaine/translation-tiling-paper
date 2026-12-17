import TranslationTiling.SudokuArithmetic.EightPatchFormula
import TranslationTiling.SudokuArithmetic.NinePatchCertificate

namespace TranslationTiling.Sudoku.EightPatch
open Mathlib.Tactic
open Lean Elab Meta
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

elab "eight_patch_certificate " p:num ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let p := p.getNat
  unless p=5 || p=7 do throwError "expected prime 5 or 7"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let cnf ← unsafe Term.evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe Term.evalTerm String (mkConst ``String) lrat
    let pf ← NinePatch.namedFromLRAT cnf lrat (ns ++ Name.mkSimple s!"patch{p}")
    let type := mkApp2 (mkConst ``Sat.Fmla.proof)
      (mkApp2 (mkConst ``formula) (mkNatLit p) (mkApp (mkConst ``pairTests) (mkNatLit p))) (Sat.buildClause #[])
    addDecl <| Declaration.thmDecl {
      name := ns ++ Name.mkSimple s!"patch{p}_unsat", levelParams := [], type, value := pf }
