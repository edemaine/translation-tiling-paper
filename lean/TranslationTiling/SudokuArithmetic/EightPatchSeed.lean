import TranslationTiling.SudokuArithmetic.EightPartialWordCertificate7
import TranslationTiling.SudokuArithmetic.EightPartialWordCertificate5
import TranslationTiling.SudokuArithmetic.NinePatchCertificate

namespace TranslationTiling.Sudoku.EightPatch
open Mathlib.Tactic
open Lean Elab Meta
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- Horizontal rows on both boards retain the full two-digit rule. -/
def horizontal (p : Nat) : Sat.Fmla :=
  (List.range 19).flatMap fun y =>
    (if p=5 then EightPartialWord.cover5 else EightPartialWord.cover7).map fun pat =>
      pat.map fun iv => .neg (cell p iv.1 y iv.2)

def initial (p : Nat) := seedTests p ++ horizontal p

elab "six_seed_certificate " p:num ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let p := p.getNat
  unless p=5 || p=7 do throwError "expected prime 5 or 7"
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let cnf ← unsafe Term.evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe Term.evalTerm String (mkConst ``String) lrat
    let pf ← NinePatch.namedFromLRAT cnf lrat (ns ++ Name.mkSimple s!"seed{p}")
    let type := mkApp2 (mkConst ``Sat.Fmla.proof)
      (mkApp2 (mkConst ``formula) (mkNatLit p) (mkApp (mkConst ``initial) (mkNatLit p))) (Sat.buildClause #[])
    addDecl <| Declaration.thmDecl {
      name := ns ++ Name.mkSimple s!"seed{p}_unsat", levelParams := [], type, value := pf }
