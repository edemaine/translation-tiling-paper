import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalRows
import TranslationTiling.FiniteCompiler.Effective.RankedAxisWords
import TranslationTiling.FiniteCompiler.Effective.AxisSlotNumericalGuards

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open Compiler Compiler.Effective FiniteCompiler.Effective

/-- The exit and optional first read each have two observed moduli.
The two move lists give the rows affected by the predecessor and by the first read. -/
abbrev ReadCode := (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)

abbrev MoveCode := ℕ × ℕ × ℕ × ℕ

def guardMoves (cycle : List ReadCode) : List MoveCode :=
  let len := cycle.length
  let default : ReadCode := ((1,1),(1,1),[],[])
  (List.range len).flatMap fun j =>
    let cur := cycle.getD j default
    let pred := cycle.getD ((j+len-1)%len) default
    (cur.2.2.1.map fun (i,h) => (i,pred.1.1,pred.1.2,h)) ++
      (cur.2.2.2.map fun (i,h) => (i,cur.2.1.1,cur.2.1.2,h))

def arithmeticReadCode (i j : ℕ) : ReadCode :=
  let rs := fourValueRows 0
  ((sharedObservedA rs i,rowB rs i),(1,1),[(i,rowR rs i / (rowDigits rs i).getD j 0)],[])

/-- Every occupied slot supplies one block. The long read has a second
displacement triggered by the dedicated marker. -/
def wangReadCodes (k m row state : ℕ) (short : Bool) : List ReadCode :=
  let first := 20+2*row
  let p (j : ℕ) : ℕ × ℕ := (1,primeAt k m row j)
  let single (j : ℕ) (moves : List (ℕ × ℕ)) : ReadCode := (p j,(1,1),moves,[])
  if state = 0 then []
  else if state < 3 then [single (state-1) [(first,1)]]
  else if state < 6 then [single (state-1) [(first,1),(first+1,1)]]
  else if state < 12 then
    let b := (state-6)%3+2
    if short then [single b [(first,1)]]
    else [(p b,p ((state-6)/3),[(first,1)],[(first+1,1)])]
  else [single (state-10) [(first,1)]]

def guardRows (k m : ℕ) (cycle : List ReadCode) : List CycleRow :=
  let moves := guardMoves cycle
  (List.range (20+2*(2*k*m)+8*m)).map fun i =>
    let r := (numericalRow k m i).1
    let (_,a,b,h) := moves.getD ((moves.map Prod.fst).idxOf i) (0,1,1,0)
    (r,a,b,triggerTable a b h)

def numericalGuard (k m : ℕ) (cycle : List ReadCode) : CyclicTile :=
  cycleCodes (numericalOrder k m) (guardRows k m cycle)

@[fun_prop] theorem arithmeticReadCode_primrec :
    Primrec (fun z : ℕ × ℕ => arithmeticReadCode z.1 z.2) := by
  unfold arithmeticReadCode
  dsimp only
  fun_prop

@[fun_prop] theorem wangReadCodes_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ × Bool =>
      wangReadCodes z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold wangReadCodes
  dsimp only
  fun_prop

private abbrev GuardArgs := ℕ × ℕ × List ReadCode
@[fun_prop] private theorem guardMoves_primrec : Primrec guardMoves := by
  unfold guardMoves
  dsimp only
  apply flatMapList (by fun_prop)
  let prev (z : List ReadCode × ℕ) :=
    z.1.getD ((z.2+z.1.length-1)%z.1.length) (((1,1),(1,1),[],[]) : ReadCode)
  let this (z : List ReadCode × ℕ) := z.1.getD z.2 (((1,1),(1,1),[],[]) : ReadCode)
  have hp : Primrec prev := by unfold prev; fun_prop
  have hc : Primrec this := (Primrec.list_getD (((1,1),(1,1),[],[]) : ReadCode)).comp Primrec.fst Primrec.snd
  apply appendList
  · exact mapList (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))) (by fun_prop)
  · exact mapList (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))) (by fun_prop)

@[fun_prop] private theorem guardRows_primrec :
    Primrec (fun z : GuardArgs => guardRows z.1 z.2.1 z.2.2) := by
  unfold guardRows
  dsimp only
  apply mapList (by fun_prop)
  let M (z : GuardArgs × ℕ) := guardMoves z.1.2.2
  have hm : Primrec M := guardMoves_primrec.comp (by fun_prop)
  let ix (z : GuardArgs × ℕ) := ((M z).map Prod.fst).idxOf z.2
  have hmKeys : Primrec (fun z : GuardArgs × ℕ => (M z).map Prod.fst) :=
    mapList hm (Primrec.fst.comp Primrec.snd)
  have hix : Primrec ix := Primrec.list_idxOf.comp Primrec.snd hmKeys
  let r (z : GuardArgs × ℕ) := (M z).getD (ix z) (0,1,1,0)
  have hr : Primrec r := (Primrec.list_getD (0,1,1,0)).comp hm hix
  let lw (z : GuardArgs × ℕ) := (numericalRow z.1.1 z.1.2.1 z.2).1
  have hrow := numericalRow_primrec.comp
    (show Primrec (fun z : GuardArgs × ℕ => (z.1.1,z.1.2.1,z.2)) by fun_prop)
  have hlw : Primrec lw := Primrec.fst.comp hrow
  change Primrec (fun z : GuardArgs × ℕ =>
    (lw z,(r z).2.1,(r z).2.2.1,triggerTable (r z).2.1 (r z).2.2.1 (r z).2.2.2))
  fun_prop

@[fun_prop] theorem numericalGuard_primrec :
    Primrec (fun z : GuardArgs => numericalGuard z.1 z.2.1 z.2.2) := by
  unfold numericalGuard
  exact cycleCodes_primrec.comp
    (show Primrec (fun z : GuardArgs => (numericalOrder z.1 z.2.1,guardRows z.1 z.2.1 z.2.2)) by fun_prop)


end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
