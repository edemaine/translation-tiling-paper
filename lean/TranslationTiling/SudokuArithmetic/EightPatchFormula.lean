import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Data.List.FinRange

/-! Finite affine tests on the seven shared arithmetic columns. -/
namespace TranslationTiling.Sudoku.EightPatch
open Mathlib.Tactic

def position (_p n : Nat) : Nat :=
  ([0,2,3,6,5,7,9] : List Nat).getD n 0

def forms (p : Nat) : List (Nat × Nat) :=
  (List.range p).flatMap fun a => ((List.range p).map fun b => (a,b)).filter
    fun ab => ab.1 != 0 || ab.2 != 0

def entries (p : Nat) (l : Int × Int) : List (Nat × Nat) :=
  (List.range 7).filterMap fun n =>
    let y := l.1 * (position p n : Int) + l.2
    if 0 ≤ y ∧ y < 54 ∧ y%6=0 then some (n,(y/6).toNat) else none

-- Each pair specifies 6y = ds + e. Only the listed lines are needed.
def lines (_p : Nat) : List (Int × Int) :=
  [(-24,168), (-18,126), (-18,132), (-18,138), (-12,36), (-12,42), (-12,48), (-12,60),
   (-12,66), (-12,72), (-12,78), (-12,84), (-12,90), (-12,96), (-12,102), (-12,108),
   (-12,114), (-12,120), (-6,18), (-6,24), (-6,30), (-6,36), (-6,42), (-6,48),
   (-6,54), (-6,60), (-6,66), (-6,72), (-6,78), (-6,84), (0,0), (0,6),
   (0,12), (0,18), (0,24), (0,30), (0,36), (0,42), (0,48), (6,-36),
   (6,-30), (6,-24), (6,-18), (6,-12), (6,-6), (6,0), (6,6), (6,12),
   (6,18), (6,24), (6,30), (12,-72), (12,-66), (12,-60), (12,-54), (12,-48),
   (12,-42), (12,-36), (12,-30), (12,-24), (12,-18), (12,-12), (12,0), (12,6),
   (12,12), (18,-90), (18,-84), (18,-78), (24,-120), (-9,63), (-9,69), (-9,75),
   (-9,81), (-9,87), (-9,93), (-3,18), (-3,21), (-3,24), (-3,27), (-3,30),
   (-3,33), (-3,36), (-3,39), (-3,42), (-3,45), (-3,48), (-3,51), (-3,57),
   (-3,63), (3,-15), (3,-9), (3,-3), (3,0), (3,3), (3,6), (3,9),
   (3,12), (3,15), (3,18), (3,21), (3,24), (3,27), (3,30), (9,-45),
   (9,-39), (9,-33), (9,-27), (9,-21), (9,-15), (-8,48), (-8,72), (-4,24),
   (-4,30), (-4,36), (-4,42), (-4,48), (-4,54), (-4,60), (-2,12), (-2,18),
   (-2,24), (-2,30), (-2,36), (-2,42), (-2,48), (-2,54), (2,-6), (2,0),
   (2,6), (2,12), (2,18), (2,24), (2,30), (2,36), (4,-12), (4,-6),
   (4,0), (4,6), (4,12), (4,18), (4,24), (8,-24), (8,0)]

def cell (p n y v : Nat) : Nat := n*9*p+y*p+v

def coeff (p l a b : Nat) : Nat := 7*9*p+l*(p*p-1)+(a*p+b-1)

def value (p : Nat) (ab : Nat × Nat) (n : Nat) := (ab.1 * position p n + ab.2)%p

def triples (p : Nat) : List (Nat × Nat × Nat) :=
  (List.range p).flatMap fun a => (List.range p).flatMap fun b =>
    ((List.range p).map fun c => (a,b,c)).filter fun abc =>
      abc.1 != 0 || abc.2.1 != 0 || abc.2.2 != 0

def affineValue (p : Nat) (abc : Nat × Nat × Nat) (n y : Nat) :=
  (abc.1 * position p n + abc.2.1*y + abc.2.2)%p

def cellChoices (p : Nat) : Sat.Fmla :=
  (List.range 7).flatMap fun n => (List.range 9).flatMap fun y =>
    [(List.range (p-1)).map fun v => .pos (cell p n y (v+1))] ++
    (List.range p).flatMap fun u =>
      ((List.range p).filter fun v => u<v).map fun v =>
        [.neg (cell p n y u), .neg (cell p n y v)]

def normalization (p : Nat) : Sat.Fmla := [[.pos (cell p 0 0 1)]]

def lineClauses (p : Nat) : Sat.Fmla :=
  ((lines p).zipIdx).flatMap fun (l,i) =>
    [(forms p).map fun (a,b) => .pos (coeff p i a b)] ++
    (forms p).flatMap fun (a,b) =>
      ((entries p l).filter fun (n,_) => value p (a,b) n != 0).map fun (n,y) =>
        [.neg (coeff p i a b), .pos (cell p n y (value p (a,b) n))]

def exclusions (p : Nat) : Sat.Fmla :=
  (triples p).map fun abc =>
    (List.range 7).flatMap fun n =>
      ((List.range 9).filter fun y => 2 ≤ y && y < 7 && affineValue p abc n y != 0).map fun y =>
        .neg (cell p n y (affineValue p abc n y))

def formula (p : Nat) : Sat.Fmla :=
  cellChoices p ++ normalization p ++ lineClauses p ++ exclusions p

end TranslationTiling.Sudoku.EightPatch
