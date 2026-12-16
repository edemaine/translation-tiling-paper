import TranslationTiling.FiniteCompiler.SharedCoordinates

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each arithmetic row is a slope, the prime shared on that slope, a low prime,
and a list of marker primes with their two positive block counts. -/
def table : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (0, 23, 337, [(67, 3, 4), (37, 5, 6), (97, 2, 3), (61, 12, 1)]),
  (2, 31, 479, [(139, 2, 3), (193, 3, 2), (71, 4, 5), (293, 6, 1)]),
  (3, 13, 379, [(223, 12, 1), (197, 14, 1), (353, 2, 1), (79, 17, 2)]),
  (6, 11, 283, [(173, 10, 1), (239, 4, 1), (103, 7, 2), (151, 12, 1)]),
  (5, 29, 443, [(269, 6, 1), (149, 5, 2), (109, 4, 3), (211, 8, 1)]),
  (7, 19, 271, [(43, 12, 1), (107, 3, 2), (157, 6, 1), (233, 2, 1)]),
  (9, 17, 263, [(89, 5, 2), (59, 12, 1), (127, 8, 1), (229, 2, 1)]),
  (0, 23, 521, [(67, 11, 4), (37, 13, 6), (97, 10, 3), (61, 20, 1), (83, 1, 6), (383, 6, 1)]),
  (2, 31, 727, [(139, 10, 3), (193, 11, 2), (71, 12, 5), (293, 14, 1), (317, 3, 2), (131, 15, 2)]),
  (3, 13, 719, [(223, 21, 2), (197, 25, 2), (353, 1, 2), (79, 31, 4), (277, 34, 1), (179, 14, 3)]),
  (6, 11, 577, [(173, 21, 2), (239, 9, 2), (103, 15, 4), (151, 25, 2), (137, 40, 1), (181, 36, 1)]),
  (5, 29, 907, [(269, 22, 1), (149, 21, 2), (109, 20, 3), (211, 24, 1), (167, 14, 3), (113, 4, 7)]),
  (7, 19, 461, [(43, 22, 1), (107, 13, 2), (157, 16, 1), (233, 12, 1), (101, 3, 4), (347, 6, 1)]),
  (9, 17, 433, [(89, 15, 2), (59, 22, 1), (127, 18, 1), (229, 12, 1), (73, 4, 5), (191, 3, 2)])
]

abbrev Row := Fin 16
abbrev Ordinary := Fin 14

def row (i : Ordinary) := table.getD i.val (0,0,0,[])

def slope (i : Ordinary) : ℕ := (row i).1

def shared (i : Ordinary) : ℕ := (row i).2.1

def low (i : Ordinary) : ℕ := (row i).2.2.1

def blocks (i : Ordinary) : List (ℕ × ℕ × ℕ) := (row i).2.2.2

abbrev Label (i : Ordinary) := Fin (blocks i).length

def marker (i : Ordinary) (j : Label i) : ℕ := ((blocks i)[j.val]).1

def counts (i : Ordinary) (j : Label i) : ℕ × ℕ := ((blocks i)[j.val]).2

/-- Each shared group is stored in the row with the larger marker alphabet. -/
def owner (i : Ordinary) : Ordinary :=
  ([7, 8, 9, 10, 11, 12, 13, 7, 8, 9, 10, 11, 12, 13] : List (Fin 14)).getD i.val i

def owners : List Ordinary :=
  (List.finRange 14).filter (fun i => decide (owner i = i))

theorem owner_idempotent (i : Ordinary) : owner (owner i) = owner i :=
  (by decide +kernel : ∀ j : Ordinary, owner (owner j) = owner j) i

theorem owner_slope (i : Ordinary) : slope (owner i) = slope i :=
  (by decide +kernel : ∀ j : Ordinary, slope (owner j) = slope j) i

theorem owner_shared (i : Ordinary) : shared (owner i) = shared i :=
  (by decide +kernel : ∀ j : Ordinary, shared (owner j) = shared j) i

theorem owner_eq_iff (i j : Ordinary) : owner i = owner j ↔ slope i = slope j :=
  (by decide +kernel : ∀ i j : Ordinary, owner i = owner j ↔ slope i = slope j) i j

def ownerLabel (i : Ordinary) (j : Label i) : Label (owner i) :=
  ⟨j.val,j.isLt.trans_le ((by decide +kernel :
    ∀ t : Ordinary, (blocks t).length ≤ (blocks (owner t)).length) i)⟩

theorem owner_marker (i : Ordinary) (j : Label i) :
    marker (owner i) (ownerLabel i j) = marker i j :=
  (by decide +kernel : ∀ i : Ordinary, ∀ j : Label i,
    marker (owner i) (ownerLabel i j) = marker i j) i j

def ordinaryRow (i : Ordinary) : Row := ⟨i.val, i.isLt.trans (by decide)⟩
/-- Both seeds use row 14. Row 15 is trivial and preserves the numbering of the Wang slots. -/
def seedRow (_ : Fin 2) : Row := 14

def lowSize (i : Row) : ℕ :=
  if h : i.val < 14 then low ⟨i.val,h⟩ else if i.val = 14 then 47 else 1

def firstSize (i : Row) : ℕ :=
  if h : i.val < 14 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then shared j else 1
  else if i.val = 14 then 6 else 1

def secondSize (i : Row) : ℕ :=
  if h : i.val < 14 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then ((blocks j).map Prod.fst).prod else 1
  else if i.val = 14 then 41 else 1

theorem low_pos (i : Row) : 0 < lowSize i :=
  (by decide +kernel : ∀ i : Row, 0 < lowSize i) i
theorem first_pos (i : Row) : 0 < firstSize i :=
  (by decide +kernel : ∀ i : Row, 0 < firstSize i) i

theorem second_pos (i : Row) : 0 < secondSize i :=
  (by decide +kernel : ∀ i : Row, 0 < secondSize i) i

theorem shared_prime (i : Ordinary) : (shared i).Prime :=
  (by decide +kernel : ∀ i : Ordinary, (shared i).Prime) i

theorem marker_prime (i : Ordinary) (j : Label i) : (marker i j).Prime :=
  (by decide +kernel : ∀ i : Ordinary, ∀ j : Label i, (marker i j).Prime) i j

theorem labels_length (i : Ordinary) : (blocks i).length = if i.val < 7 then 4 else 6 :=
  (by decide +kernel : ∀ i : Ordinary, (blocks i).length = if i.val < 7 then 4 else 6) i

theorem blocks_spec (i : Ordinary) (j : Label i) :
    0 < (counts i j).1 ∧ 0 < (counts i j).2 ∧
      low i = (counts i j).1*shared i+(counts i j).2*marker i j :=
  (by decide +kernel : ∀ i : Ordinary, ∀ j : Label i,
    0 < (counts i j).1 ∧ 0 < (counts i j).2 ∧
      low i = (counts i j).1*shared i+(counts i j).2*marker i j) i j

def layout : Layout Row where
  lowSize := lowSize
  firstSize := firstSize
  secondSize := secondSize
  lowSize_pos := low_pos

@[simp] theorem low_ordinary (i : Ordinary) : layout.lowSize (ordinaryRow i) = low i := by
  simp [layout,lowSize,ordinaryRow,i.isLt]

@[simp] theorem first_owner (i : Ordinary) : layout.firstSize (ordinaryRow (owner i)) = shared i := by
  simp [layout,firstSize,ordinaryRow,(owner i).isLt,owner_idempotent,owner_shared]

@[simp] theorem second_owner (i : Ordinary) :
    layout.secondSize (ordinaryRow (owner i)) = ((blocks (owner i)).map Prod.fst).prod := by
  simp [layout,secondSize,ordinaryRow,(owner i).isLt,owner_idempotent]

def radii : List ℕ := [9007199254740992, 35, 261152835278665959, 283888586841743448, 35, 228779815583961023, 50605278670497534, 25833496209367406, 35, 7836899384248179, 35, 35, 35, 35, 35, 35, 35]

def period : ℕ := ((List.finRange 16).map lowSize).prod

def fullOrder : ℕ :=
  1225*199*163*((List.finRange 16).map
    (fun i => lowSize i ^ 2*firstSize i*secondSize i)).prod

theorem order_eq : order layout = fullOrder := by
  unfold order fullOrder
  rw [Subsingleton.elim Compiler.columnFintype (Fin.fintype 16)]
  congr 1

/-- Removing the two unused prime factors and the kernel of the common seed observation. -/
def quotientOrder := fullOrder / (35*199*163)

theorem fixed_bounds : 2^129 ≤ period ∧ fullOrder / 35 ≤ 2^617 := by decide +kernel

theorem quotient_factor : fullOrder = quotientOrder * (35*199*163) := by decide +kernel

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
