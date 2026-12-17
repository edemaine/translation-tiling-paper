import TranslationTiling.FiniteCompiler.SharedCoordinates

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each arithmetic row is a slope, the prime shared on that slope, a low prime,
and a list of marker primes with their two positive block counts. -/
def table : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (0, 17, 241, [(139, 6, 1), (61, 7, 2), (173, 4, 1), (71, 10, 1)]),
  (2, 23, 331, [(239, 4, 1), (101, 10, 1), (131, 3, 2), (193, 6, 1)]),
  (3, 31, 719, [(157, 8, 3), (347, 12, 1), (223, 16, 1), (313, 3, 2)]),
  (9, 29, 383, [(151, 8, 1), (89, 4, 3), (59, 1, 6), (37, 3, 8)]),
  (5, 13, 317, [(97, 2, 3), (109, 16, 1), (83, 18, 1), (113, 7, 2)]),
  (7, 11, 233, [(67, 9, 2), (167, 6, 1), (211, 2, 1), (79, 14, 1)]),
  (0, 17, 479, [(139, 20, 1), (61, 21, 2), (173, 18, 1), (71, 24, 1), (197, 5, 2), (137, 4, 3)]),
  (1, 19, 457, [(127, 4, 3), (181, 5, 2), (43, 15, 4), (191, 14, 1), (229, 12, 1), (73, 1, 6)]),
  (2, 23, 547, [(239, 3, 2), (101, 15, 2), (131, 1, 4), (193, 7, 2), (271, 12, 1), (179, 16, 1)]),
  (5, 13, 577, [(97, 22, 3), (109, 36, 1), (83, 38, 1), (113, 27, 2), (149, 10, 3), (269, 3, 2)]),
  (7, 11, 431, [(67, 27, 2), (167, 24, 1), (211, 20, 1), (79, 32, 1), (277, 14, 1), (107, 10, 3)]),
  (9, 29, 557, [(151, 14, 1), (89, 10, 3), (59, 7, 6), (37, 9, 8), (499, 2, 1), (103, 5, 4)])
]

abbrev Row := Fin 14
abbrev Ordinary := Fin 12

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
  ([6, 8, 2, 11, 9, 10, 6, 7, 8, 9, 10, 11] : List (Fin 12)).getD i.val i

def owners : List Ordinary :=
  (List.finRange 12).filter (fun i => decide (owner i = i))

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
/-- Both seeds use row 12. Row 13 is trivial and preserves the numbering of the Wang slots. -/
def seedRow (_ : Fin 2) : Row := 12

def lowSize (i : Row) : ℕ :=
  if h : i.val < 12 then low ⟨i.val,h⟩ else if i.val = 12 then 47 else 1

def firstSize (i : Row) : ℕ :=
  if h : i.val < 12 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then shared j else 1
  else if i.val = 12 then 6 else 1

def secondSize (i : Row) : ℕ :=
  if h : i.val < 12 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then ((blocks j).map Prod.fst).prod else 1
  else if i.val = 12 then 41 else 1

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

theorem labels_length (i : Ordinary) : (blocks i).length = if i.val < 6 then 4 else 6 :=
  (by decide +kernel : ∀ i : Ordinary, (blocks i).length = if i.val < 6 then 4 else 6) i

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

def radii : List ℕ := [11444328610226919, 13701946468809620, 186232454813693336, 42377849700684, 35, 14906733465215013, 35, 13104013349324529, 35, 12178159488210858, 35, 35, 35, 35, 35, 35, 35]

def period : ℕ := ((List.finRange 14).map lowSize).prod

def fullOrder : ℕ :=
  1225*199*163*((List.finRange 14).map
    (fun i => lowSize i ^ 2*firstSize i*secondSize i)).prod

theorem order_eq : order layout = fullOrder := by
  unfold order fullOrder
  congr 1

/-- Removing the two unused prime factors and the kernel of the common seed observation. -/
def quotientOrder := fullOrder / (35*199*163)

theorem fixed_bounds : 2^109 ≤ period ∧ fullOrder / 35 ≤ 2^562 := by decide +kernel

theorem quotient_factor : fullOrder = quotientOrder * (35*199*163) := by decide +kernel

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
