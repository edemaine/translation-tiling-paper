import TranslationTiling.FiniteCompiler.SharedCoordinates

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each arithmetic row is a slope, the prime shared on that slope, a low prime,
and a list of marker primes with their two positive block counts. -/
def table : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (0, 41, 509, [(61, 2, 7), (181, 8, 1), (193, 3, 2), (263, 6, 1)]),
  (1, 29, 349, [(73, 7, 2), (233, 4, 1), (97, 2, 3), (59, 10, 1)]),
  (2, 17, 491, [(389, 6, 1), (457, 2, 1), (101, 17, 2), (107, 10, 3)]),
  (3, 19, 353, [(167, 1, 2), (67, 8, 3), (239, 6, 1), (277, 4, 1)]),
  (4, 13, 443, [(313, 10, 1), (137, 13, 2), (113, 8, 3), (157, 22, 1)]),
  (5, 47, 683, [(401, 6, 1), (83, 11, 2), (307, 8, 1), (271, 3, 2)]),
  (6, 37, 643, [(347, 8, 1), (569, 2, 1), (229, 5, 2), (421, 6, 1)]),
  (7, 11, 463, [(149, 15, 2), (397, 6, 1), (331, 12, 1), (419, 4, 1)]),
  (10, 43, 1019, [(311, 2, 3), (503, 12, 1), (139, 14, 3), (359, 7, 2)]),
  (0, 41, 673, [(61, 6, 7), (181, 12, 1), (193, 7, 2), (263, 10, 1), (79, 1, 8), (197, 2, 3)]),
  (1, 29, 727, [(73, 15, 4), (233, 9, 2), (97, 5, 6), (59, 21, 2), (223, 2, 3), (379, 12, 1)]),
  (2, 17, 1069, [(389, 40, 1), (457, 36, 1), (101, 51, 2), (107, 44, 3), (373, 19, 2), (173, 12, 5)]),
  (3, 19, 1303, [(167, 51, 2), (67, 58, 3), (239, 56, 1), (277, 54, 1), (433, 23, 2), (409, 4, 3)]),
  (4, 13, 859, [(313, 42, 1), (137, 45, 2), (113, 40, 3), (157, 54, 1), (269, 4, 3), (293, 21, 2)]),
  (7, 11, 991, [(149, 63, 2), (397, 54, 1), (331, 60, 1), (419, 52, 1), (127, 67, 2), (281, 39, 2)]),
  (8, 53, 1163, [(251, 3, 4), (449, 5, 2), (103, 20, 1), (317, 4, 3), (131, 17, 2), (211, 10, 3)]),
  (9, 23, 1033, [(283, 8, 3), (109, 7, 8), (367, 13, 2), (191, 20, 3), (241, 3, 4), (179, 6, 5)]),
  (14, 31, 647, [(89, 18, 1), (461, 6, 1), (151, 16, 1), (523, 4, 1), (337, 10, 1), (71, 14, 3)])
]

abbrev Row := Fin 20
abbrev Ordinary := Fin 18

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
  ([9,10,11,12,13,5,6,14,8,9,10,11,12,13,14,15,16,17] : List (Fin 18)).getD i.val i

def owners : List Ordinary :=
  (List.finRange 18).filter (fun i => decide (owner i = i))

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
def seedRow (t : Fin 2) : Row := ⟨18+t.val, by have := t.isLt; omega⟩

def lowSize (i : Row) : ℕ :=
  if h : i.val < 18 then low ⟨i.val,h⟩ else if i.val = 18 then 467 else 431

def firstSize (i : Row) : ℕ :=
  if h : i.val < 18 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then shared j else 1
  else if i.val = 18 then 2 else 3

def secondSize (i : Row) : ℕ :=
  if h : i.val < 18 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then ((blocks j).map Prod.fst).prod else 1
  else if i.val = 18 then 439 else 383

theorem lowPrime (i : Row) : (lowSize i).Prime :=
  (by decide +kernel : ∀ i : Row, (lowSize i).Prime) i

theorem first_pos (i : Row) : 0 < firstSize i :=
  (by decide +kernel : ∀ i : Row, 0 < firstSize i) i

theorem second_pos (i : Row) : 0 < secondSize i :=
  (by decide +kernel : ∀ i : Row, 0 < secondSize i) i

theorem shared_prime (i : Ordinary) : (shared i).Prime :=
  (by decide +kernel : ∀ i : Ordinary, (shared i).Prime) i

theorem marker_prime (i : Ordinary) (j : Label i) : (marker i j).Prime :=
  (by decide +kernel : ∀ i : Ordinary, ∀ j : Label i, (marker i j).Prime) i j

theorem labels_length (i : Ordinary) : (blocks i).length = if i.val < 9 then 4 else 6 :=
  (by decide +kernel : ∀ i : Ordinary, (blocks i).length = if i.val < 9 then 4 else 6) i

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
  lowSize_pos i := (lowPrime i).pos

@[simp] theorem low_ordinary (i : Ordinary) : layout.lowSize (ordinaryRow i) = low i := by
  simp [layout,lowSize,ordinaryRow,i.isLt]

@[simp] theorem first_owner (i : Ordinary) : layout.firstSize (ordinaryRow (owner i)) = shared i := by
  simp [layout,firstSize,ordinaryRow,(owner i).isLt,owner_idempotent,owner_shared]

@[simp] theorem second_owner (i : Ordinary) :
    layout.secondSize (ordinaryRow (owner i)) = ((blocks (owner i)).map Prod.fst).prod := by
  simp [layout,secondSize,ordinaryRow,(owner i).isLt,owner_idempotent]

def radii : List ℕ := [120332713490761610, 86725939484810438, 1126477492412109143, 1623858448700446221, 334787644235689209, 44444568826425, 226434199255458, 1595751189226346289, 3134699315225340675, 1108104198533331329, 171021324999330, 35, 35, 35, 777488182450835031, 35, 35]

def period : ℕ := ((List.finRange 20).map lowSize).prod

def fullOrder : ℕ :=
  1225*199*163*((List.finRange 20).map
    (fun i => lowSize i ^ 2*firstSize i*secondSize i)).prod

theorem order_eq : order layout = fullOrder := by
  unfold order fullOrder
  congr 1

/-- Removing the two unused prime factors and the kernel of the common seed observation. -/
def quotientOrder := fullOrder / (35*199*163)

theorem fixed_bounds : 2^187 ≤ period ∧ fullOrder / 35 ≤ 2^983 := by decide +kernel

theorem quotient_factor : fullOrder = quotientOrder * (35*199*163) := by decide +kernel

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
