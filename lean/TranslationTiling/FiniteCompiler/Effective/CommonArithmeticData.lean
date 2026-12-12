import TranslationTiling.FiniteCompiler.SharedCoordinates

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each arithmetic row is a slope, the prime shared on that slope, a low prime,
and a list of marker primes with their two positive block counts. -/
def table : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (0, 23, 337, [(157, 1, 2), (107, 10, 1), (61, 12, 1), (97, 2, 3)]),
  (2, 11, 349, [(283, 6, 1), (173, 16, 1), (239, 10, 1), (151, 18, 1)]),
  (3, 37, 463, [(241, 6, 1), (167, 8, 1), (71, 1, 6), (389, 2, 1)]),
  (4, 31, 479, [(139, 2, 3), (131, 7, 2), (193, 3, 2), (293, 6, 1)]),
  (5, 29, 443, [(149, 5, 2), (211, 8, 1), (269, 6, 1), (109, 4, 3)]),
  (6, 13, 353, [(223, 10, 1), (83, 8, 3), (197, 12, 1), (79, 15, 2)]),
  (7, 19, 347, [(43, 16, 1), (233, 6, 1), (271, 4, 1), (103, 2, 3)]),
  (11, 17, 263, [(229, 2, 1), (59, 12, 1), (89, 5, 2), (127, 8, 1)]),
  (0, 23, 521, [(157, 9, 2), (107, 18, 1), (61, 20, 1), (97, 10, 3), (383, 6, 1), (113, 3, 4)]),
  (2, 11, 577, [(283, 1, 2), (173, 21, 2), (239, 9, 2), (151, 25, 2), (181, 36, 1), (313, 24, 1)]),
  (3, 37, 907, [(241, 18, 1), (167, 20, 1), (71, 13, 6), (389, 14, 1), (179, 10, 3), (137, 6, 5)]),
  (4, 31, 727, [(139, 10, 3), (131, 15, 2), (193, 11, 2), (293, 14, 1), (317, 3, 2), (67, 4, 9)]),
  (5, 29, 683, [(149, 3, 4), (211, 9, 2), (269, 5, 2), (109, 1, 6), (277, 14, 1), (73, 16, 3)]),
  (6, 13, 457, [(223, 18, 1), (83, 16, 3), (197, 20, 1), (79, 23, 2), (431, 2, 1), (379, 6, 1)]),
  (7, 19, 499, [(43, 24, 1), (233, 14, 1), (271, 12, 1), (103, 10, 3), (101, 5, 4), (461, 2, 1)]),
  (11, 17, 433, [(229, 12, 1), (59, 22, 1), (89, 15, 2), (127, 18, 1), (331, 6, 1), (191, 3, 2)])
]

abbrev Row := Fin 18
abbrev Ordinary := Fin 16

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
  ([8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 16)).getD i.val i

def owners : List Ordinary :=
  (List.finRange 16).filter (fun i => decide (owner i = i))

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
/-- Both seeds use row 16. Row 17 is trivial and preserves the numbering of the Wang slots. -/
def seedRow (_ : Fin 2) : Row := 16

def lowSize (i : Row) : ℕ :=
  if h : i.val < 16 then low ⟨i.val,h⟩ else if i.val = 16 then 53 else 1

def firstSize (i : Row) : ℕ :=
  if h : i.val < 16 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then shared j else 1
  else if i.val = 16 then 6 else 1

def secondSize (i : Row) : ℕ :=
  if h : i.val < 16 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then ((blocks j).map Prod.fst).prod else 1
  else if i.val = 16 then 41*47 else 1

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

theorem labels_length (i : Ordinary) : (blocks i).length = if i.val < 8 then 4 else 6 :=
  (by decide +kernel : ∀ i : Ordinary, (blocks i).length = if i.val < 8 then 4 else 6) i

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

def radii : List ℕ := [25774946972857265, 35, 317664586447027220, 457397806285633400, 246439999488318581, 184603034960837946, 139772685571639451, 61727308707709913, 35, 35, 35, 35534434194330786, 35, 35, 35, 35, 35]

def period : ℕ := ((List.finRange 18).map lowSize).prod

def fullOrder : ℕ :=
  1225*199*163*((List.finRange 18).map
    (fun i => lowSize i ^ 2*firstSize i*secondSize i)).prod

theorem order_eq : order layout = fullOrder := by
  unfold order fullOrder
  congr 1

/-- Removing the two unused prime factors and the kernel of the common seed observation. -/
def quotientOrder := fullOrder / (35*199*163)

theorem fixed_bounds : 2^147 ≤ period ∧ fullOrder / 35 ≤ 2^718 := by decide +kernel

theorem quotient_factor : fullOrder = quotientOrder * (35*199*163) := by decide +kernel

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
