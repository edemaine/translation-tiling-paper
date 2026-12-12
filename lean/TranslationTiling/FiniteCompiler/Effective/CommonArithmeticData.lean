import TranslationTiling.FiniteCompiler.SharedCoordinates

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each arithmetic row is a slope, the prime shared on that slope, a low prime,
and a list of marker primes with their two positive block counts. -/
def table : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) := [
  (0, 17, 283, [(43, 4, 5), (79, 12, 1), (181, 6, 1), (113, 10, 1)]),
  (2, 13, 359, [(307, 4, 1), (173, 1, 2), (281, 6, 1), (229, 10, 1)]),
  (3, 23, 409, [(101, 9, 2), (271, 6, 1), (317, 4, 1), (179, 10, 1)]),
  (4, 19, 479, [(211, 3, 2), (137, 18, 1), (251, 12, 1), (97, 15, 2)]),
  (5, 29, 389, [(61, 5, 4), (151, 3, 2), (157, 8, 1), (331, 2, 1)]),
  (6, 31, 373, [(47, 9, 2), (109, 5, 2), (311, 2, 1), (83, 4, 3)]),
  (7, 11, 263, [(197, 6, 1), (131, 12, 1), (73, 4, 3), (241, 2, 1)]),
  (11, 37, 349, [(127, 6, 1), (53, 8, 1), (67, 4, 3), (41, 5, 4)]),
  (0, 17, 521, [(43, 18, 5), (79, 26, 1), (181, 20, 1), (113, 24, 1), (487, 2, 1), (419, 6, 1)]),
  (2, 13, 593, [(307, 22, 1), (173, 19, 2), (281, 24, 1), (229, 28, 1), (103, 6, 5), (277, 3, 2)]),
  (3, 23, 547, [(101, 15, 2), (271, 12, 1), (317, 10, 1), (179, 16, 1), (167, 2, 3), (239, 3, 2)]),
  (4, 19, 821, [(211, 21, 2), (137, 36, 1), (251, 30, 1), (97, 33, 2), (191, 3, 4), (223, 8, 3)]),
  (5, 29, 563, [(61, 11, 4), (151, 9, 2), (157, 14, 1), (331, 8, 1), (89, 1, 6), (149, 4, 3)]),
  (6, 31, 683, [(47, 19, 2), (109, 15, 2), (311, 12, 1), (83, 14, 3), (233, 7, 2), (59, 3, 10)]),
  (7, 11, 461, [(197, 24, 1), (131, 30, 1), (73, 22, 3), (241, 20, 1), (107, 3, 4), (139, 4, 3)]),
  (11, 37, 571, [(127, 12, 1), (53, 14, 1), (67, 10, 3), (41, 11, 4), (193, 5, 2), (71, 2, 7)])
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
def seedRow (t : Fin 2) : Row := ⟨16+t.val, by have := t.isLt; omega⟩

def lowSize (i : Row) : ℕ :=
  if h : i.val < 16 then low ⟨i.val,h⟩ else if i.val = 16 then 293 else 337

def firstSize (i : Row) : ℕ :=
  if h : i.val < 16 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then shared j else 1
  else if i.val = 16 then 2 else 3

def secondSize (i : Row) : ℕ :=
  if h : i.val < 16 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then ((blocks j).map Prod.fst).prod else 1
  else if i.val = 16 then 269 else 313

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
  lowSize_pos i := (lowPrime i).pos

@[simp] theorem low_ordinary (i : Ordinary) : layout.lowSize (ordinaryRow i) = low i := by
  simp [layout,lowSize,ordinaryRow,i.isLt]

@[simp] theorem first_owner (i : Ordinary) : layout.firstSize (ordinaryRow (owner i)) = shared i := by
  simp [layout,firstSize,ordinaryRow,(owner i).isLt,owner_idempotent,owner_shared]

@[simp] theorem second_owner (i : Ordinary) :
    layout.secondSize (ordinaryRow (owner i)) = ((blocks (owner i)).map Prod.fst).prod := by
  simp [layout,secondSize,ordinaryRow,(owner i).isLt,owner_idempotent]

def radii : List ℕ := [62784465076684530, 35, 375847204721894990, 389944228350358404, 233804825811884451, 51818770062376419, 19245232928187384, 17121413550293816, 35, 35, 35, 2676466083688508, 35, 35, 35, 35, 35]

def period : ℕ := ((List.finRange 18).map lowSize).prod

def fullOrder : ℕ :=
  1225*199*163*((List.finRange 18).map
    (fun i => lowSize i ^ 2*firstSize i*secondSize i)).prod

theorem order_eq : order layout = fullOrder := by
  unfold order fullOrder
  congr 1

/-- Removing the two unused prime factors and the kernel of the common seed observation. -/
def quotientOrder := fullOrder / (35*199*163)

theorem fixed_bounds : 2^158 ≤ period ∧ fullOrder / 35 ≤ 2^735 := by decide +kernel

theorem quotient_factor : fullOrder = quotientOrder * (35*199*163) := by decide +kernel

end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
