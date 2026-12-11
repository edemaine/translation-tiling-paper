import TranslationTiling.FiniteCompiler.SharedCoordinates

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Each arithmetic row is a slope, the prime shared on that slope, a low prime,
and a list of marker primes with their two positive block counts. -/
def table : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
[
  (0, 41, 859, [(613, 6, 1), (449, 10, 1), (367, 12, 1), (409, 1, 2)]),
  (1, 11, 643, [(107, 39, 2), (401, 22, 1), (467, 16, 1), (599, 4, 1)]),
  (2, 17, 577, [(509, 4, 1), (181, 2, 3), (271, 18, 1), (373, 12, 1)]),
  (3, 19, 659, [(263, 7, 2), (317, 18, 1), (149, 19, 2), (431, 12, 1)]),
  (4, 23, 461, [(73, 1, 6), (127, 9, 2), (277, 8, 1), (139, 14, 1)]),
  (5, 53, 821, [(97, 10, 3), (503, 6, 1), (331, 3, 2), (397, 8, 1)]),
  (6, 31, 997, [(563, 14, 1), (439, 18, 1), (421, 5, 2), (191, 26, 1)]),
  (7, 29, 673, [(557, 4, 1), (499, 6, 1), (383, 10, 1), (293, 3, 2)]),
  (10, 47, 1289, [(193, 11, 4), (239, 2, 5), (631, 14, 1), (443, 18, 1)]),
  (0, 41, 739, [(349, 1, 2), (113, 7, 4), (83, 16, 1), (137, 8, 3), (89, 5, 6), (103, 13, 2)]),
  (1, 11, 853, [(223, 37, 2), (523, 30, 1), (311, 21, 2), (347, 46, 1), (457, 36, 1), (233, 14, 3)]),
  (2, 17, 929, [(419, 30, 1), (211, 5, 4), (337, 15, 2), (283, 38, 1), (179, 2, 5), (521, 24, 1)]),
  (3, 19, 683, [(313, 3, 2), (109, 13, 4), (607, 4, 1), (379, 16, 1), (569, 6, 1), (79, 11, 6)]),
  (4, 23, 709, [(433, 12, 1), (617, 4, 1), (479, 10, 1), (157, 24, 1), (59, 18, 5), (571, 6, 1)]),
  (7, 29, 719, [(661, 2, 1), (71, 15, 4), (197, 18, 1), (229, 9, 2), (67, 4, 9), (487, 8, 1)]),
  (8, 13, 593, [(463, 10, 1), (281, 24, 1), (251, 7, 2), (359, 18, 1), (307, 22, 1), (541, 4, 1)]),
  (9, 37, 1019, [(353, 18, 1), (241, 8, 3), (269, 13, 2), (61, 16, 7), (491, 1, 2), (167, 14, 3)]),
  (14, 43, 733, [(151, 3, 4), (173, 9, 2), (389, 8, 1), (101, 10, 3), (647, 2, 1), (131, 14, 1)])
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

def owner (i : Ordinary) : Ordinary :=
  ⟨((table.map Prod.fst).idxOf (slope i)) % 18, Nat.mod_lt _ (by decide)⟩

def owners : List Ordinary :=
  (List.finRange 18).filter (fun i => decide (owner i = i))

theorem owner_idempotent (i : Ordinary) : owner (owner i) = owner i :=
  (by decide +kernel : ∀ j : Ordinary, owner (owner j) = owner j) i

theorem owner_slope (i : Ordinary) : slope (owner i) = slope i :=
  (by decide +kernel : ∀ j : Ordinary, slope (owner j) = slope j) i

theorem owner_shared (i : Ordinary) : shared (owner i) = shared i :=
  (by decide +kernel : ∀ j : Ordinary, shared (owner j) = shared j) i

theorem owner_eq_iff (i j : Ordinary) : owner i = owner j ↔ slope i = slope j := by
  constructor
  · intro h
    rw [← owner_slope i,← owner_slope j,h]
  · intro h
    apply Fin.ext
    simp only [owner,h]

def ordinaryRow (i : Ordinary) : Row := ⟨i.val, i.isLt.trans (by decide)⟩
def seedRow (t : Fin 2) : Row := ⟨18+t.val, by have := t.isLt; omega⟩

def lowSize (i : Row) : ℕ :=
  if h : i.val < 18 then low ⟨i.val,h⟩ else if i.val = 18 then 1231 else 797

def firstSize (i : Row) : ℕ :=
  if h : i.val < 18 then
    let j : Ordinary := ⟨i.val,h⟩
    if owner j = j then shared j else 1
  else if i.val = 18 then 2 else 3

def secondSize (i : Row) : ℕ :=
  if h : i.val < 18 then ((blocks ⟨i.val,h⟩).map Prod.fst).prod
  else if i.val = 18 then 1229 else 773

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

@[simp] theorem second_ordinary (i : Ordinary) :
    layout.secondSize (ordinaryRow i) = ((blocks i).map Prod.fst).prod := by
  simp [layout,secondSize,ordinaryRow,i.isLt]

def radii : List ℕ := [62277054083511245, 6287532710945086419, 6209236598592202496, 2289192968129170263, 5518746196849709604, 139491341492840, 307125046087494, 720215018257369818, 7505146456961908020, 2157832543514914793, 390579167178426, 35, 35, 35, 1370919760489943000, 35, 35]

def period : ℕ := ((List.finRange 20).map lowSize).prod

def fullOrder : ℕ :=
  1225*199*163*((List.finRange 20).map
    (fun i => lowSize i ^ 2*firstSize i*secondSize i)).prod

theorem order_eq : order layout = fullOrder := by
  unfold order fullOrder
  congr 1

end TranslationTiling.FiniteCompiler.ArithmeticMarkers
