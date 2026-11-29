import TranslationTiling.FiniteCompiler.SlotWords
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace TranslationTiling.FiniteCompiler.RankedAxis

abbrev State := Fin 15
abbrev Marker := Fin 5

/-- Two markers are dedicated to the first axis and three are flexible. -/
def dedicated (i : Fin 2) : Marker := ⟨i.val, by omega⟩

def flexible (i : Fin 3) : Marker := ⟨i.val + 2, by omega⟩

def stateRank (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n < 6 then 1 else if n < 12 then 2 else 3

def rank (s : State) : ℕ := stateRank s.val

def early (s : State) : Option Marker :=
  if s.val = 0 then none
  else if s.val < 3 then some (Fin.ofNat 5 (s.val - 1))
  else if s.val < 6 then none
  else if s.val < 12 then some (Fin.ofNat 5 ((s.val - 6) / 3))
  else some (Fin.ofNat 5 (s.val - 10))

def late (s : State) : Option Marker :=
  if s.val < 3 then none
  else if s.val < 6 then some (Fin.ofNat 5 (s.val - 1))
  else if s.val < 12 then some (Fin.ofNat 5 ((s.val - 6) % 3 + 2))
  else none

def onAxis (s : State) (axis : Bool) : Option Marker :=
  if axis then late s else early s

/-- Marker activity in one slot, with the two dedicated flags first. -/
abbrev Flags := Fin 8 → Bool

def firstFlag (a : Flags) (i : Fin 2) : Bool :=
  a ⟨i.val, by omega⟩

def flexFlag (a : Flags) (axis : Bool) (i : Fin 3) : Bool :=
  a ⟨2 + (if axis then 3 else 0) + i.val, by cases axis <;> simp <;> omega⟩

def anyFirst (a : Flags) : Bool := (List.finRange 2).any (firstFlag a)

def anyFlex (a : Flags) (axis : Bool) : Bool := (List.finRange 3).any (flexFlag a axis)

def maxRank (a : Flags) : ℕ :=
  if anyFlex a false then 3
  else if anyFirst a && anyFlex a true then 2
  else if anyFirst a || anyFlex a true then 1
  else 0

def available (a : Flags) (s : State) : Bool :=
  if s.val = 0 then true
  else if s.val < 3 then firstFlag a (Fin.ofNat 2 (s.val - 1))
  else if s.val < 6 then
    let j := Fin.ofNat 3 (s.val - 3)
    flexFlag a false j || flexFlag a true j
  else if s.val < 12 then
    let i := Fin.ofNat 2 ((s.val - 6) / 3)
    let j := Fin.ofNat 3 (s.val - 6)
    flexFlag a false j || (firstFlag a i && flexFlag a true j)
  else flexFlag a false (Fin.ofNat 3 (s.val - 12))

def modelFlags (s : State) : Flags := fun i =>
  if i.val < 2 then decide (early s = some (Fin.ofNat 5 i.val))
  else if i.val < 5 then decide (early s = some (Fin.ofNat 5 i.val))
  else decide (late s = some (Fin.ofNat 5 (i.val - 3)))

theorem early_late_distinct (s : State) (i : Marker) :
    ¬ (early s = some i ∧ late s = some i) := by
  revert s i
  decide +kernel

theorem late_flexible (s : State) (i : Marker) (h : late s = some i) : 2 ≤ i.val := by
  revert s i
  decide +kernel

theorem rank_le (s : State) : rank s ≤ 3 := by
  revert s
  decide +kernel

theorem model_rank (s : State) : maxRank (modelFlags s) = rank s := by
  revert s
  decide +kernel

theorem model_available (s : State) : available (modelFlags s) s = true := by
  revert s
  decide +kernel

theorem model_rank_mono {s t : State} (h : available (modelFlags t) s = true) :
    rank s ≤ rank t ∧ (rank s = rank t → s = t) := by
  revert s t
  decide +kernel

theorem maxRank_le (a : Flags) : maxRank a ≤ 3 := by
  unfold maxRank
  split
  · decide
  split
  · decide
  split <;> decide

private theorem available_at_fin :
    ∀ (a : Flags) (n : Fin 4), n.val ≤ maxRank a →
      ∃ s : State, rank s = n.val ∧ available a s = true := by
  decide +kernel

theorem available_at (a : Flags) {n : ℕ} (hn : n ≤ maxRank a) :
    ∃ s : State, rank s = n ∧ available a s = true :=
  available_at_fin a ⟨n, hn.trans_lt (Nat.lt_succ_of_le (maxRank_le a))⟩ hn

/-- A choice of which activity to forbid when testing a rank bound. -/
abbrev Cap := Fin 5

def capRank (c : Cap) : ℕ :=
  if c.val = 0 then 0 else if c.val < 3 then 1 else c.val - 1

def selects (c : Cap) (axis : Bool) : Bool :=
  if axis then decide (c.val < 2) else decide (c.val < 4)

def readsMarker (c : Cap) (i : Marker) : Bool :=
  decide (c.val < 4) && (decide (2 ≤ i.val) || decide (c.val = 0 ∨ c.val = 2))

def hits (c : Cap) (a : Flags) : Bool :=
  (selects c false && anyFlex a false) ||
  (selects c true && anyFlex a true) ||
  (decide (c.val = 0 ∨ c.val = 2) && anyFirst a)

theorem cap_bound (c : Cap) (a : Flags) (h : hits c a = false) :
    maxRank a ≤ capRank c := by
  revert c a
  decide +kernel

theorem exact_cap (a : Flags) : ∃ c : Cap, hits c a = false ∧ capRank c = maxRank a := by
  revert a
  decide +kernel

theorem model_hit_axis (c : Cap) (s : State) (h : hits c (modelFlags s) = true) :
    ∃ a : Bool, ∃ j : Marker,
      selects c a = true ∧ readsMarker c j = true ∧ onAxis s a = some j := by
  revert c s
  decide +kernel

theorem model_flags_first (s : State) (j : Fin 2) :
    firstFlag (modelFlags s) j = true ↔ onAxis s false = some (dedicated j) := by
  revert s j
  decide +kernel

theorem model_flags_flex (s : State) (a : Bool) (j : Fin 3) :
    flexFlag (modelFlags s) a j = true ↔ onAxis s a = some (flexible j) := by
  revert s a j
  decide +kernel

end TranslationTiling.FiniteCompiler.RankedAxis
