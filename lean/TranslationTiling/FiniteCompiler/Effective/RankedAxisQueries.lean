import TranslationTiling.FiniteCompiler.Effective.RankedAxisStates

namespace TranslationTiling.FiniteCompiler.RankedAxis

/-- A nonempty ranked slot contributes one cyclic block. A double can
read both markers in succession or read its flexible marker on the first axis. -/
inductive Query where
  | omit
  | dedicated (i : Fin 2)
  | flexible (j : Fin 3)
  | short (j : Fin 3)
  | high (j : Fin 3)
  | long (i : Fin 2) (j : Fin 3)
  deriving DecidableEq

def query (s : State) (short : Bool) : Query :=
  if s.val = 0 then .omit
  else if s.val < 3 then .dedicated (Fin.ofNat 2 (s.val-1))
  else if s.val < 6 then .flexible (Fin.ofNat 3 (s.val-3))
  else if s.val < 12 then
    let j := Fin.ofNat 3 (s.val-6)
    if short then .short j else .long (Fin.ofNat 2 ((s.val-6)/3)) j
  else .high (Fin.ofNat 3 (s.val-12))

/-- Activity guarantees independently choosable witnesses for a cyclic block. -/
def queryAvailable (a : Flags) : Query → Bool
  | .omit => true
  | .dedicated i => firstFlag a i
  | .flexible j => flexFlag a false j || flexFlag a true j
  | .short j | .high j => flexFlag a false j
  | .long i j => !flexFlag a false j && firstFlag a i && flexFlag a true j

/-- A model block can pass a dependency around the cycle. A long read
can bypass its first marker when the flexible marker uses the first axis. -/
def queryPasses (s : State) : Query → Bool
  | .long i j =>
    flexFlag (modelFlags s) false j ||
      (firstFlag (modelFlags s) i && flexFlag (modelFlags s) true j)
  | q => queryAvailable (modelFlags s) q

theorem available_query (a : Flags) (s : State) :
    available a s = true ↔ ∃ short, queryAvailable a (query s short) = true := by
  revert a s
  decide +kernel

theorem passes_available (s t : State) (b : Bool) :
    queryPasses t (query s b) = true → available (modelFlags t) s = true := by
  revert s t b
  decide +kernel

theorem query_omit_iff (s : State) (b : Bool) : query s b = .omit ↔ s.val = 0 := by
  revert s b
  decide +kernel

/-- A long read uses unequal marker labels. -/
theorem query_long_distinct (i : Fin 2) (j : Fin 3) : dedicated i ≠ flexible j := by
  intro h
  have he := congrArg Fin.val h
  change i.val = j.val+2 at he
  omega

end TranslationTiling.FiniteCompiler.RankedAxis
