import TranslationTiling.FiniteCompiler.ActivationOffsets

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

abbrev a (t : Fin 2) := if t=0 then 2 else 3
abbrev b (_ : Fin 2) := 41
abbrev low (_ : Fin 2) := 47
def other (t : Fin 2) := if t=0 then 3 else 2

instance (t : Fin 2) : NeZero (a t) := ⟨by fin_cases t <;> decide⟩
instance (t : Fin 2) : NeZero (other t) := ⟨by fin_cases t <;> decide⟩

abbrev Δ (t : Fin 2) := ShiftIndex (a t) (b t)
abbrev Input (t : Fin 2) := ZMod (low t) × Δ t
abbrev Index (t : Fin 2) := Input t × ZMod 35
abbrev Pair (t : Fin 2) := ZMod (a t) × ZMod (b t)
abbrev Modulus (t : Fin 2) := (low t * a t * b t) * other t

/-- The four shifts over the doubled diagonal form an XOR table.
Each mixed pair of an index coordinate and the opposite shift is a permutation. -/
def square (t : Fin 2) (d : Δ t) : Pair t :=
  if d.1 = (0,0) then if d.2.val = 0 then (0,0) else (1,1)
  else if d.1 = (1,1) then if d.2.val = 0 then (0,1) else (1,0)
  else d.1

theorem square_inj (t : Fin 2) : Function.Injective (square t) := by
  fin_cases t <;> decide +kernel

def shifts (t : Fin 2) : BlockShiftData (Δ t) (a t) (b t) where
  e := shift _ _
  rhoA d := (square t d).1-d.1.1
  rhoB d := (square t d).2-d.1.2
  orderA := Equiv.ofBijective (fun d => (d.1.2,(square t d).1)) (by
    constructor <;> fin_cases t <;> decide +kernel)
  orderB := Equiv.ofBijective (fun d => (d.1.1,(square t d).2)) (by
    constructor <;> fin_cases t <;> decide +kernel)
  orderA_apply d := by simp [shift]; rfl
  orderB_apply d := by simp [shift]; rfl

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
