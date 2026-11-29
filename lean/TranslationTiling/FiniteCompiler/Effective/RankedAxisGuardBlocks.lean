import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuard
import TranslationTiling.FiniteCompiler.Effective.RankedAxisReadWitness

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped BigOperators Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

abbrev markerObservation (i : WangSlot k m) (j : Marker) : Observation k m :=
  .inr (.inl (i,j))

def queryExit : Query → Marker
  | .omit => 0
  | .dedicated i => dedicated i
  | .flexible j | .short j | .high j | .long _ j => flexible j

def queryHead : Query → Option Marker
  | .long i _ => some (dedicated i)
  | _ => none

def enters (q : Query) : Bool → Bool
  | false => q ≠ .omit
  | true => match q with
    | .flexible _ => true
    | _ => false

def leavesHead (q : Query) : Bool → Bool
  | false => false
  | true => match q with
    | .long _ _ => true
    | _ => false

def slotShift (i : WangSlot k m) (moves : Bool → Bool) :
    ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j
  | .inr (.inl (i',a)) => if i' = i ∧ moves a = true then 1 else 0
  | _ => 0

def slotBlock (i : WangSlot k m) (q : Query) : s.GuardBlock where
  exit := markerObservation i (queryExit q)
  head := (queryHead q).map (markerObservation i)
  enterShift := s.slotShift i (enters q)
  headShift := s.slotShift i (leavesHead q)

theorem slot_exit_head_distinct (i : WangSlot k m) (q : Query) :
    (s.slotBlock i q).head ≠ some (s.slotBlock i q).exit := by
  cases q with
  | long c j =>
    intro he
    have h : dedicated c = flexible j :=
      congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj (Option.some.inj he)))
    exact query_long_distinct c j h
  | _ => simp [slotBlock,queryHead]

theorem slotShift_at (i : WangSlot k m) (moves : Bool → Bool) (a : Bool) :
    s.slotShift i moves (axisRow i a) = (if moves a then 1 else 0) := by
  simp [slotShift,axisRow]

theorem slotShift_outside (i : WangSlot k m) (moves : Bool → Bool) (j : RankedRow k m)
    (h : ∀ a, j ≠ axisRow i a) : s.slotShift i moves j = 0 := by
  rcases j with j | ⟨i',a⟩ | j
  · rfl
  · have hi : i' ≠ i := fun he => h a (by subst i'; rfl)
    simp [slotShift,hi]
  · rfl

theorem guard_head_local {t : ℕ} [NeZero t] (B : ZMod t → s.GuardBlock)
    (i : ZMod t) (row : WangSlot k m) (q : Query)
    (hB : B i = s.slotBlock row q)
    (hsep : ∀ j, j ≠ i → ∀ a,
      (B j).enterShift (axisRow row a) = 0 ∧ (B j).headShift (axisRow row a) = 0)
    (z : ExitValues s B × HeadValues s B) (a : Bool) :
    (s.guardShift B z).2 (axisRow row a) =
      (if z.1 (i-1) = 0 then 0 else (s.slotBlock row q).enterShift (axisRow row a)) +
      (if z.2 i = 0 then 0 else (s.slotBlock row q).headShift (axisRow row a)) := by
  unfold guardShift
  simp only [Finset.sum_apply]
  have he (j : ZMod t) (hj : j ∈ Finset.univ) (hne : j ≠ i) :
    (((if z.1 (j-1) = 0 then 0 else (B j).enterShift) +
      (if z.2 j = 0 then 0 else (B j).headShift)) (axisRow row a)) = 0 := by
    obtain ⟨h₁,h₂⟩ := hsep j hne a
    simp only [Pi.add_apply]
    split <;> split <;> simp only [Pi.zero_apply,h₁,h₂,add_zero,zero_add]
  rw [Finset.sum_eq_single i (fun j hj hn => he j hj hn) (by simp)]
  simp only [Pi.add_apply]
  split <;> split <;> simp only [Pi.zero_apply,hB]

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
