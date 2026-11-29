import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardBlocks
import TranslationTiling.FiniteCompiler.Effective.RankedAxisFrame
import TranslationTiling.FiniteCompiler.Effective.FourValueDigits

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped BigOperators Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

/-- A row from the arithmetic construction is a one-read block in the same cycle. -/
def arithmeticBlock (i : FourValueRow 0) (a : FourValueLabel i) : s.GuardBlock where
  exit := .inl i
  head := none
  enterShift := Function.update 0 (.inl i)
    (show SharedCoordinates.Low s.layout (.inl i) from (fourValueStep i a : ℕ))
  headShift := 0

theorem arithmeticBlock_at (i : FourValueRow 0) (a : FourValueLabel i) :
    (s.arithmeticBlock i a).enterShift (.inl i) = (fourValueStep i a : ℕ) :=
  Function.update_self ..

theorem arithmeticBlock_outside (i : FourValueRow 0) (a : FourValueLabel i)
    (j : RankedRow k m) (h : j ≠ .inl i) : (s.arithmeticBlock i a).enterShift j = 0 :=
  Function.update_of_ne h .. |>.trans rfl

variable {t : ℕ} [NeZero t] (B : ZMod t → s.GuardBlock)

private abbrev E := ExitValues s B
private abbrev H := HeadValues s B

def guardLocal (i : ZMod t) (x : SharedCoordinates.Base s.layout)
    (z : s.Observed (B (i-1)).exit) (b : s.OptionalObserved (B i).head) :
    SharedCoordinates.Base s.layout :=
  x - (0,(if z = 0 then 0 else (B i).enterShift)+(if b = 0 then 0 else (B i).headShift))

def guardTail (o : SharedCoordinates.Outputs s.layout) (x : SharedCoordinates.Base s.layout)
    (i : ZMod t) (z : s.Observed (B (i-1)).exit) (b : s.OptionalObserved (B i).head) :=
  s.outputAt o (s.observe (B i).exit) (s.guardLocal B i x z b)

def guardHead (o : SharedCoordinates.Outputs s.layout) (x : SharedCoordinates.Base s.layout)
    (i : ZMod t) (z : s.Observed (B (i-1)).exit) :=
  s.outputAt o (s.observeOptional (B i).head) (s.guardLocal B i x z 0)

/-- Each block owns its arithmetic row or its pair of slot rows. -/
def BlockSupport (L : ZMod t → Set (RankedRow k m)) : Prop :=
  ∀ i j, j ∉ L i → (B i).enterShift j = 0 ∧ (B i).headShift j = 0

theorem guard_eq_local {L : ZMod t → Set (RankedRow k m)}
    (hL : s.BlockSupport B L) (hsep : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (x : SharedCoordinates.Base s.layout) (z : E s B × H s B) (i : ZMod t) :
    let u := x-s.guardShift B z
    let v := s.guardLocal B i x (z.1 (i-1)) (z.2 i)
    u.1 = v.1 ∧ ∀ j ∈ L i, u.2 j = v.2 j := by
  dsimp only
  refine ⟨rfl,?_⟩
  intro j hj
  let F (p : ZMod t) := (if z.1 (p-1) = 0 then 0 else (B p).enterShift)+
    (if z.2 p = 0 then 0 else (B p).headShift)
  have hf (p : ZMod t) (hp : p ≠ i) : F p j = 0 := by
    have hnot : j ∉ L p := fun e => Set.disjoint_left.mp (hsep p i hp) e hj
    obtain ⟨h₁,h₂⟩ := hL p j hnot
    unfold F
    simp only [Pi.add_apply]
    split <;> split <;> simp only [Pi.zero_apply,h₁,h₂,add_zero,zero_add]
  have he : (∑ p : ZMod t, F p) j = F i j := by
    rw [Finset.sum_apply,Finset.sum_eq_single i (fun p _ hp => hf p hp) (by simp)]
  change x.2 j - (∑ p : ZMod t, F p) j = x.2 j - F i j
  rw [he]

/-- Factorization of every read reduces the ordinary mask to the local
functions of the predecessor and, for a long read, its own first read. -/
theorem guard_map_iff (hB : s.DistinctReads B) (o : SharedCoordinates.Outputs s.layout)
    (hF : ∀ x (z : E s B × H s B) i,
      let u := x-s.guardShift B z
      s.outputAt o (s.observe (B i).exit) u = s.guardTail B o x i (z.1 (i-1)) (z.2 i) ∧
      s.outputAt o (s.observeOptional (B i).head) u = s.guardHead B o x i (z.1 (i-1))) :
    Tiles (s.guardMask B) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x, Function.Bijective (fun z : E s B × H s B =>
        ((fun i => z.1 i + s.guardTail B o x i (z.1 (i-1)) (z.2 i)),
          fun i => z.2 i + s.guardHead B o x i (z.1 (i-1)))) := by
  rw [s.guardMask_iff B hB]
  have he (x : SharedCoordinates.Base s.layout) (z : E s B × H s B) :
      z + s.guardObservation B (SharedCoordinates.point s.layout o (x-s.guardShift B z)).2 =
        ((fun i => z.1 i + s.guardTail B o x i (z.1 (i-1)) (z.2 i)),
         fun i => z.2 i + s.guardHead B o x i (z.1 (i-1))) := by
    apply Prod.ext
    · funext i
      exact congrArg (z.1 i + ·) (hF x z i).1
    · funext i
      exact congrArg (z.2 i + ·) (hF x z i).2
  constructor <;> intro h x
  · exact (funext (he x)) ▸ h x
  · exact (funext (he x)).symm ▸ h x

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
