import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardRoles

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped Classical BigOperators
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)
variable {t : ℕ} [NeZero t] (R : ZMod t → GuardRole k m)

def exitDifference (o : SharedCoordinates.Outputs s.layout) (x : SharedCoordinates.Base s.layout)
    (i : ZMod t) : s.Observed ((s.blocksOfRoles R) i).exit :=
  let B := s.blocksOfRoles R
  s.outputAt o (s.observe (B i).exit) x -
    s.outputAt o (s.observe (B i).exit) (x - (0,(B i).enterShift+(B i).headShift))

def headDifference (o : SharedCoordinates.Outputs s.layout) (x : SharedCoordinates.Base s.layout)
    (i : ZMod t) : s.OptionalObserved ((s.blocksOfRoles R) i).head :=
  let B := s.blocksOfRoles R
  s.outputAt o (s.observeOptional (B i).head) x -
    s.outputAt o (s.observeOptional (B i).head) (x - (0,(B i).enterShift))

/-- It suffices to find a single board point with all required differences
nonzero. A block with no first read has zero first-read displacement. -/
theorem role_guard_collision (hR : Function.Injective (fun i => (R i).row))
    (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o)
    (x : SharedCoordinates.Base s.layout)
    (hExit : ∀ i, s.exitDifference R o x i ≠ 0)
    (hHead : ∀ i, s.headDifference R o x i = 0 → (s.blocksOfRoles R i).headShift = 0) :
    ¬ Tiles (s.guardMask (s.blocksOfRoles R)) (Set.range (SharedCoordinates.point s.layout o)) := by
  intro ht
  let B := s.blocksOfRoles R
  let a := s.exitDifference R o x
  let b := s.headDifference R o x
  have ha (i : ZMod t) : a i ≠ 0 := hExit i
  apply block_guard_collision (s.guardHead B o x) (s.guardTail B o x) a b ha
  · intro i
    have hb : (if b i = 0 then 0 else (B i).headShift) = (B i).headShift := by
      split
      · exact (hHead i ‹_›).symm
      · rfl
    unfold guardTail guardLocal
    simp only [ite_true,ite_eq_right (ha (i-1)),hb,add_zero,sub_zero,Prod.mk_zero_zero]
    rfl
  · intro i
    unfold guardHead guardLocal
    simp only [ite_true,ite_eq_right (ha (i-1)),add_zero,sub_zero,Prod.mk_zero_zero]
    rfl
  · exact ((s.role_guard_iff R hR o hd).mp ht x).1

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
