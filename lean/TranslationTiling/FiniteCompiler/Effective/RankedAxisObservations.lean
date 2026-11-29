import TranslationTiling.FiniteCompiler.Effective.RankedAxisFinite
import TranslationTiling.FiniteCompiler.SharedActivationBatch

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical
noncomputable section

abbrev Observation (k m : ℕ) :=
  FourValueRow 0 ⊕ ((WangSlot k m × RankedAxis.Marker) ⊕ AxisFallback m)

variable {k m : ℕ} (s : RankedAxisParameters k m)

def Observed : Observation k m → Type
  | .inl i => ZMod ((fourValueLayout 0).firstSize i) × ZMod ((fourValueLayout 0).secondSize i)
  | .inr (.inl (i,j)) => ZMod (s.marker i j)
  | .inr (.inr i) => ZMod (s.fallback i)

instance observedGroup (j : Observation k m) : AddCommGroup (s.Observed j) := by
  rcases j with i | ⟨i,j⟩ | i <;> unfold Observed <;> infer_instance

instance observedFintype (j : Observation k m) : Fintype (s.Observed j) := by
  rcases j with i | ⟨i,j⟩ | i <;> unfold Observed <;> infer_instance

instance observedDecEq (j : Observation k m) : DecidableEq (s.Observed j) :=
  Classical.decEq _

def observe (j : Observation k m) : Factor s.layout →+ s.Observed j :=
  match j with
  | .inl i => privateUseful s.layout (.inl i)
  | .inr (.inl (i,l)) => s.observeMarker i l
  | .inr (.inr i) => s.observeFallback i

def observeAll : Factor s.layout →+ (∀ j : Observation k m, s.Observed j) :=
  AddMonoidHom.pi s.observe

def privateFromObservations (y : ∀ j : Observation k m, s.Observed j) :
    ∀ i : RankedRow k m, ZMod (s.layout.firstSize i) × ZMod (s.layout.secondSize i)
  | .inl i => y (.inl i)
  | .inr (.inl (i,false)) => (0,(s.markerCRT i).symm fun j => y (.inr (.inl (i,j))))
  | .inr (.inl (_,true)) => 0
  | .inr (.inr i) => (0,y (.inr (.inr i)))

theorem target (x : SharedCoordinates.Base s.layout)
    (y : ∀ j : Observation k m, s.Observed j) (z : ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j) :
    ∃ v : SharedCoordinates.Ambient s.layout, baseProjection s.layout v = x ∧
      s.observeAll v.2 = y ∧ ∀ j, highCoordinate s.layout j v = z j := by
  let o : SharedCoordinates.Outputs s.layout :=
    ⟨0, fun _ => s.privateFromObservations y, fun _ => z⟩
  refine ⟨SharedCoordinates.point s.layout o x,baseProjection_point s.layout o x, ?_,?_⟩
  · funext i
    rcases i with i | ⟨i,j⟩ | i
    · rfl
    · change s.markerCRT i ((s.markerCRT i).symm fun j => y (.inr (.inl (i,j)))) j = _
      exact congrFun ((s.markerCRT i).apply_symm_apply _) j
    · rfl
  · intro j
    exact highCoordinate_point s.layout j o x

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
