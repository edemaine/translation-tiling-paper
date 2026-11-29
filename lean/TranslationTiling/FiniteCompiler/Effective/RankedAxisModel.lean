import TranslationTiling.FiniteCompiler.Effective.RankedAxisArithmetic
import TranslationTiling.FiniteCompiler.Effective.AxisSlotModel

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

abbrev Picker (k m : ℕ) := WangSlot k m → ℤ → RankedAxis.State

def stateAt (pick : Picker k m) (i : WangSlot k m) (x : Plane) : RankedAxis.State :=
  pick i (AxisParameters.slotLine i.1 x)

abbrev atAxis (x : SharedCoordinates.Base s.layout) (i : WangSlot k m) (a : Bool) :
    ZMod (s.low i a) := x.2 (axisRow i a)

def markerValue (i : WangSlot k m) (j : RankedAxis.Marker) (state : RankedAxis.State)
    (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) : ZMod (s.marker i j) :=
  if RankedAxis.early state = some j then ((s.blocks i false (some j)).C u).2
  else if RankedAxis.late state = some j then ((s.blocks i true (some j)).C v).2
  else 0

def markerAt (pick : Picker k m) (i : WangSlot k m) (j : RankedAxis.Marker)
    (x : SharedCoordinates.Base s.layout) : ZMod (s.marker i j) :=
  s.markerValue i j (stateAt pick i x.1) (s.atAxis x i false) (s.atAxis x i true)

def fallbackContribution (pick : Picker k m) (g : Bool) (d : Fin k) (i : Fin m) (a : Bool)
    (x : SharedCoordinates.Base s.layout) : ZMod (s.fallback (g,i,a,false)) :=
  let row : WangSlot k m := (g,d,i)
  ((s.blocks row a (RankedAxis.onAxis (stateAt pick row x.1) a)).C (s.atAxis x row a)).1

def oldBase (x : SharedCoordinates.Base s.layout) : FourValueBase 0 :=
  (x.1,fun i => x.2 (.inl i))

def model (old : FourValueOutputGraph 0) (pick : Picker k m) :
    SharedCoordinates.Outputs s.layout where
  fixed x := old.fixed (s.oldBase x)
  privateOutput x
    | .inl i => old.privateOutput (s.oldBase x) i
    | .inr (.inl (i,false)) => (0,(s.markerCRT i).symm (fun j => s.markerAt pick i j x))
    | .inr (.inl (_,true)) => 0
    | .inr (.inr (g,i,a,false)) => (0,∑ d : Fin k, s.fallbackContribution pick g d i a x)
    | .inr (.inr (_,_,_,true)) => 0
  high x
    | .inl i => old.high (s.oldBase x) i
    | .inr (.inl (i,a)) =>
      (s.blocks i a (RankedAxis.onAxis (stateAt pick i x.1) a)).T x.1.1 (s.atAxis x i a)
    | .inr (.inr _) => 0

@[simp] theorem observeMarker_model (old : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (j : RankedAxis.Marker) (x : SharedCoordinates.Base s.layout) :
    s.observeMarker i j (SharedCoordinates.point s.layout (s.model old pick) x).2 =
      s.markerAt pick i j x := by
  change s.markerCRT i ((s.markerCRT i).symm (fun j => s.markerAt pick i j x)) j = _
  exact congrFun ((s.markerCRT i).apply_symm_apply _) j

@[simp] theorem observeFallback_model (old : FourValueOutputGraph 0) (pick : Picker k m)
    (g : Bool) (i : Fin m) (a : Bool) (x : SharedCoordinates.Base s.layout) :
    s.observeFallback (g,i,a,false) (SharedCoordinates.point s.layout (s.model old pick) x).2 =
      ∑ d : Fin k, s.fallbackContribution pick g d i a x :=
  rfl

@[simp] theorem model_high (old : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (a : Bool) (x : SharedCoordinates.Base s.layout) :
    (s.model old pick).high x (axisRow i a) =
      (s.blocks i a (RankedAxis.onAxis (stateAt pick i x.1) a)).T x.1.1 (s.atAxis x i a) :=
  rfl

theorem markerBlock_nonconstant (i : WangSlot k m) (a : Bool) (j : RankedAxis.Marker) :
    ∃ u v, ((s.blocks i a (some j)).C u).2 ≠ ((s.blocks i a (some j)).C v).2 := by
  let D := s.blocks i a (some j)
  let b : Fin (s.blockCounts_exist i a (some j)).choose_spec.choose :=
    ⟨0,(s.blockCounts_exist i a (some j)).choose_spec.choose_spec.2.1⟩
  have : Fact (1 < s.marker i j) := ⟨(s.prime_isPrime (.inl (i,.inr j))).one_lt⟩
  refine ⟨D.decode.symm (.inr (b,0)),D.decode.symm (.inr (b,1)),?_⟩
  change (D.C _).2 ≠ (D.C _).2
  simp only [LabeledBlocks.C_decode_symm_inr]
  change (0 : ZMod (s.marker i j)) ≠ 1
  exact zero_ne_one

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
