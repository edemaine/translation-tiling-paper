import TranslationTiling.FiniteCompiler.Effective.CommonSlotFrame
import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticCycle
import TranslationTiling.FiniteCompiler.Effective.FourValueDigits
import TranslationTiling.FiniteCompiler.Effective.CommonSlotObservations

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open SharedCoordinates Packed
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : SlotParameters k m)

abbrev RowLabel : SlotRow k m → Type
  | .inl i => ArithmeticMarkers.CommonEight.CycleLabel i
  | .inr (.inl _) => Fin 3
  | .inr (.inr _) => Unit

def Observed (i : SlotRow k m) (a : RowLabel i) : Type :=
  match i with
  | .inl j => ArithmeticMarkers.CommonEight.baseFrame.CycleObserved j a
  | .inr (.inl j) => ZMod (s.marker j a)
  | .inr (.inr _) => ZMod 1

instance observed_add (i : SlotRow k m) (a : RowLabel i) : AddCommGroup (s.Observed i a) := by
  rcases i with i | i | i <;> unfold Observed <;> infer_instance

instance observed_fintype (i : SlotRow k m) (a : RowLabel i) : Fintype (s.Observed i a) := by
  rcases i with i | i | i
  · exact ArithmeticMarkers.CommonEight.baseFrame.cycleFinite i a
  · haveI : NeZero (s.marker i a) := ⟨(s.prime_isPrime (.inl (i,some a))).ne_zero⟩
    exact inferInstanceAs (Fintype (ZMod (s.marker i a)))
  · exact inferInstanceAs (Fintype (ZMod 1))

instance observed_decEq (i : SlotRow k m) (a : RowLabel i) : DecidableEq (s.Observed i a) :=
  Classical.decEq _

def readForRow (i : SlotRow k m) (a : RowLabel i) : Factor s.layout →+ s.Observed i a :=
  match i with
  | .inl j => s.arithmeticRead j a
  | .inr (.inl j) => s.observeMarker j a
  | .inr (.inr _) => 0

def cycleRead (a : ∀ i : SlotRow k m, RowLabel i) : Factor s.layout →+ (∀ i, s.Observed i (a i)) :=
  AddMonoidHom.pi fun i => s.readForRow i (a i)

/-- Only rows with the same arithmetic slope share a physical output. -/
def cycleOwner : SlotRow k m → SlotRow k m
  | .inl i => .inl (ArithmeticMarkers.CommonEight.storage i)
  | .inr i => .inr i

def ownerRead (i : SlotRow k m) (a : RowLabel i) :
    ZMod (s.layout.firstSize (cycleOwner i)) × ZMod (s.layout.secondSize (cycleOwner i)) →+ s.Observed i a :=
  match i with
  | .inl j => ArithmeticMarkers.CommonEight.baseFrame.usefulCycleRead j a
  | .inr (.inl j) => (s.markerRead j a).comp (AddMonoidHom.snd ..)
  | .inr (.inr _) => 0

theorem ownerRead_surjective (i : SlotRow k m) (a : RowLabel i) :
    Function.Surjective (s.ownerRead i a) := by
  rcases i with i | i | i
  · exact ArithmeticMarkers.CommonEight.baseFrame.usefulCycleRead_surj i a
  · intro y
    obtain ⟨z,hz⟩ := ZMod.castHom_surjective (Finset.dvd_prod_of_mem (s.marker i) (Finset.mem_univ a)) y
    exact ⟨(0,z),hz⟩
  · exact fun _ => ⟨0,Subsingleton.elim (α := ZMod 1) _ _⟩

theorem cycleRead_selected {J : Type*} (rows : J → SlotRow k m)
    (distinct : Function.Injective (cycleOwner ∘ rows)) (a : ∀ i : SlotRow k m, RowLabel i) :
    Function.Surjective (fun v : SharedCoordinates.Ambient s.layout =>
      (baseProjection s.layout v,fun j => s.cycleRead a v.2 (rows j))) := by
  let place : J ↪ SlotRow k m := ⟨cycleOwner ∘ rows,distinct⟩
  have h := selectedReads_surjective s.layout place
    (fun j => s.ownerRead (rows j) (a (rows j))) (fun j => s.ownerRead_surjective _ _)
  convert h using 1
  funext v
  refine Prod.ext rfl (funext fun j => ?_)
  change s.readForRow (rows j) (a (rows j)) v.2 = s.ownerRead (rows j) (a (rows j)) _
  have auxiliary (i : SlotRow k m) : s.readForRow i (a i) v.2 =
      s.ownerRead i (a i) (privateUseful s.layout (cycleOwner i) v.2) := by
    rcases i with i | i | i <;> rfl
  exact auxiliary (rows j)

def labelSubgroup (i : SlotRow k m) (a : RowLabel i) : AddSubgroup (SharedCoordinates.Low s.layout i) :=
  match i with
  | .inl _ => ⊤
  | .inr (.inl _) => ⊤
  | .inr (.inr _) => ⊥

def labelStep (i : SlotRow k m) (a : RowLabel i) : s.labelSubgroup i a :=
  match i with
  | .inl _ => ⟨1,AddSubgroup.mem_top _⟩
  | .inr (.inl _) => ⟨1,AddSubgroup.mem_top _⟩
  | .inr (.inr _) => 0

theorem labelStep_spans (i : SlotRow k m) (a : RowLabel i) (u : SharedCoordinates.Low s.layout i)
    (hu : u ∈ s.labelSubgroup i a) :
    ∃ n : ℕ, n • (s.labelStep i a : SharedCoordinates.Low s.layout i) = u := by
  rcases i with i | i | i
  · exact ⟨u.val,by rw [nsmul_eq_mul,show ((s.labelStep (.inl i) a : s.labelSubgroup (.inl i) a) : SharedCoordinates.Low s.layout (.inl i)) = 1 from rfl,mul_one,ZMod.natCast_zmod_val]⟩
  · change ∃ n : ℕ, n • (1 : SharedCoordinates.Low s.layout (Sum.inr (Sum.inl i))) = u
    exact ⟨u.val,by rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩
  · have h : u = 0 := AddSubgroup.mem_bot.mp hu
    exact ⟨0,by simp [h]⟩

section Cycle
variable [Fintype (Factor s.layout)]

def rowCycleMask {t : ℕ} [NeZero t] (cycle : ZMod t ↪ SlotRow k m)
    (a : ∀ i : SlotRow k m, RowLabel i) : Finset (SharedCoordinates.Ambient s.layout) :=
  productCycle s.layout cycle (fun j => s.labelSubgroup (cycle j) (a (cycle j)))
    (fun j => s.labelStep (cycle j) (a (cycle j))) (s.cycleRead a)

theorem rowCycleMask_vertical {t : ℕ} [NeZero t] (cycle : ZMod t ↪ SlotRow k m)
    (a : ∀ i : SlotRow k m, RowLabel i) {q : SharedCoordinates.Ambient s.layout}
    (hq : q ∈ s.rowCycleMask cycle a) : q.1 = 0 := by
  have h := @productCycle_vertical (SlotRow k m) _ s.layout _
    (fun i => s.Observed i (a i)) _ _ _ t _ cycle
    (fun j => s.labelSubgroup (cycle j) (a (cycle j)))
    (fun j => s.labelStep (cycle j) (a (cycle j))) (s.cycleRead a) q
  exact h hq

theorem rowCycleMask_iff {t : ℕ} [NeZero t] (cycle : ZMod t ↪ SlotRow k m)
    (a : ∀ i : SlotRow k m, RowLabel i)
    (distinct : Function.Injective (cycleOwner ∘ cycle))
    (o : SharedCoordinates.Outputs s.layout)
    (f : Plane → (∀ i, SharedCoordinates.Low s.layout i) →
      ∀ j, SharedCoordinates.Low s.layout (cycle j) → s.Observed (cycle j) (a (cycle j)))
    (h : ∀ x u v, Frozen s.layout cycle u v → ∀ j,
      s.cycleRead a (SharedCoordinates.point s.layout o (x,v)).2 (cycle j) = f x u j (v (cycle j))) :
    Tiles (s.rowCycleMask cycle a) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x u, ∃ j, ¬ DigitActive (f x u j) (s.labelSubgroup (cycle j) (a (cycle j))) :=
  productCycle_frozen_iff s.layout cycle _ _ (fun j => s.labelStep_spans (cycle j) (a (cycle j)))
    _ (s.cycleRead_selected cycle distinct a) o f h

/-- The mask has the graph-kernel mass even when the surrounding tests
have no common solution. The graph with zero outputs suffices here. -/
theorem rowCycleMask_satisfiable {t : ℕ} [NeZero t] (cycle : ZMod t ↪ SlotRow k m)
    (distinct : Function.Injective (cycleOwner ∘ cycle))
    (a : ∀ i : SlotRow k m, RowLabel i) :
    ∃ o : SharedCoordinates.Outputs s.layout,
      Tiles (s.rowCycleMask cycle a) (Set.range (SharedCoordinates.point s.layout o)) := by
  let o : SharedCoordinates.Outputs s.layout := ⟨0,0,0⟩
  refine ⟨o,(s.rowCycleMask_iff cycle a distinct o (fun _ _ _ _ => 0) ?_).mpr ?_⟩
  · intro x u v _ j
    change s.readForRow (cycle j) (a (cycle j)) _ = 0
    generalize cycle j = i
    rcases i with i | i | i
    · change ArithmeticMarkers.CommonEight.baseFrame.usefulCycleRead i (a (.inl i)) 0 = 0
      exact map_zero _
    · change s.markerRead i (a (.inr (.inl i))) 0 = 0
      exact map_zero _
    · rfl
  · intro x u
    exact ⟨0,fun ⟨_,_,_,hn⟩ => hn rfl⟩

end Cycle
end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
