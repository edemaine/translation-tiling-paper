import TranslationTiling.FiniteCompiler.Effective.CommonSlotCycleData
import TranslationTiling.FiniteCompiler.Effective.CommonSlotDependence
import TranslationTiling.FiniteCompiler.Effective.CommonSlotFrame

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open SharedCoordinates Effective Packed
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
noncomputable section

variable {k m : ℕ} (s : SlotParameters k m)

def rowFunctionOn (o : SharedCoordinates.Outputs s.layout) (x : Plane)
    (u₀ : ∀ i, SharedCoordinates.Low s.layout i) (i : SlotRow k m)
    (a : RowLabel i) (u : SharedCoordinates.Low s.layout i) : s.Observed i a :=
  match i with
  | .inl j => ArithmeticMarkers.CommonEight.baseFrame.rowFunction (s.oldSlice o 0) x (fun j => u₀ (.inl j)) j a u
  | .inr (.inl j) => s.markerAt o j a (slotLine j.1 x) u
  | .inr (.inr _) => 0

abbrev rowFunction (o : SharedCoordinates.Outputs s.layout) (x : Plane) := s.rowFunctionOn o x 0

def labelActiveOn (o : SharedCoordinates.Outputs s.layout) (x : Plane)
    (u₀ : ∀ i, SharedCoordinates.Low s.layout i) (i : SlotRow k m) (a : RowLabel i) :=
  DigitActive (s.rowFunctionOn o x u₀ i a) (s.labelSubgroup i a)

def labelActive (o : SharedCoordinates.Outputs s.layout) (x : Plane) (i : SlotRow k m) (a : RowLabel i) :=
  DigitActive (s.rowFunction o x i a) (s.labelSubgroup i a)

theorem labelActive_wang (o : SharedCoordinates.Outputs s.layout) (x : Plane)
    (i : WangSlot k m) (a : Fin 3) :
    s.labelActive o x (wangRow i) a ↔ s.Active o i.1 i.2.1 (slotLine i.1 x) i.2.2 a := by
  constructor
  · rintro ⟨u,v,_,h⟩
    exact ⟨u,v,h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨u,v,AddSubgroup.mem_top _,h⟩

def cycleDependencies (o : SharedCoordinates.Outputs s.layout) : Prop :=
  let Holds := fun F => Tiles F (Set.range (SharedCoordinates.point s.layout o))
  (∀ F ∈ s.arithmeticTiles, Holds F) ∧
  (∀ F ∈ s.anchorTests, Holds F) ∧
  (∀ i j, ∀ F ∈ s.markerTests i j, Holds F)

theorem cycleRead_local {t : ℕ} [NeZero t] (cycle : ZMod t ↪ SlotRow k m)
    (distinct : Function.Injective (cycleOwner ∘ cycle))
    (o : SharedCoordinates.Outputs s.layout) (h : s.cycleDependencies o)
    (a : ∀ i : SlotRow k m, RowLabel i) (x : Plane) (u v : ∀ i, SharedCoordinates.Low s.layout i)
    (hf : Frozen s.layout cycle u v) (j : ZMod t) :
    s.cycleRead a (SharedCoordinates.point s.layout o (x,v)).2 (cycle j) =
      s.rowFunctionOn o x u (cycle j) (a (cycle j)) (v (cycle j)) := by
  generalize he : cycle j = i
  rcases i with i | i | i
  · apply s.arithmetic_privateAt o h.1 h.2.1
    intro b hb hne
    apply (hf (.inl b) ?_).symm
    intro k hk
    have hki : k = j := distinct (by
      change cycleOwner (cycle k) = cycleOwner (cycle j)
      rw [hk,he]
      exact congrArg Sum.inl ((ArithmeticMarkers.CommonEight.group_mem i b).mp hb))
    exact hne (Sum.inl.inj (hk.symm.trans ((congrArg cycle hki).trans he)))
  · exact s.marker_factors o i (a (wangRow i)) (h.2.2 i _) (x,v)
  · rfl

private def defaultLabel : ∀ i : SlotRow k m, RowLabel i
  | .inl i => ⟨0,(by decide +kernel : ∀ i : ArithmeticMarkers.CommonEight.Row,
        0 < ArithmeticMarkers.CommonEight.cycleArity i) i⟩
  | .inr (.inl _) => 0
  | .inr (.inr _) => ()

def assignLabels {W : Type*} (rows : W ↪ SlotRow k m)
    (label : ∀ w, RowLabel (rows w)) (i : SlotRow k m) : RowLabel i :=
  if ha : ∃ w, rows w = i then ha.choose_spec ▸ label ha.choose else defaultLabel i

@[simp] theorem assignLabels_selected {W : Type*} (rows : W ↪ SlotRow k m)
    (label : ∀ w, RowLabel (rows w)) (w : W) :
    assignLabels rows label (rows w) = label w := by
  unfold assignLabels
  let h : ∃ j, rows j = rows w := ⟨w,rfl⟩
  rw [dite_eq_left h]
  have he := rows.injective h.choose_spec
  have hh (u : W) (hu : rows u = rows w) (he : u = w) :
      (hu ▸ label u) = label w := by subst u; rfl
  exact hh _ h.choose_spec he

/-- In any cyclic ordering, the mask forbids simultaneous activation
of all rows in the pattern. -/
theorem pattern_cycle_spec {W : Type} {t : ℕ} [NeZero t] (e : ZMod t ≃ W)
    (rows : W ↪ SlotRow k m) (label : ∀ w, RowLabel (rows w))
    (distinct : Function.Injective (cycleOwner ∘ rows))
    (o : SharedCoordinates.Outputs s.layout) (hd : s.cycleDependencies o) :
    Tiles (s.rowCycleMask (e.toEmbedding.trans rows) (assignLabels rows label))
        (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x u, ∃ w, ¬ s.labelActiveOn o x u (rows w) (label w) := by
  let cycle : ZMod t ↪ SlotRow k m := e.toEmbedding.trans rows
  let a : (i : SlotRow k m) → RowLabel i := assignLabels rows label
  change (Tiles (s.rowCycleMask cycle a) _ ↔ _)
  have hdist : Function.Injective (cycleOwner ∘ cycle) := distinct.comp e.injective
  rw [s.rowCycleMask_iff cycle a hdist o (fun x u j => s.rowFunctionOn o x u (cycle j) (a (cycle j)))
    (s.cycleRead_local cycle hdist o hd a)]
  constructor
  · intro h x u
    obtain ⟨j,hj⟩ := h x u
    refine ⟨e j,?_⟩
    change ¬ s.labelActiveOn o x u (rows (e j)) (assignLabels rows label (rows (e j))) at hj
    rwa [assignLabels_selected] at hj
  · intro h x u
    obtain ⟨w,hw⟩ := h x u
    refine ⟨e.symm w,?_⟩
    change ¬ s.labelActiveOn o x u (rows (e (e.symm w))) (assignLabels rows label (rows (e (e.symm w))))
    rw [e.apply_symm_apply,assignLabels_selected]
    exact hw

/-- A nonempty partial pattern of distinct rows uses one vertical mask. -/
theorem exists_pattern_mask {W : Type} [Fintype W] [Nonempty W]
    (rows : W ↪ SlotRow k m) (label : ∀ w, RowLabel (rows w))
    (distinct : Function.Injective (cycleOwner ∘ rows)) :
    ∃ F : Finset (SharedCoordinates.Ambient s.layout),
      (∀ x ∈ F, x.1 = 0) ∧
      (∃ o : SharedCoordinates.Outputs s.layout, Tiles F (Set.range (SharedCoordinates.point s.layout o))) ∧
      ∀ (o : SharedCoordinates.Outputs s.layout), s.cycleDependencies o →
        (Tiles F (Set.range (SharedCoordinates.point s.layout o)) ↔
          ∀ x u, ∃ w, ¬ s.labelActiveOn o x u (rows w) (label w)) := by
  have : NeZero (Fintype.card W) := ⟨Fintype.card_ne_zero⟩
  let e := (ZMod.finEquiv (Fintype.card W)).toEquiv.symm.trans (Fintype.equivFin W).symm
  let cycle := e.toEmbedding.trans rows
  let a := assignLabels rows label
  let F := @rowCycleMask k m s (s.finiteFactor) (Fintype.card W) _ cycle a
  refine ⟨F,fun x => @rowCycleMask_vertical k m s (s.finiteFactor) (Fintype.card W) _ cycle a x,
    @rowCycleMask_satisfiable k m s (s.finiteFactor) (Fintype.card W) _ cycle (distinct.comp e.injective) a,?_⟩
  exact s.pattern_cycle_spec e rows label distinct

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
