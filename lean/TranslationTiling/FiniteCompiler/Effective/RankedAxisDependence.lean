import TranslationTiling.FiniteCompiler.Effective.RankedAxisModel
import TranslationTiling.FiniteCompiler.Effective.RankedAxisObservations
import TranslationTiling.FiniteCompiler.Effective.AxisSlotDependence

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

def markerControls (i : WangSlot k m) (j : RankedAxis.Marker) : Set (RankedRow k m) :=
  {r | r = axisRow i false ∨ (2 ≤ j.val ∧ r = axisRow i true)}

def fallbackControls (g : Bool) (i : Fin m) (a : Bool) : Set (RankedRow k m) :=
  Set.range fun d : Fin k => axisRow (g,d,i) a

def outputAt {Y : Type*} [AddCommGroup Y] (o : SharedCoordinates.Outputs s.layout)
    (ψ : Factor s.layout →+ Y) (x : SharedCoordinates.Base s.layout) :=
  ψ (SharedCoordinates.point s.layout o x).2

def dependenceTests {Y : Type*} [AddCommGroup Y] (ψ : Factor s.layout →+ Y)
    (g : Bool) (controls : Set (RankedRow k m)) : List (Finset (SharedCoordinates.Ambient s.layout)) :=
  productInvariance s.layout ψ ((1,-AxisParameters.slopeNumber g),0) ::
    ((Finset.univ.filter fun i => i ∉ controls).toList.map fun i =>
      productInvariance s.layout ψ (lowStep s.layout i))

theorem dependenceTests_iff {Y : Type*} [AddCommGroup Y] (ψ : Factor s.layout →+ Y)
    (g : Bool) (controls : Set (RankedRow k m))
    (o : SharedCoordinates.Outputs s.layout) :
    (∀ F ∈ s.dependenceTests ψ g controls, Tiles F (Set.range (SharedCoordinates.point s.layout o))) ↔
      ∀ x y, AxisParameters.slotLine g x.1 = AxisParameters.slotLine g y.1 →
        (∀ i ∈ controls, x.2 i = y.2 i) → s.outputAt o ψ x = s.outputAt o ψ y := by
  let f := s.outputAt o ψ
  constructor
  · intro h x y hl hk
    have hx := (productInvariance_iff s.layout _ _ o).mp (h _
      (List.mem_cons_self ..))
    have hlow (i : RankedRow k m) (hi : i ∉ controls) : ∀ v, f (v-lowStep s.layout i) = f v :=
      (productInvariance_iff s.layout _ _ o).mp (h _
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,by simp [hi],rfl⟩)))
    have h1 := factor_line s.layout f (AxisParameters.slopeNumber g) hx x.1 x.2
    have h2 := factor_line s.layout f (AxisParameters.slopeNumber g) hx y.1 y.2
    change f x = f ((0,AxisParameters.slotLine g x.1),x.2) at h1
    change f y = f ((0,AxisParameters.slotLine g y.1),y.2) at h2
    change f x = f y
    rw [h1,h2,hl]
    exact factor_selected_lows s.layout f controls hlow _ _ _ hk
  · intro h F hF
    rcases List.mem_cons.mp hF with rfl | hF
    · apply (productInvariance_iff s.layout _ _ o).mpr
      intro x
      apply h
      · exact AxisParameters.slotLine_sub g x.1 (1,-AxisParameters.slopeNumber g) (by simp)
      · intro i _
        simp
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hF
      have hi' : i ∉ controls := by simpa using hi
      apply (productInvariance_iff s.layout _ _ o).mpr
      intro x
      apply h
      · simp [lowStep]
      · intro j hj
        have hne : j ≠ i := fun he => hi' (he ▸ hj)
        simp [lowStep,hne]

abbrev markerFunction (i : WangSlot k m) (j : RankedAxis.Marker) :=
  ZMod (s.low i false) → ZMod (s.low i true) → ZMod (s.marker i j)

def slotLows (i : WangSlot k m) (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
    ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j :=
  Function.update (Function.update 0 (axisRow i false) u) (axisRow i true) v

@[simp] theorem slotLows_first (i : WangSlot k m) (u : ZMod (s.low i false))
    (v : ZMod (s.low i true)) : s.slotLows i u v (axisRow i false) = u := by
  unfold slotLows
  exact (Function.update_of_ne (show axisRow i false ≠ axisRow i true by simp [axisRow])
    (show SharedCoordinates.Low s.layout (axisRow i true) from v)
    (Function.update 0 (axisRow i false)
      (show SharedCoordinates.Low s.layout (axisRow i false) from u))).trans (Function.update_self ..)

@[simp] theorem slotLows_second (i : WangSlot k m) (u : ZMod (s.low i false))
    (v : ZMod (s.low i true)) : s.slotLows i u v (axisRow i true) = v := by
  unfold slotLows
  exact Function.update_self ..

def markerProfile (o : SharedCoordinates.Outputs s.layout) (i : WangSlot k m)
    (j : RankedAxis.Marker) (line : ℤ) : s.markerFunction i j :=
  fun u v => s.outputAt o (s.observeMarker i j) ((0,line),s.slotLows i u v)

def MarkerDepends (o : SharedCoordinates.Outputs s.layout) : Prop :=
  ∀ i j F, F ∈ s.dependenceTests (s.observeMarker i j) i.1 (markerControls i j) →
    Tiles F (Set.range (SharedCoordinates.point s.layout o))

def FallbackDepends (o : SharedCoordinates.Outputs s.layout) : Prop :=
  ∀ g i a F, F ∈ s.dependenceTests (s.observeFallback (g,i,a,false)) g (fallbackControls g i a) →
    Tiles F (Set.range (SharedCoordinates.point s.layout o))

theorem marker_factors (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (i : WangSlot k m) (j : RankedAxis.Marker) (x : SharedCoordinates.Base s.layout) :
    s.outputAt o (s.observeMarker i j) x =
      s.markerProfile o i j (AxisParameters.slotLine i.1 x.1)
        (s.atAxis x i false) (s.atAxis x i true) := by
  apply (s.dependenceTests_iff _ _ _ o).mp (hd i j)
  · simp [AxisParameters.slotLine]
  · intro r hr
    rcases hr with rfl | ⟨_,rfl⟩
    · simp only [slotLows_first]
    · simp only [slotLows_second]

theorem dedicated_independent (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (i : WangSlot k m) (j : RankedAxis.Marker) (hj : j.val < 2)
    (line : ℤ) (u : ZMod (s.low i false)) (v w : ZMod (s.low i true)) :
    s.markerProfile o i j line u v = s.markerProfile o i j line u w := by
  apply (s.dependenceTests_iff _ _ _ o).mp (hd i j)
  · rfl
  · intro r hr
    rcases hr with rfl | ⟨h,_⟩
    · change s.slotLows i u v (axisRow i false) = s.slotLows i u w (axisRow i false)
      exact (s.slotLows_first i u v).trans (s.slotLows_first i u w).symm
    · omega

def Active (o : SharedCoordinates.Outputs s.layout) (i : WangSlot k m) (j : RankedAxis.Marker)
    (line : ℤ) (a : Bool) : Prop :=
  let f := s.markerProfile o i j line
  if a then ∃ u v w, f u v ≠ f u w else ∃ u v w, f u w ≠ f v w

def flags (o : SharedCoordinates.Outputs s.layout) (i : WangSlot k m) (line : ℤ) :
    RankedAxis.Flags := fun t =>
  if h : t.val < 2 then decide (s.Active o i (RankedAxis.dedicated ⟨t.val,h⟩) line false)
  else if h' : t.val < 5 then
    decide (s.Active o i (RankedAxis.flexible ⟨t.val-2,by omega⟩) line false)
  else decide (s.Active o i (RankedAxis.flexible ⟨t.val-5,by omega⟩) line true)

@[simp] theorem firstFlag_flags (o : SharedCoordinates.Outputs s.layout) (i : WangSlot k m) (line : ℤ)
    (j : Fin 2) :
    RankedAxis.firstFlag (s.flags o i line) j = true ↔
      s.Active o i (RankedAxis.dedicated j) line false := by
  simp only [RankedAxis.firstFlag,flags,j.isLt,dite_true]
  exact decide_eq_true_iff

@[simp] theorem flexFlag_flags (o : SharedCoordinates.Outputs s.layout) (i : WangSlot k m) (line : ℤ)
    (j : Fin 3) (a : Bool) :
    RankedAxis.flexFlag (s.flags o i line) a j = true ↔
      s.Active o i (RankedAxis.flexible j) line a := by
  cases a
  · have h : (2+j.val) < 5 := by omega
    simp [RankedAxis.flexFlag,flags,h,show ¬ (2+j.val < 2) by omega]
  · have h : ¬ (2+3+j.val < 5) := by omega
    simp [RankedAxis.flexFlag,flags,h,show ¬ (2+3+j.val < 2) by omega,
      show 2+3+j.val-5 = j.val by omega]

theorem inactive_first {o : SharedCoordinates.Outputs s.layout} {i : WangSlot k m} {j : RankedAxis.Marker}
    {line : ℤ} (h : ¬ s.Active o i j line false) :
    ∀ (u v : ZMod (s.low i false)) (w : ZMod (s.low i true)),
      s.markerProfile o i j line u w = s.markerProfile o i j line v w := by
  simpa only [Active,Bool.false_eq_true,ite_false,not_exists,not_not] using h

theorem inactive_second {o : SharedCoordinates.Outputs s.layout} {i : WangSlot k m} {j : RankedAxis.Marker}
    {line : ℤ} (h : ¬ s.Active o i j line true) :
    ∀ (u : ZMod (s.low i false)) (v w : ZMod (s.low i true)),
      s.markerProfile o i j line u v = s.markerProfile o i j line u w := by
  simpa only [Active,ite_true,not_exists,not_not] using h

theorem model_markerProfile (old : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (j : RankedAxis.Marker) (line : ℤ)
    (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
    s.markerProfile (s.model old pick) i j line u v = s.markerValue i j (pick i line) u v := by
  simp [markerProfile,outputAt,markerAt,stateAt,AxisParameters.slotLine,atAxis]

theorem markerValue_early (i : WangSlot k m) (j : RankedAxis.Marker)
    {t : RankedAxis.State} (he : RankedAxis.early t = some j)
    (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
    s.markerValue i j t u v = ((s.blocks i false (some j)).C u).2 :=
  if_pos he

theorem markerValue_late (i : WangSlot k m) (j : RankedAxis.Marker)
    {t : RankedAxis.State} (he : RankedAxis.early t ≠ some j)
    (hl : RankedAxis.late t = some j) (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
    s.markerValue i j t u v = ((s.blocks i true (some j)).C v).2 :=
  (if_neg he).trans (if_pos hl)

theorem markerValue_absent (i : WangSlot k m) (j : RankedAxis.Marker)
    {t : RankedAxis.State} (he : RankedAxis.early t ≠ some j)
    (hl : RankedAxis.late t ≠ some j) (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
    s.markerValue i j t u v = 0 :=
  (if_neg he).trans (if_neg hl)

theorem model_active_iff (old : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (j : RankedAxis.Marker) (line : ℤ) (a : Bool) :
    s.Active (s.model old pick) i j line a ↔ RankedAxis.onAxis (pick i line) a = some j := by
  unfold Active
  simp only [s.model_markerProfile]
  by_cases he : RankedAxis.early (pick i line) = some j
  · have hlate : RankedAxis.late (pick i line) ≠ some j :=
      fun h => RankedAxis.early_late_distinct (pick i line) j ⟨he,h⟩
    cases a
    · obtain ⟨u,v,h⟩ := s.markerBlock_nonconstant i false j
      simp only [Bool.false_eq_true,ite_false,RankedAxis.onAxis,markerValue_early s i j he]
      exact ⟨fun _ => he,fun _ => ⟨u,v,0,h⟩⟩
    · simp only [RankedAxis.onAxis,ite_true,markerValue_early s i j he,hlate]
      exact iff_false_intro (by rintro ⟨u,v,w,h⟩; exact h rfl)
  · by_cases hl : RankedAxis.late (pick i line) = some j
    · cases a
      · simp only [Bool.false_eq_true,ite_false,RankedAxis.onAxis,markerValue_late s i j he hl,he]
        exact iff_false_intro (by rintro ⟨u,v,w,h⟩; exact h rfl)
      · obtain ⟨u,v,h⟩ := s.markerBlock_nonconstant i true j
        simp only [ite_true,RankedAxis.onAxis,markerValue_late s i j he hl]
        exact ⟨fun _ => hl,fun _ => ⟨0,u,v,h⟩⟩
    · cases a <;> simp [RankedAxis.onAxis,markerValue_absent s i j he hl,he,hl]

theorem model_markerDepends (old : FourValueOutputGraph 0) (pick : Picker k m) :
    s.MarkerDepends (s.model old pick) := by
  intro i j
  apply (s.dependenceTests_iff _ _ _ _).mpr
  intro x y hl hk
  simp only [outputAt,observeMarker_model,markerAt,stateAt,hl]
  let t := pick i (AxisParameters.slotLine i.1 y.1)
  change s.markerValue i j t (s.atAxis x i false) (s.atAxis x i true) =
    s.markerValue i j t (s.atAxis y i false) (s.atAxis y i true)
  have h₀ := hk (axisRow i false) (Or.inl rfl)
  by_cases he : RankedAxis.early t = some j
  · simp only [markerValue_early s i j he]
    exact congrArg (fun z => ((s.blocks i false (some j)).C z).2) h₀
  · by_cases hh : RankedAxis.late t = some j
    · have h₁ := hk (axisRow i true) (Or.inr ⟨RankedAxis.late_flexible _ _ hh,rfl⟩)
      simp only [markerValue_late s i j he hh]
      exact congrArg (fun z => ((s.blocks i true (some j)).C z).2) h₁
    · simp only [markerValue_absent s i j he hh]

theorem model_fallbackDepends (old : FourValueOutputGraph 0) (pick : Picker k m) :
    s.FallbackDepends (s.model old pick) := by
  intro g i a
  apply (s.dependenceTests_iff _ _ _ _).mpr
  intro x y hl hk
  simp only [outputAt,observeFallback_model]
  apply Finset.sum_congr rfl
  intro d _
  have h := hk (axisRow (g,d,i) a) ⟨d,rfl⟩
  let row : WangSlot k m := (g,d,i)
  let f (l : ℤ) (z : ZMod (s.low row a)) :=
    ((s.blocks row a (RankedAxis.onAxis (pick row l) a)).C z).1
  change f (AxisParameters.slotLine g x.1) (s.atAxis x row a) =
    f (AxisParameters.slotLine g y.1) (s.atAxis y row a)
  exact congrArg₂ f hl h

theorem flags_model (old : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (line : ℤ) :
    s.flags (s.model old pick) i line = RankedAxis.modelFlags (pick i line) := by
  funext j
  by_cases h : j.val < 2
  · simp [flags,RankedAxis.modelFlags,h,s.model_active_iff,RankedAxis.onAxis,RankedAxis.dedicated,
      Fin.ofNat,Nat.mod_eq_of_lt (show j.val < 5 by omega)]
  · by_cases h' : j.val < 5
    · have he : j.val - 2 + 2 = j.val := by omega
      simp [flags,RankedAxis.modelFlags,h,h',s.model_active_iff,RankedAxis.onAxis,RankedAxis.flexible,
        Fin.ofNat,Nat.mod_eq_of_lt h',he]
    · have he : j.val - 5 + 2 = j.val - 3 := by omega
      have hj : j.val - 3 < 5 := by omega
      simp [flags,RankedAxis.modelFlags,h,h',s.model_active_iff,RankedAxis.onAxis,RankedAxis.flexible,
        Fin.ofNat,Nat.mod_eq_of_lt hj,he]

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
