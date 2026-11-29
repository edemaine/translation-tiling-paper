import TranslationTiling.FiniteCompiler.Effective.RankedAxisActivationSound
import TranslationTiling.FiniteCompiler.SlotActivationComplete

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m) (g : Bool) (d : Fin k)
variable (c : Fin m → RankedAxis.Cap) [NeZero (count c)]

private theorem rotation_congr {K A B : Type*} {a b : ℕ}
    (D : LabeledBlocks K A B a b) {x y : ℤ} (ha : (x : ZMod a) = y) (hb : (x : ZMod b) = y) :
    D.T x = D.T y := by
  ext u
  apply D.decode.injective
  simp only [LabeledBlocks.decode_T]
  rcases D.decode u with ⟨i,u⟩ | ⟨i,u⟩
  · simp [LabeledBlocks.labelRotation,ha]
  · simp [LabeledBlocks.labelRotation,hb]

private theorem first_restore {K A B : Type*} {a b : ℕ} (D : LabeledBlocks K A B a b)
    (u : K) (h : ℤ) :
    (D.C u).1 = (D.C (D.T (-h) u)).1 +
      (if (D.decode u).isLeft then (h : ZMod a) else 0) := by
  simp only [LabeledBlocks.C,LabeledBlocks.decode_T]
  rcases D.decode u with ⟨i,y⟩ | ⟨i,y⟩ <;> simp [LabeledBlocks.labelRotation]

private theorem second_restore {K A B : Type*} {a b : ℕ} (D : LabeledBlocks K A B a b)
    (u : K) (h : ℤ) :
    (D.C u).2 = (D.C (D.T (-h) u)).2 +
      (if (D.decode u).isRight then (h : ZMod b) else 0) := by
  simp only [LabeledBlocks.C,LabeledBlocks.decode_T]
  rcases D.decode u with ⟨i,y⟩ | ⟨i,y⟩ <;> simp [LabeledBlocks.labelRotation]

private def atHigh (z : LowShift s g d c) (a : ActAxis c) :
    ZMod (s.low (g,d,a.val.1) a.val.2) :=
  z (selectedEquiv g d c a)

private def selectedBlock (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (a : ActAxis c) :=
  s.blocks (g,d,a.val.1) a.val.2
    (RankedAxis.onAxis (stateAt pick (g,d,a.val.1) x.1) a.val.2)

private def highIndex :
    (∀ a : ActAxis c, ZMod (s.low (g,d,a.val.1) a.val.2)) ≃ LowShift s g d c :=
  Equiv.piCongrLeft (fun i : {i // i ∈ selectedRows g d c} => SharedCoordinates.Low s.layout i.val)
    (selectedEquiv g d c)

private def rotation (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (z : Shift s g d c) :
    Equiv.Perm (LowShift s g d c) :=
  (s.highIndex g d c).symm.trans
    ((Equiv.piCongrRight fun a : ActAxis c =>
      (Equiv.subLeft (s.atAxis x (g,d,a.val.1) a.val.2)).trans
        ((s.selectedBlock g d c pick x a).T (x.1.1-(s.offset g d c (0,z)).1))).trans
      (s.highIndex g d c))

private theorem atHigh_rotation (pick : Picker k m) (x : SharedCoordinates.Base s.layout)
    (v : ShiftPair s g d c) (a : ActAxis c) :
    s.atHigh g d c (s.rotation g d c pick x v.2 v.1) a =
      (s.selectedBlock g d c pick x a).T (x.1.1-(s.offset g d c (0,v.2)).1)
        (s.atAxis x (g,d,a.val.1) a.val.2 - s.atHigh g d c v.1 a) := by
  unfold rotation atHigh
  change (s.highIndex g d c) _ (selectedEquiv g d c a) = _
  rw [show ∀ z, (s.highIndex g d c) z (selectedEquiv g d c a) = z a from
    fun z => Equiv.piCongrLeft_apply_apply _ _ _ _]
  rfl

private def reference (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (t : LowShift s g d c) :
    SharedCoordinates.Base s.layout :=
  (x.1,fun i => if h : i ∈ selectedRows g d c then
    (s.highIndex g d c (fun a => (s.selectedBlock g d c pick x a).T (-x.1.1)
      (s.atHigh g d c t a))) ⟨i,h⟩
    else x.2 i)

private theorem reference_at (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (t : LowShift s g d c)
    (a : ActAxis c) :
    (s.reference g d c pick x t).2 (selectedEquiv g d c a).val =
      (s.selectedBlock g d c pick x a).T (-x.1.1) (s.atHigh g d c t a) := by
  let i := selectedEquiv g d c a
  let F (a : ActAxis c) :=
    (s.selectedBlock g d c pick x a).T (-x.1.1) (s.atHigh g d c t a)
  have he : (s.reference g d c pick x t).2 i.val = (s.highIndex g d c) F i :=
    dif_pos i.property
  refine he.trans ?_
  exact Equiv.piCongrLeft_apply_apply
    (fun i : {i // i ∈ selectedRows g d c} => SharedCoordinates.Low s.layout i.val)
    (selectedEquiv g d c) F a

private theorem index_fallback (a : ActAxis c) :
    let j := (index c).symm ⟨(a.val.1,.inl a.val.2),a.property⟩
    s.shiftModulus g d c j = s.fallback (g,a.val.1,a.val.2,false) := by
  dsimp only
  simp [shiftModulus,observationTag,fallback]

private theorem index_marker (i : Fin m) (b : RankedAxis.Marker)
    (h : observes c (i,.inr b) = true) :
    let j := (index c).symm ⟨(i,.inr b),h⟩
    s.shiftModulus g d c j = s.marker (g,d,i) b := by
  dsimp only
  simp [shiftModulus,observationTag,marker]

private theorem castInt_eq_congr {p q : ℕ} (h : p = q) (u v : ℤ) (e : (u : ZMod p) = v) :
    (u : ZMod q) = v := by
  subst q
  exact e

private theorem rotation_offset (pick : Picker k m) (x : SharedCoordinates.Base s.layout)
    (v : ShiftPair s g d c) (a : ActAxis c) :
    (s.selectedBlock g d c pick x a).T (x.1.1-(s.offset g d c (0,v.2)).1) =
      (s.selectedBlock g d c pick x a).T (x.1.1-(s.offset g d c v).1) := by
  apply rotation_congr <;> simp only [Int.cast_sub, sub_right_inj]
  · let j := (index c).symm ⟨(a.val.1,.inl a.val.2),a.property⟩
    have he := (s.offset_observed g d c (0,v.2) j).trans (s.offset_observed g d c v j).symm
    exact castInt_eq_congr (s.index_fallback g d c a) _ _ he
  · have hf (st : Option RankedAxis.Marker) :
        (((s.offset g d c (0,v.2)).1 : ℤ) : ZMod (s.secondBlock (g,d,a.val.1) a.val.2 st)) =
          (s.offset g d c v).1 := by
      cases st with
      | none =>
        exact (s.offset_otherFallback g d c (0,v.2) _ _).trans
          (s.offset_otherFallback g d c v _ _).symm
      | some b =>
        by_cases hb : observes c (a.val.1,.inr b) = true
        · let j := (index c).symm ⟨(a.val.1,.inr b),hb⟩
          have he := (s.offset_observed g d c (0,v.2) j).trans (s.offset_observed g d c v j).symm
          exact castInt_eq_congr (s.index_marker g d c _ _ hb) _ _ he
        · exact (s.offset_unobserved g d c (0,v.2) _ _ (Bool.eq_false_of_not_eq_true hb)).trans
            (s.offset_unobserved g d c v _ _ (Bool.eq_false_of_not_eq_true hb)).symm
    exact hf _

private theorem high_source (old : FourValueOutputGraph 0) (pick : Picker k m) (x : SharedCoordinates.Base s.layout)
    (v : ShiftPair s g d c) (a : ActAxis c) :
    (s.model old pick).high (s.source g d c v x) (selectedEquiv g d c a).val =
      s.atHigh g d c (s.rotation g d c pick x v.2 v.1) a := by
  change (s.model old pick).high (s.source g d c v x) (axisRow (g,d,a.val.1) a.val.2) = _
  rw [model_high,s.atHigh_rotation,s.rotation_offset]
  change (s.blocks (g,d,a.val.1) a.val.2 _).T
    (x.1.1-(s.offset g d c v).1) ((s.source g d c v x).2 (selectedEquiv g d c a).val) = _
  rw [s.source_selected]
  unfold selectedBlock stateAt
  rw [s.source_line]
  rfl

private theorem reference_source (old : FourValueOutputGraph 0) (pick : Picker k m)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (a : ActAxis c) :
    let u := s.source g d c v x
    let t := s.rotation g d c pick x v.2 v.1
    s.atAxis (s.reference g d c pick x t) (g,d,a.val.1) a.val.2 =
      (s.selectedBlock g d c pick x a).T (-(s.offset g d c v).1)
        (s.atAxis u (g,d,a.val.1) a.val.2) := by
  dsimp only
  rw [show ∀ t, s.atAxis (s.reference g d c pick x t) (g,d,a.val.1) a.val.2 =
    (s.selectedBlock g d c pick x a).T (-x.1.1) (s.atHigh g d c t a) from
      fun t => s.reference_at g d c pick x t a]
  rw [← s.high_source g d c old pick x v a]
  change (s.selectedBlock g d c pick x a).T (-x.1.1)
    ((s.model old pick).high (s.source g d c v x) (axisRow (g,d,a.val.1) a.val.2)) = _
  rw [model_high]
  have hc : stateAt pick (g,d,a.val.1) (s.source g d c v x).1 = stateAt pick (g,d,a.val.1) x.1 :=
    congrArg (pick (g,d,a.val.1)) (s.source_line g d c v x)
  rw [hc]
  change (s.selectedBlock g d c pick x a).T (-x.1.1)
    ((s.selectedBlock g d c pick x a).T (x.1.1-(s.offset g d c v).1)
      (s.atAxis (s.source g d c v x) (g,d,a.val.1) a.val.2)) = _
  rw [← LabeledBlocks.T_add,show -x.1.1+(x.1.1-(s.offset g d c v).1) =
    -(s.offset g d c v).1 by abel]

private theorem reference_other (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (t : LowShift s g d c)
    {i : RankedRow k m} (hi : i ∉ selectedRows g d c) :
    (s.reference g d c pick x t).2 i = x.2 i := dif_neg hi

private def wasLeft (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (t : LowShift s g d c)
    (a : ActAxis c) : Bool :=
  ((s.selectedBlock g d c pick x a).decode (s.atHigh g d c t a)).isLeft

private theorem wasLeft_source (old : FourValueOutputGraph 0) (pick : Picker k m)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (a : ActAxis c) :
    s.wasLeft g d c pick x (s.rotation g d c pick x v.2 v.1) a =
      ((s.selectedBlock g d c pick x a).decode
        (s.atAxis (s.source g d c v x) (g,d,a.val.1) a.val.2)).isLeft := by
  unfold wasLeft
  rw [s.atHigh_rotation]
  have he : s.atAxis (s.source g d c v x) (g,d,a.val.1) a.val.2 =
      s.atAxis x (g,d,a.val.1) a.val.2-s.atHigh g d c v.1 a := s.source_selected g d c v x a
  rw [← he]
  rw [LabeledBlocks.decode_T]
  cases (s.selectedBlock g d c pick x a).decode
    (s.atAxis (s.source g d c v x) (g,d,a.val.1) a.val.2) <;> rfl

private def restores (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (t : LowShift s g d c)
    (j : ActObservation c) : Prop :=
  match j with
  | ⟨⟨i,.inl a⟩,h⟩ => s.wasLeft g d c pick x t ⟨(i,a),h⟩ = true
  | ⟨⟨i,.inr b⟩,_⟩ => ∃ a : ActAxis c, a.val.1 = i ∧
      RankedAxis.onAxis (stateAt pick (g,d,i) x.1) a.val.2 = some b ∧
      s.wasLeft g d c pick x t a = false

private theorem restores_nonempty (pick : Picker k m) (x : SharedCoordinates.Base s.layout) (t : LowShift s g d c)
    (hit : ∃ i, RankedAxis.hits (c i) (RankedAxis.modelFlags (stateAt pick (g,d,i) x.1)) = true) :
    {j : ZMod (count c) | s.restores g d c pick x t (index c j)}.Nonempty := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨a,b,hsel,hobs,hs⟩ := RankedAxis.model_hit_axis _ _ hi
  let ax : ActAxis c := ⟨(i,a),hsel⟩
  have h (j : ActObservation c) (hj : s.restores g d c pick x t j) :
      ∃ k : ZMod (count c), s.restores g d c pick x t (index c k) :=
    ⟨(index c).symm j,by simpa only [Equiv.apply_symm_apply] using hj⟩
  rcases hh : s.wasLeft g d c pick x t ax with _ | _
  · exact h ⟨(i,.inr b),hobs⟩ ⟨ax,rfl,hs,hh⟩
  · exact h ⟨(i,.inl a),hsel⟩ hh

private theorem model_fallback_restore (old : FourValueOutputGraph 0) (pick : Picker k m)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (i : Fin m) (a : Bool)
    (ha : RankedAxis.selects (c i) a = true) :
    let t := s.rotation g d c pick x v.2 v.1
    s.observeFallback (g,i,a,false) (SharedCoordinates.point s.layout (s.model old pick)
      (s.source g d c v x)).2 =
      s.observeFallback (g,i,a,false) (SharedCoordinates.point s.layout (s.model old pick)
        (s.reference g d c pick x t)).2 +
        (if s.wasLeft g d c pick x t ⟨(i,a),ha⟩
         then (s.offset g d c v).1 else 0) := by
  dsimp only
  simp only [observeFallback_model]
  let ax : ActAxis c := ⟨(i,a),ha⟩
  let y := s.reference g d c pick x (s.rotation g d c pick x v.2 v.1)
  let z := s.source g d c v x
  let f := s.fallbackContribution pick g
  change (∑ e, f e i a z) = (∑ e, f e i a y) + _
  have he : ∑ e ∈ Finset.univ.erase d, f e i a z = ∑ e ∈ Finset.univ.erase d, f e i a y := by
    apply Finset.sum_congr rfl
    intro e he
    have hne := Finset.ne_of_mem_erase he
    have hrow := not_selected_other_digit g d c e hne i a
    have hz := s.source_other g d c v x hrow
    have hy := s.reference_other g d c pick x (s.rotation g d c pick x v.2 v.1) hrow
    let row : WangSlot k m := (g,e,i)
    let G (l : ℤ) (u : ZMod (s.low row a)) :=
      ((s.blocks row a (RankedAxis.onAxis (pick row l) a)).C u).1
    change G (AxisParameters.slotLine g z.1) (s.atAxis z row a) =
      G (AxisParameters.slotLine g x.1) (s.atAxis y row a)
    exact congrArg₂ G (s.source_line g d c v x) (hz.trans hy.symm)
  have hzsum := Finset.sum_erase_add (Finset.univ : Finset (Fin k))
    (fun e => f e i a z) (Finset.mem_univ d)
  have hysum := Finset.sum_erase_add (Finset.univ : Finset (Fin k))
    (fun e => f e i a y) (Finset.mem_univ d)
  rw [← hzsum, ← hysum,he,add_assoc]
  congr 1
  have hr := s.reference_source g d c old pick x v ax
  have hw := s.wasLeft_source g d c old pick x v ax
  change s.atAxis y (g,d,i) a = (s.selectedBlock g d c pick x ax).T _ _ at hr
  unfold f fallbackContribution
  change ((s.blocks (g,d,i) a _).C (s.atAxis z (g,d,i) a)).1 =
    ((s.selectedBlock g d c pick x ax).C (s.atAxis y (g,d,i) a)).1 + _
  simp only [stateAt,show AxisParameters.slotLine g z.1 = _ from s.source_line g d c v x]
  rw [hr,hw,Int.cast_ite,Int.cast_zero]
  let D := s.selectedBlock g d c pick x ax
  let u := s.atAxis z (g,d,i) a
  let h := (s.offset g d c v).1
  have hz : AxisParameters.slotLine g z.1 = AxisParameters.slotLine g x.1 :=
    s.source_line g d c v x
  let G (l : ℤ) :=
    ((s.blocks (g,d,i) a (RankedAxis.onAxis (pick (g,d,i) l) a)).C u).1
  exact (congrArg G hz).trans (first_restore D u h)

private theorem marker_restore_onAxis (old : FourValueOutputGraph 0) (pick : Picker k m)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (i : Fin m) (a : Bool) (b : RankedAxis.Marker)
    (hobs : observes c (i,.inr b) = true)
    (ha : RankedAxis.onAxis (stateAt pick (g,d,i) x.1) a = some b) :
    let t := s.rotation g d c pick x v.2 v.1
    ((s.blocks (g,d,i) a (some b)).C (s.atAxis (s.source g d c v x) (g,d,i) a)).2 =
      ((s.blocks (g,d,i) a (some b)).C (s.atAxis (s.reference g d c pick x t) (g,d,i) a)).2 +
        (if s.restores g d c pick x t ⟨(i,.inr b),hobs⟩ then (s.offset g d c v).1 else 0) := by
  dsimp only
  have hu (e : Bool) (he : RankedAxis.onAxis (stateAt pick (g,d,i) x.1) e = some b) : e = a := by
    by_contra hn
    cases e <;> cases a
    · exact hn rfl
    · exact RankedAxis.early_late_distinct _ b ⟨he,ha⟩
    · exact RankedAxis.early_late_distinct _ b ⟨ha,he⟩
    · exact hn rfl
  by_cases hs : RankedAxis.selects (c i) a = true
  · let ax : ActAxis c := ⟨(i,a),hs⟩
    have hr := s.reference_source g d c old pick x v ax
    have hw := s.wasLeft_source g d c old pick x v ax
    change _ = (s.blocks (g,d,i) a (RankedAxis.onAxis (stateAt pick (g,d,i) x.1) a)).T _ _ at hr
    rw [ha] at hr
    rw [hr]
    have hc : s.restores g d c pick x (s.rotation g d c pick x v.2 v.1) ⟨(i,.inr b),hobs⟩ ↔
        s.wasLeft g d c pick x (s.rotation g d c pick x v.2 v.1) ax = false := by
      constructor
      · rintro ⟨⟨⟨i',a'⟩,ha'⟩,hi,he,hh⟩
        change i' = i at hi
        subst i'
        have he' := hu a' he
        subst a'
        exact hh
      · exact fun h => ⟨ax,rfl,ha,h⟩
    rw [if_congr hc rfl rfl,hw]
    let u := s.atAxis (s.source g d c v x) (g,d,i) a
    have hh : ((s.selectedBlock g d c pick x ax).decode u).isLeft =
        ((s.blocks (g,d,i) a (some b)).decode u).isLeft :=
      congrArg (fun st => ((s.blocks (g,d,i) a st).decode u).isLeft) ha
    rw [hh]
    have he {A B : Type} (z : A ⊕ B) : z.isLeft = false ↔ z.isRight = true := by cases z <;> simp
    rw [if_congr (he _) rfl rfl,Int.cast_ite,Int.cast_zero]
    exact second_restore _ _ _
  · have hrow : axisRow (g,d,i) a ∉ selectedRows g d c :=
      fun h => hs ((mem_selected_iff g d c i a).mp h)
    have hn : ¬ s.restores g d c pick x (s.rotation g d c pick x v.2 v.1) ⟨(i,.inr b),hobs⟩ := by
      rintro ⟨⟨⟨j,e⟩,he⟩,hj,ha',_⟩
      change j = i at hj
      subst j
      have hh := hu e ha'
      subst e
      exact hs he
    simp only [if_neg hn,Int.cast_zero,add_zero]
    exact congrArg (fun t => ((s.blocks (g,d,i) a (some b)).C t).2)
      ((s.source_other g d c v x hrow).trans (s.reference_other g d c pick x _ hrow).symm)

private theorem model_marker_restore (old : FourValueOutputGraph 0) (pick : Picker k m)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (i : Fin m) (b : RankedAxis.Marker)
    (hobs : observes c (i,.inr b) = true) :
    let t := s.rotation g d c pick x v.2 v.1
    s.observeMarker (g,d,i) b (SharedCoordinates.point s.layout (s.model old pick)
      (s.source g d c v x)).2 =
      s.observeMarker (g,d,i) b (SharedCoordinates.point s.layout (s.model old pick)
        (s.reference g d c pick x t)).2 +
        (if s.restores g d c pick x t ⟨(i,.inr b),hobs⟩ then (s.offset g d c v).1 else 0) := by
  dsimp only
  simp only [observeMarker_model,markerAt]
  let z := s.source g d c v x
  let y := s.reference g d c pick x (s.rotation g d c pick x v.2 v.1)
  let row : WangSlot k m := (g,d,i)
  let t := stateAt pick row x.1
  have hh : stateAt pick row z.1 = t := congrArg (pick row) (s.source_line g d c v x)
  rw [hh]
  change s.markerValue row b t (s.atAxis z row false) (s.atAxis z row true) =
    s.markerValue row b t (s.atAxis y row false) (s.atAxis y row true) + _
  by_cases he : RankedAxis.early t = some b
  · simp only [s.markerValue_early row b he]
    exact s.marker_restore_onAxis g d c old pick x v i false b hobs he
  · by_cases hl : RankedAxis.late t = some b
    · simp only [s.markerValue_late row b he hl]
      exact s.marker_restore_onAxis g d c old pick x v i true b hobs hl
    · have hn : ¬ s.restores g d c pick x (s.rotation g d c pick x v.2 v.1) ⟨(i,.inr b),hobs⟩ := by
        rintro ⟨⟨⟨j,a⟩,_⟩,_,ha,_⟩
        cases a
        · exact he ha
        · exact hl ha
      simp only [s.markerValue_absent row b he hl,if_neg hn,Int.cast_zero,add_zero]

theorem model_mask (old : FourValueOutputGraph 0) (pick : Picker k m)
    (hit : ∀ x : Plane, ∃ i, RankedAxis.hits (c i) (RankedAxis.modelFlags (stateAt pick (g,d,i) x)) = true) :
    Tiles (s.mask g d c) (Set.range (SharedCoordinates.point s.layout (s.model old pick))) := by
  apply (s.mask_iff g d c _).mpr
  intro x
  let C (t : LowShift s g d c) := s.projection g d c
    (SharedCoordinates.point s.layout (s.model old pick) (s.reference g d c pick x t)).2
  let R (t : LowShift s g d c) := {j | s.restores g d c pick x t (index c j)}
  have he (v : ShiftPair s g d c) :
      let u := s.source g d c v x
      let t := s.rotation g d c pick x v.2 v.1
      (s.projection g d c (SharedCoordinates.point s.layout (s.model old pick) u).2 +
        SlotShift.shift v.2,fun i : {j // j ∈ selectedRows g d c} => (s.model old pick).high u i) =
          (C t + SlotShift.restore (R t) v.2,t) := by
    dsimp only
    apply Prod.ext
    · funext j
      have hf :
          s.projection g d c (SharedCoordinates.point s.layout (s.model old pick)
            (s.source g d c v x)).2 j =
            C (s.rotation g d c pick x v.2 v.1) j +
              (if j ∈ R (s.rotation g d c pick x v.2 v.1) then (s.offset g d c v).1 else 0) := by
        let t := s.rotation g d c pick x v.2 v.1
        let u := SharedCoordinates.point s.layout (s.model old pick) (s.source g d c v x)
        let y := SharedCoordinates.point s.layout (s.model old pick) (s.reference g d c pick x t)
        have hr (a : ActObservation c) :
            s.observationOfKey g d a.val u.2 =
              s.observationOfKey g d a.val y.2 +
                (if s.restores g d c pick x t a then (s.offset g d c v).1 else 0) := by
          rcases a with ⟨⟨i,a | b⟩,h⟩
          · have he := s.model_fallback_restore g d c old pick x v i a h
            have hf : s.restores g d c pick x t ⟨(i,.inl a),h⟩ ↔
                s.wasLeft g d c pick x t ⟨(i,a),h⟩ = true := Iff.rfl
            change s.observeFallback (g,i,a,false) u.2 = s.observeFallback (g,i,a,false) y.2 +
                (if s.restores g d c pick x t ⟨(i,.inl a),h⟩ then (s.offset g d c v).1 else 0)
            by_cases hb : s.wasLeft g d c pick x t ⟨(i,a),h⟩ = true
            · rw [if_pos (hf.mpr hb)]
              simpa only [t,if_pos hb] using he
            · rw [if_neg (mt hf.mp hb)]
              simpa only [t,if_neg hb] using he
          · exact s.model_marker_restore g d c old pick x v i b h
        exact hr (index c j)
      change _ + SlotShift.shift v.2 j = _
      rw [hf,Int.cast_ite,Int.cast_zero,s.offset_observed]
      by_cases hj : j ∈ R (s.rotation g d c pick x v.2 v.1) <;>
        simp [SlotShift.restore,hj,add_assoc]
    · funext i
      obtain ⟨a,rfl⟩ := (selectedEquiv g d c).surjective i
      exact s.high_source g d c old pick x v a
  change Function.Bijective (fun v : ShiftPair s g d c =>
    (s.projection g d c (SharedCoordinates.point s.layout (s.model old pick) (s.source g d c v x)).2 +
      SlotShift.shift v.2, fun i : {j // j ∈ selectedRows g d c} =>
      (s.model old pick).high (s.source g d c v x) i))
  rw [funext he]
  exact SlotShift.block_map_bijective (fun j => (s.shiftModulus_prime g d c j).one_lt)
    (s.rotation g d c pick x) R (fun t => s.restores_nonempty g d c pick x t (hit x.1)) C

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
