import TranslationTiling.FiniteCompiler.Effective.RankedAxisActivation

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m) (g : Bool) (d : Fin k)
variable (c : Fin m → RankedAxis.Cap) [NeZero (count c)]

private def Independent (o : ObservationKey m) : Type :=
  match o with
  | (i,.inl a) => ZMod (s.low (g,d,i) a)
  | (_, .inr _) => Unit

private instance (o : ObservationKey m) : Fintype (s.Independent g d o) := by
  rcases o with ⟨i,a|b⟩ <;> unfold Independent <;> infer_instance

private def fallbackIndex (j : ActAxis c) : ActObservation c :=
  ⟨(j.val.1,.inl j.val.2),j.property⟩

private def independentAxes :
    (∀ j : ActObservation c, s.Independent g d j.val) ≃
      (∀ a : ActAxis c, ZMod (s.low (g,d,a.val.1) a.val.2)) where
  toFun f a := f (fallbackIndex c a)
  invFun f j := match j with
    | ⟨⟨i,.inl a⟩,h⟩ => f ⟨(i,a),h⟩
    | ⟨⟨_,.inr _⟩,_⟩ => ()
  left_inv f := by
    funext j
    rcases j with ⟨⟨i,a|b⟩,h⟩
    · rfl
    · exact Subsingleton.elim (α := Unit) _ _
  right_inv f := by
    funext a
    rcases a with ⟨⟨i,a⟩,h⟩
    rfl

private def independentLows :
    (∀ j : ActObservation c, s.Independent g d j.val) ≃ LowShift s g d c :=
  (s.independentAxes g d c).trans
    (Equiv.piCongrLeft (fun i : {i // i ∈ selectedRows g d c} => SharedCoordinates.Low s.layout i.val)
      (selectedEquiv g d c))

theorem independentLows_apply (f : ∀ j : ActObservation c, s.Independent g d j.val) (a : ActAxis c) :
    s.independentLows g d c f (selectedEquiv g d c a) = f (fallbackIndex c a) :=
  Equiv.piCongrLeft_apply_apply
    (fun i : {i // i ∈ selectedRows g d c} => SharedCoordinates.Low s.layout i.val)
    (selectedEquiv g d c) (s.independentAxes g d c f) a

private def independentEquiv :
    (∀ j : ZMod (count c), s.Independent g d ((index c) j).val) ≃ LowShift s g d c :=
  (Equiv.piCongrLeft (fun i : ActObservation c => s.Independent g d i.val) (index c)).trans
    (s.independentLows g d c)

private theorem independent_size (j : ZMod (count c)) :
    ¬ s.shiftModulus g d c j ∣ Fintype.card (s.Independent g d ((index c) j).val) := by
  rcases he : ((index c) j).val with ⟨i,a|b⟩
  · simp only [shiftModulus,he,observationTag,Independent,ZMod.card]
    have hp := s.prime_isPrime (.inr (g,i,a,false))
    exact hp.coprime_iff_not_dvd.mp (s.prime_coprime (by intro h; cases h))
  · simp only [shiftModulus,he,observationTag,Independent,Fintype.card_unit]
    exact Nat.not_dvd_of_pos_of_lt Nat.one_pos (s.prime_isPrime (.inl ((g,d,i),.inr b))).one_lt

def source (v : ShiftPair s g d c) (x : SharedCoordinates.Base s.layout) :=
  slotActivationSource s.layout (selectedRows g d c) (s.offset g d c v) x

theorem source_line (v : ShiftPair s g d c) (x : SharedCoordinates.Base s.layout) :
    AxisParameters.slotLine g (s.source g d c v x).1 = AxisParameters.slotLine g x.1 :=
  AxisParameters.slotLine_sub g x.1 _ rfl

theorem source_selected (v : ShiftPair s g d c) (x : SharedCoordinates.Base s.layout) (j : ActAxis c) :
    (s.source g d c v x).2 (selectedEquiv g d c j).val =
      x.2 (selectedEquiv g d c j).val-v.1 (selectedEquiv g d c j) := by
  let a := selectedEquiv g d c j
  change (if a.val ∈ selectedRows g d c then x.2 a.val - (s.offset g d c v).1
    else x.2 a.val) = x.2 a.val - v.1 a
  rw [if_pos a.property]
  exact congrArg (x.2 a.val - ·) (s.offset_low g d c v j)

theorem source_other (v : ShiftPair s g d c) (x : SharedCoordinates.Base s.layout) {j : RankedRow k m}
    (h : j ∉ selectedRows g d c) :
    (s.source g d c v x).2 j = x.2 j :=
  if_neg h

theorem mem_selected_iff (i : Fin m) (a : Bool) :
    axisRow (g,d,i) a ∈ selectedRows g d c ↔ RankedAxis.selects (c i) a = true := by
  constructor
  · intro h
    obtain ⟨⟨⟨j,b⟩,hb⟩,_,he⟩ := Finset.mem_image.mp h
    simp only [axisRow,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
    rcases he with ⟨⟨_,_,rfl⟩,rfl⟩
    exact hb
  · intro h
    exact Finset.mem_image.mpr ⟨⟨(i,a),h⟩,Finset.mem_univ _,rfl⟩

theorem not_selected_other_digit (e : Fin k) (he : e ≠ d) (i : Fin m) (a : Bool) :
    axisRow (g,e,i) a ∉ selectedRows g d c := by
  intro h
  obtain ⟨⟨⟨j,b⟩,_⟩,_,h⟩ := Finset.mem_image.mp h
  simp only [axisRow,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at h
  exact he h.1.2.1.symm

private theorem inactive_observed (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (i : Fin m) (j : RankedAxis.Marker) (line : ℤ) (hobs : observes c (i,.inr j) = true)
    (a : Bool) (ha : RankedAxis.selects (c i) a = true)
    (h : RankedAxis.hits (c i) (s.flags o (g,d,i) line) = false) :
    ¬ s.Active o (g,d,i) j line a := by
  by_cases hj : j.val < 2
  · cases a
    · intro hh
      have hC : (c i).val = 0 ∨ (c i).val = 2 := by
        have hf := (Bool.and_eq_true_iff.mp hobs).2
        rw [show decide (2 ≤ j.val) = false from decide_eq_false (by omega)] at hf
        exact of_decide_eq_true hf
      have hf : RankedAxis.firstFlag (s.flags o (g,d,i) line) ⟨j.val,hj⟩ = true :=
        (s.firstFlag_flags _ _ _ _).mpr hh
      have ha : RankedAxis.anyFirst (s.flags o (g,d,i) line) = true := by
        simpa [RankedAxis.anyFirst,List.any_eq_true] using
          (show ∃ b : Fin 2, RankedAxis.firstFlag (s.flags o (g,d,i) line) b = true from ⟨_,hf⟩)
      have he : decide ((c i).val = 0 ∨ (c i).val = 2) = true := decide_eq_true hC
      simp only [RankedAxis.hits,he,ha,Bool.true_and,Bool.or_true] at h
      cases h
    · rintro ⟨u,v,w,hne⟩
      exact hne (s.dedicated_independent o hd (g,d,i) j hj line u v w)
  · intro hh
    let b : Fin 3 := ⟨j.val-2,by omega⟩
    have hb : RankedAxis.flexible b = j := Fin.ext (by simp [RankedAxis.flexible,b]; omega)
    have hf := (s.flexFlag_flags o (g,d,i) line b a).mpr (hb.symm ▸ hh)
    have ha' : RankedAxis.anyFlex (s.flags o (g,d,i) line) a = true := by
      simpa [RankedAxis.anyFlex,List.any_eq_true] using
        (show ∃ b : Fin 3, RankedAxis.flexFlag (s.flags o (g,d,i) line) a b = true from ⟨_,hf⟩)
    cases a <;> simp [RankedAxis.hits,ha,ha'] at h

private theorem marker_source_eq (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (i : Fin m) (j : RankedAxis.Marker)
    (ho : observes c (i,.inr j) = true)
    (hn : RankedAxis.hits (c i) (s.flags o (g,d,i) (AxisParameters.slotLine g x.1)) = false) :
    s.outputAt o (s.observeMarker (g,d,i) j) (s.source g d c v x) =
      s.outputAt o (s.observeMarker (g,d,i) j) x := by
  rw [s.marker_factors o hd _ _ (s.source g d c v x),s.marker_factors o hd _ _ x,s.source_line]
  let y := s.source g d c v x
  calc
    _ = s.markerProfile o (g,d,i) j (AxisParameters.slotLine g x.1)
          (s.atAxis x (g,d,i) false) (s.atAxis y (g,d,i) true) := by
      by_cases h : RankedAxis.selects (c i) false = true
      · exact s.inactive_first (s.inactive_observed g d c o hd i j _ ho false h hn) _ _ _
      · have he : s.atAxis y (g,d,i) false = s.atAxis x (g,d,i) false :=
          s.source_other g d c v x (fun hh => h ((mem_selected_iff g d c i false).mp hh))
        change s.markerProfile o (g,d,i) j (AxisParameters.slotLine g x.1)
          (s.atAxis y (g,d,i) false) (s.atAxis y (g,d,i) true) = _
        rw [he]
    _ = _ := by
      by_cases h : RankedAxis.selects (c i) true = true
      · exact s.inactive_second (s.inactive_observed g d c o hd i j _ ho true h hn) _ _ _
      · have he : s.atAxis y (g,d,i) true = s.atAxis x (g,d,i) true :=
          s.source_other g d c v x (fun hh => h ((mem_selected_iff g d c i true).mp hh))
        rw [he]

private def fallbackReference (x : SharedCoordinates.Base s.layout) (i : Fin m) (a : Bool)
    (u : ZMod (s.low (g,d,i) a)) : SharedCoordinates.Base s.layout :=
  (x.1,Function.update x.2 (axisRow (g,d,i) a) (s.atAxis x (g,d,i) a-u))

private theorem fallback_source_eq (o : SharedCoordinates.Outputs s.layout) (hd : s.FallbackDepends o)
    (x : SharedCoordinates.Base s.layout) (v : ShiftPair s g d c) (i : Fin m) (a : Bool)
    (ha : RankedAxis.selects (c i) a = true) :
    s.outputAt o (s.observeFallback (g,i,a,false)) (s.source g d c v x) =
      s.outputAt o (s.observeFallback (g,i,a,false))
        (s.fallbackReference g d x i a (v.1 (selectedEquiv g d c ⟨(i,a),ha⟩))) := by
  apply (s.dependenceTests_iff _ _ _ o).mp (hd g i a)
  · exact s.source_line g d c v x
  · rintro j ⟨e,rfl⟩
    by_cases he : e = d
    · subst e
      exact (s.source_selected g d c v x ⟨(i,a),ha⟩).trans
        (Function.update_self (β := SharedCoordinates.Low s.layout) _ _ _).symm
    · rw [s.source_other g d c v x (not_selected_other_digit g d c e he i a)]
      have hne : axisRow (g,e,i) a ≠ axisRow (g,d,i) a := by
        intro h
        exact he (congrArg (fun p : WangSlot k m => p.2.1)
          (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj h))))
      exact (Function.update_of_ne (β := SharedCoordinates.Low s.layout) hne _ _).symm

theorem mask_forces_hit (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o) (hf : s.FallbackDepends o)
    (h : Tiles (s.mask g d c) (Set.range (SharedCoordinates.point s.layout o))) (x : SharedCoordinates.Base s.layout) :
    ∃ i, RankedAxis.hits (c i) (s.flags o (g,d,i) (AxisParameters.slotLine g x.1)) = true := by
  by_contra! hn
  let E := s.independentEquiv g d c
  let K (j : ZMod (count c)) := s.Independent g d ((index c) j).val
  let W (j : ActObservation c) : s.Independent g d j.val →
      ZMod (s.prime (observationTag g d j.val)) :=
    match j with
    | ⟨⟨i,.inl a⟩,_⟩ => fun u => s.outputAt o (s.observeFallback (g,i,a,false))
        (s.fallbackReference g d x i a u)
    | ⟨⟨i,.inr b⟩,_⟩ => fun _ => s.outputAt o (s.observeMarker (g,d,i) b) x
  let R (v : (∀ j, K j) × Shift s g d c) : ∀ j, K j :=
    E.symm (fun i => o.high (s.source g d c (E v.1,v.2) x) i)
  have hb := (s.mask_iff g d c o).mp h x
  let e := E.prodCongr (Equiv.refl (Shift s g d c))
  let e' := (Equiv.refl (Shift s g d c)).prodCongr E.symm
  have he := e'.bijective.comp (hb.comp e.bijective)
  apply SlotShift.independent_inputs_not_bijective
    (fun j => (s.shiftModulus_prime g d c j).one_lt) (s.independent_size g d c)
    (fun j => W (index c j)) R
  have hEq (v : (∀ j, K j) × Shift s g d c) :
      ((show Shift s g d c from fun j => W (index c j) (v.1 j)) + SlotShift.shift v.2, R v) =
      e' ((fun z : ShiftPair s g d c =>
        (s.projection g d c (SharedCoordinates.point s.layout o (s.source g d c z x)).2 +
          SlotShift.shift z.2, fun i : {j // j ∈ selectedRows g d c} =>
            o.high (s.source g d c z x) i)) (e v)) := by
    let p := SharedCoordinates.point s.layout o (s.source g d c (E v.1,v.2) x)
    change ((show Shift s g d c from fun j => W (index c j) (v.1 j)) + SlotShift.shift v.2, R v) =
      (s.projection g d c p.2 + SlotShift.shift v.2, R v)
    refine Prod.ext (congrArg (· + SlotShift.shift v.2) (funext fun j => ?_)) rfl
    let a := Equiv.piCongrLeft (fun i : ActObservation c => s.Independent g d i.val) (index c) v.1
    have hv : a (index c j) = v.1 j := Equiv.piCongrLeft_apply_apply _ _ _ _
    change W (index c j) (v.1 j) = s.observationOfKey g d ((index c j).val) p.2
    rw [← hv]
    have fa (w : ActObservation c) :
        W w (a w) = s.observationOfKey g d w.val p.2 := by
      rcases w with ⟨⟨i,b|b⟩,hobs⟩
      · have hh := s.independentLows_apply g d c a ⟨(i,b),hobs⟩
        change E v.1 (selectedEquiv g d c ⟨(i,b),hobs⟩) = a ⟨(i,.inl b),hobs⟩ at hh
        change s.outputAt o (s.observeFallback (g,i,b,false))
            (s.fallbackReference g d x i b (a ⟨(i,.inl b),hobs⟩)) = _
        rw [← hh]
        exact (s.fallback_source_eq g d c o hf x (E v.1,v.2) i b hobs).symm
      · exact (s.marker_source_eq g d c o hd x (E v.1,v.2) i b hobs
          (Bool.eq_false_of_not_eq_true (hn i))).symm
    exact fa (index c j)
  exact (funext hEq) ▸ he

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
