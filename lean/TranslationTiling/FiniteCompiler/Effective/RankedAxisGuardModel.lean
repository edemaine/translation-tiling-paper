import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardBreak

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

private theorem roleSource_plane (r : GuardRole k m) (x : SharedCoordinates.Base s.layout)
    (a b : Bool) : (s.roleSource r x a b).1 = x.1 := sub_zero x.1

private def moved (q : Query) (e h a : Bool) :=
  (e && enters q a) || (h && leavesHead q a)

private theorem roleSource_axis (i : WangSlot k m) (q : Query)
    (x : SharedCoordinates.Base s.layout) (e h a : Bool) :
    s.atAxis (s.roleSource (.wang i q) x e h) i a =
      s.atAxis x i a - (if moved q e h a then 1 else 0) := by
  let B := s.slotBlock i q
  let j := axisRow i a
  change x.2 j - ((if e then B.enterShift else 0)+(if h then B.headShift else 0)) j = _
  have he : B.enterShift j = if enters q a then 1 else 0 := s.slotShift_at i _ a
  have hh : B.headShift j = if leavesHead q a then 1 else 0 := s.slotShift_at i _ a
  change x.2 j - ((if e then B.enterShift else 0)+(if h then B.headShift else 0)) j =
    x.2 j - (if moved q e h a then 1 else 0)
  simp only [Pi.add_apply]
  cases e <;> cases h <;> simp only [Bool.false_eq_true,ite_false,ite_true,Pi.zero_apply,
    he,hh,moved,Bool.false_and,Bool.true_and,Bool.false_or,Bool.or_false,zero_add,add_zero]
  cases q <;> cases a <;> simp [enters,leavesHead]

private theorem exit_model (o : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (q : Query) (x : SharedCoordinates.Base s.layout) (e h : Bool) :
    s.exitResponse (.wang i q) (s.model o pick) x e h =
      s.markerValue i (queryExit q) (stateAt pick i x.1)
        (s.atAxis x i false - (if moved q e h false then 1 else 0))
        (s.atAxis x i true - (if moved q e h true then 1 else 0)) := by
  let r : GuardRole k m := .wang i q
  let y := s.roleSource r x e h
  change s.observeMarker i (queryExit q) (SharedCoordinates.point s.layout (s.model o pick) y).2 = _
  rw [s.observeMarker_model]
  unfold markerAt
  rw [s.roleSource_plane r x e h,s.roleSource_axis i q x e h false,s.roleSource_axis i q x e h true]

private theorem long_head_model (o : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (a : Fin 2) (b : Fin 3) (x : SharedCoordinates.Base s.layout) (e : Bool) :
    s.headResponse (.wang i (.long a b)) (s.model o pick) x e =
      (show ZMod (s.marker i (dedicated a)) from
        s.markerValue i (dedicated a) (stateAt pick i x.1)
          (s.atAxis x i false-(if e then 1 else 0)) (s.atAxis x i true)) := by
  let q : Query := .long a b
  let r : GuardRole k m := .wang i q
  let y := s.roleSource r x e false
  change s.observeMarker i (dedicated a) (SharedCoordinates.point s.layout (s.model o pick) y).2 = _
  rw [s.observeMarker_model]
  unfold markerAt
  rw [s.roleSource_plane r x e false,s.roleSource_axis i q x e false false,s.roleSource_axis i q x e false true]
  simp [q,moved,enters,leavesHead]

theorem slot_model_break (o : FourValueOutputGraph 0) (pick : Picker k m)
    (i : WangSlot k m) (q : Query) (x : SharedCoordinates.Base s.layout)
    (hn : queryPasses (stateAt pick i x.1) q = false) :
    s.RoleBreak (.wang i q) (s.model o pick) x := by
  let t := stateAt pick i x.1
  have notFirst (a : Fin 2) (h : firstFlag (modelFlags t) a = false) :
      early t ≠ some (dedicated a) :=
    fun e => Bool.false_ne_true (h.symm.trans ((model_flags_first t a).mpr e))
  have notFlex (a : Bool) (j : Fin 3) (h : flexFlag (modelFlags t) a j = false) :
      onAxis t a ≠ some (flexible j) :=
    fun e => Bool.false_ne_true (h.symm.trans ((model_flags_flex t a j).mpr e))
  have noDedicatedLate (a : Fin 2) : late t ≠ some (dedicated a) := by
    intro he
    have hl := late_flexible t _ he
    have hi : (dedicated a).val < 2 := a.isLt
    omega
  have constExit (q : Query) (h₀ : early t ≠ some (queryExit q)) (h₁ : late t ≠ some (queryExit q)) :
      s.RoleBreak (.wang i q) (s.model o pick) x := by
    apply s.roleBreak_of_exit_constant
    intro a b
    rw [s.exit_model,s.exit_model]
    exact (s.markerValue_absent i _ h₀ h₁ _ _).trans (s.markerValue_absent i _ h₀ h₁ _ _).symm
  cases q with
  | «omit» => cases hn
  | dedicated a => exact constExit _ (notFirst a hn) (noDedicatedLate a)
  | flexible b =>
    have he : flexFlag (modelFlags t) false b = false ∧ flexFlag (modelFlags t) true b = false :=
      Bool.or_eq_false_iff.mp hn
    exact constExit _ (notFlex false b he.1) (notFlex true b he.2)
  | short b | high b =>
    have he : early t ≠ some (flexible b) := notFlex false b hn
    apply s.roleBreak_of_exit_constant
    intro a e
    rw [s.exit_model,s.exit_model]
    by_cases hl : late t = some (flexible b)
    · calc
        _ = ((s.blocks i true (some (flexible b))).C (s.atAxis x i true)).2 := by
          refine (s.markerValue_late i _ he hl _ _).trans ?_
          simp [moved,enters,leavesHead] <;> rfl
        _ = _ := by
          symm
          refine (s.markerValue_late i _ he hl _ _).trans ?_
          simp [moved,enters,leavesHead] <;> rfl
    · exact (s.markerValue_absent i _ he hl _ _).trans (s.markerValue_absent i _ he hl _ _).symm
  | long a b =>
    have he : flexFlag (modelFlags t) false b = false ∧
        (firstFlag (modelFlags t) a && flexFlag (modelFlags t) true b) = false :=
      Bool.or_eq_false_iff.mp hn
    have hn₀ : early t ≠ some (flexible b) := notFlex false b he.1
    rcases ha : firstFlag (modelFlags t) a with _ | _
    · have hnC := notFirst a ha
      apply s.roleBreak_of_two_independent
      · intro e
        rw [s.long_head_model,s.long_head_model]
        exact (s.markerValue_absent i _ hnC (noDedicatedLate a) _ _).trans
          (s.markerValue_absent i _ hnC (noDedicatedLate a) _ _).symm
      · intro e h
        rw [s.exit_model,s.exit_model]
        by_cases hl : late t = some (flexible b)
        · calc
            _ = ((s.blocks i true (some (flexible b))).C
                (s.atAxis x i true-(if h then 1 else 0))).2 := by
              refine (s.markerValue_late i _ hn₀ hl _ _).trans ?_
              cases h <;> simp [moved,enters,leavesHead] <;> rfl
            _ = _ := by
              symm
              refine (s.markerValue_late i _ hn₀ hl _ _).trans ?_
              cases h <;> simp [moved,enters,leavesHead] <;> rfl
        · exact (s.markerValue_absent i _ hn₀ hl _ _).trans
            (s.markerValue_absent i _ hn₀ hl _ _).symm
    · have hn₁ : late t ≠ some (flexible b) :=
        notFlex true b (by simpa only [ha,Bool.true_and] using he.2)
      exact constExit _ hn₀ hn₁

theorem arithmetic_break (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o)
    (i : FourValueRow 0) (a : FourValueLabel i) (x : SharedCoordinates.Base s.layout)
    (h : ¬ s.arithmeticActive o x.1 i a) :
    s.RoleBreak (.arithmetic i a) o x := by
  apply s.roleBreak_of_exit_constant
  intro e b
  let r : GuardRole k m := .arithmetic i a
  let y := s.roleSource r x e b
  let z := s.roleSource r x false false
  have hd₀ : y.1 = x.1 := s.roleSource_plane r x e b
  have hd₁ : z.1 = x.1 := s.roleSource_plane r x false false
  change o.privateOutput y (.inl i) = o.privateOutput z (.inl i)
  rw [s.arithmetic_privateAt o hd.1 hd.2.1,s.arithmetic_privateAt o hd.1 hd.2.1,hd₀,hd₁]
  have hz : z.2 (.inl i) = x.2 (.inl i) := by
    simp [z,roleSource,Pi.sub_apply,Pi.zero_apply]
  have hy : y.2 (.inl i) = x.2 (.inl i) -
      (if e then (fourValueStep i a : SharedCoordinates.Low s.layout (.inl i)) else 0) := by
    change x.2 (.inl i) - (((if e then (s.arithmeticBlock i a).enterShift else 0) +
      (if b then (s.arithmeticBlock i a).headShift else 0)) (.inl i)) = _
    cases e <;> cases b <;> simp [s.arithmeticBlock_at,arithmeticBlock,Function.update_self]
  rw [hy,hz]
  let u : SharedCoordinates.Low (fourValueLayout 0) i := x.2 (.inl i)
  let f := fourValuePrivateAt (s.oldSlice o 0) x.1 i
  let step : SharedCoordinates.Low (fourValueLayout 0) i := fourValueStep i a
  change f (u - (if e then step else 0)) = f u
  cases e
  · simp
  · simp only [ite_true]
    by_contra hn
    apply h
    refine ⟨u,u-step,?_,Ne.symm hn⟩
    rw [sub_sub_cancel]
    exact fourValueStep_mem i a

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
