import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardCollision

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

def roleExitDifference (o : SharedCoordinates.Outputs s.layout)
    (r : GuardRole k m) (x : SharedCoordinates.Base s.layout) :=
  let B := s.roleBlock r
  s.outputAt o (s.observe B.exit) x -
    s.outputAt o (s.observe B.exit) (x - (0,B.enterShift+B.headShift))

def roleHeadDifference (o : SharedCoordinates.Outputs s.layout)
    (r : GuardRole k m) (x : SharedCoordinates.Base s.layout) :=
  let B := s.roleBlock r
  s.outputAt o (s.observeOptional B.head) x -
    s.outputAt o (s.observeOptional B.head) (x - (0,B.enterShift))

def RoleWitness (o : SharedCoordinates.Outputs s.layout) (r : GuardRole k m)
    (x : SharedCoordinates.Base s.layout) : Prop :=
  s.roleExitDifference o r x ≠ 0 ∧
    (s.roleHeadDifference o r x = 0 → (s.roleBlock r).headShift = 0)

theorem witness_congr (o : SharedCoordinates.Outputs s.layout)
    (hd : s.GuardDependencies o) (r : GuardRole k m)
    (x y : SharedCoordinates.Base s.layout) (hh : x.1 = y.1)
    (hl : ∀ i ∈ roleSupport r.row, x.2 i = y.2 i) :
    s.RoleWitness o r x ↔ s.RoleWitness o r y := by
  let B := s.roleBlock r
  have hplane (z : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i) :
      (x-(0,z)).1 = (y-(0,z)).1 := congrArg (· - (0 : Plane)) hh
  have hlow (z : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i) :
      ∀ i ∈ roleSupport r.row, (x-(0,z)).2 i = (y-(0,z)).2 i :=
    fun i hi => congrArg (· - z i) (hl i hi)
  have he (z : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i) :
      s.outputAt o (s.observe B.exit) (x-(0,z)) =
        s.outputAt o (s.observe B.exit) (y-(0,z)) :=
    s.observe_read_agree o hd _ _ (s.exit_row r) _ _ (hplane z) (hlow z)
  have hhead (z : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i) :
      s.outputAt o (s.observeOptional B.head) (x-(0,z)) =
        s.outputAt o (s.observeOptional B.head) (y-(0,z)) :=
    s.observeOptional_read_agree o hd _ _ (s.head_row r) _ _ (hplane z) (hlow z)
  change (_ ≠ 0 ∧ (_ = 0 → B.headShift = 0)) ↔ (_ ≠ 0 ∧ (_ = 0 → B.headShift = 0))
  have hzero (p : SharedCoordinates.Base s.layout) : p - (0,0) = p := sub_zero p
  have he₀ := he 0
  have hh₀ := hhead 0
  rw [hzero,hzero] at he₀ hh₀
  unfold roleExitDifference roleHeadDifference
  dsimp only
  rw [he₀,he (B.enterShift+B.headShift),hh₀,hhead B.enterShift]

theorem arithmetic_witness (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o)
    (i : FourValueRow 0) (a : FourValueLabel i) (x : Plane) (ha : s.arithmeticActive o x i a) :
    ∃ u : ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j,
      s.RoleWitness o (.arithmetic i a) (x,u) := by
  let gen : fourValueDigitSubgroup i a := ⟨_,fourValueStep_mem i a⟩
  obtain ⟨u,hu⟩ := digitActive_generator_step gen (fun w hw => fourValueStep_spans i a w hw)
    (fourValuePrivateAt (s.oldSlice o 0) x i) ha
  let row : RankedRow k m := .inl i
  let z : ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j := Function.update 0 row u
  refine ⟨z,?_,fun _ => rfl⟩
  let B := s.arithmeticBlock i a
  let x₀ : SharedCoordinates.Base s.layout := (x,z)
  let x₁ := x₀ - (0,B.enterShift+B.headShift)
  change o.privateOutput x₀ row - o.privateOutput x₁ row ≠ 0
  rw [sub_ne_zero,s.arithmetic_privateAt o hd.1 hd.2.1,s.arithmetic_privateAt o hd.1 hd.2.1]
  have h₀ : x₀.2 row = u := Function.update_self ..
  have h₁ : x₁.2 row = (show SharedCoordinates.Low s.layout row from u) -
      (fourValueStep i a : ℕ) := by
    change z row - (B.enterShift row + 0) = _
    have hb : B.enterShift row = (fourValueStep i a : ℕ) := s.arithmeticBlock_at i a
    exact congrArg₂ (fun (y z : SharedCoordinates.Low s.layout row) => y-z) h₀ ((add_zero _).trans hb)
  have hp : x₁.1 = x := sub_zero x
  rw [hp]
  change fourValuePrivateAt (s.oldSlice o 0) x i (x₀.2 row) ≠
    fourValuePrivateAt (s.oldSlice o 0) x i (x₁.2 row)
  rw [h₀,h₁]
  exact hu
private theorem marker_slot_read (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (i : WangSlot k m) (j : Marker) (x : Plane)
    (u : ZMod (s.low i false)) (v : ZMod (s.low i true))
    (p : ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j) :
    s.outputAt o (s.observe (markerObservation i j)) ((x,s.slotLows i u v) - (0,p)) =
      s.markerProfile o i j (AxisParameters.slotLine i.1 x)
        (u-(show ZMod (s.low i false) from p (axisRow i false))) (v-(show ZMod (s.low i true) from p (axisRow i true))) := by
  change s.outputAt o (s.observeMarker i j) ((x,s.slotLows i u v) - (0,p)) = _
  rw [s.marker_factors o hd]
  have hp : (((x,s.slotLows i u v) - (0,p) : SharedCoordinates.Base s.layout)).1 = x := sub_zero x
  rw [hp]
  have h₀ : s.atAxis ((x,s.slotLows i u v) - (0,p)) i false = u-(show ZMod (s.low i false) from p (axisRow i false)) :=
    congrArg (fun z : ZMod (s.low i false) => z - (show ZMod (s.low i false) from p (axisRow i false))) (s.slotLows_first i u v)
  have h₁ : s.atAxis ((x,s.slotLows i u v) - (0,p)) i true = v-(show ZMod (s.low i true) from p (axisRow i true)) :=
    congrArg (fun z : ZMod (s.low i true) => z - (show ZMod (s.low i true) from p (axisRow i true))) (s.slotLows_second i u v)
  rw [h₀,h₁]

private theorem marker_slot_read_zero (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (i : WangSlot k m) (j : Marker) (x : Plane)
    (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
    s.outputAt o (s.observe (markerObservation i j)) (x,s.slotLows i u v) =
      s.markerProfile o i j (AxisParameters.slotLine i.1 x) u v := by
  change s.outputAt o (s.observeMarker i j) (x,s.slotLows i u v) = _
  refine (s.marker_factors o hd i j (x,s.slotLows i u v)).trans ?_
  exact congrArg₂ (s.markerProfile o i j (AxisParameters.slotLine i.1 x))
    (s.slotLows_first i u v) (s.slotLows_second i u v)

theorem slot_witness (o : SharedCoordinates.Outputs s.layout) (hd : s.MarkerDepends o)
    (i : WangSlot k m) (q : Query) (x : Plane) (hq : q ≠ .omit)
    (ha : queryAvailable (s.flags o i (AxisParameters.slotLine i.1 x)) q = true) :
    ∃ u : ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j,
      s.RoleWitness o (.wang i q) (x,u) := by
  let l := AxisParameters.slotLine i.1 x
  have hTest (u : ZMod (s.low i false)) (v : ZMod (s.low i true)) :
      s.roleExitDifference o (.wang i q) (x,s.slotLows i u v) ≠ 0 ↔
      s.markerProfile o i (queryExit q) l u v ≠
        s.markerProfile o i (queryExit q) l
          (u-((if enters q false then 1 else 0)+(if leavesHead q false then 1 else 0)))
          (v-((if enters q true then 1 else 0)+(if leavesHead q true then 1 else 0))) := by
    let B := s.slotBlock i q
    change (s.outputAt o (s.observe (markerObservation i (queryExit q))) (x,s.slotLows i u v) -
      s.outputAt o (s.observe (markerObservation i (queryExit q)))
        ((x,s.slotLows i u v)-(0,B.enterShift+B.headShift)) ≠ 0) ↔ _
    rw [sub_ne_zero,s.marker_slot_read_zero o hd]
    have he := s.marker_slot_read o hd i (queryExit q) x u v (B.enterShift+B.headShift)
    rw [he]
    have hs (a : Bool) : (B.enterShift+B.headShift) (axisRow i a) =
        (if enters q a then 1 else 0)+(if leavesHead q a then 1 else 0) :=
      congrArg₂ (· + ·) (s.slotShift_at i (enters q) a) (s.slotShift_at i (leavesHead q) a)
    rw [hs false,hs true]
    rfl
  cases q with
  | «omit» => exact (hq rfl).elim
  | dedicated a =>
    obtain ⟨u,v,h⟩ := s.active_first_step ((s.firstFlag_flags _ _ _ _).mp ha)
    refine ⟨s.slotLows i u v,(hTest u v).mpr ?_,fun _ => ?_⟩
    · simpa [queryExit,enters,leavesHead] using h
    · funext j
      rcases j with j | ⟨i',b⟩ | j
      · rfl
      · cases b <;> simp [roleBlock,slotBlock,slotShift,leavesHead]
      · rfl
  | flexible a =>
    have h₀ := (s.flexFlag_flags o i l a false)
    have h₁ := (s.flexFlag_flags o i l a true)
    have hh : s.Active o i (flexible a) l false ∨ s.Active o i (flexible a) l true := by
      change (flexFlag (s.flags o i l) false a || flexFlag (s.flags o i l) true a) = true at ha
      simpa only [Bool.or_eq_true,h₀,h₁] using ha
    obtain ⟨u,v,h⟩ := s.active_both_step hh
    refine ⟨s.slotLows i u v,(hTest u v).mpr ?_,fun _ => ?_⟩
    · simpa [queryExit,enters,leavesHead] using h
    · funext j
      rcases j with j | ⟨i',b⟩ | j
      · rfl
      · cases b <;> simp [roleBlock,slotBlock,slotShift,leavesHead]
      · rfl
  | short a | high a =>
    obtain ⟨u,v,h⟩ := s.active_first_step ((s.flexFlag_flags o i l a false).mp ha)
    refine ⟨s.slotLows i u v,(hTest u v).mpr ?_,fun _ => ?_⟩
    · simpa [queryExit,enters,leavesHead] using h
    · funext j
      rcases j with j | ⟨i',b⟩ | j
      · rfl
      · cases b <;> simp [roleBlock,slotBlock,slotShift,leavesHead]
      · rfl
  | long a b =>
    have h₀ := s.flexFlag_flags o i l b false
    have h₁ := s.flexFlag_flags o i l b true
    have hC := s.firstFlag_flags o i l a
    have hh : (¬s.Active o i (flexible b) l false) ∧
        s.Active o i (dedicated a) l false ∧ s.Active o i (flexible b) l true := by
      have h := (show
        ((!flexFlag (s.flags o i l) false b && firstFlag (s.flags o i l) a) &&
          flexFlag (s.flags o i l) true b) = true from ha)
      obtain ⟨hh,hL⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hE,hD⟩ := Bool.and_eq_true_iff.mp hh
      exact ⟨fun he => by rw [h₀.mpr he] at hE; contradiction,hC.mp hD,h₁.mp hL⟩
    obtain ⟨u,v,hhead,hexit⟩ := s.active_long_step hd hh.2.1 hh.2.2 hh.1
    refine ⟨s.slotLows i u v,(hTest u v).mpr ?_,?_⟩
    · simpa [queryExit,enters,leavesHead] using hexit
    · intro hn
      have hw : s.markerProfile o i (dedicated a) l u v ≠
          s.markerProfile o i (dedicated a) l (u-1) v := by
        exact fun he => hhead (he.trans (s.dedicated_independent o hd i _ a.isLt l (u-1) v (v-1)))
      exfalso
      apply hw
      unfold roleHeadDifference at hn
      change (s.outputAt o (s.observe (markerObservation i (dedicated a))) (x,s.slotLows i u v) -
        s.outputAt o (s.observe (markerObservation i (dedicated a)))
          ((x,s.slotLows i u v) - (0,(s.slotBlock i (.long a b)).enterShift))) = 0 at hn
      rw [sub_eq_zero,s.marker_slot_read_zero o hd,s.marker_slot_read o hd] at hn
      simp only [slotBlock,s.slotShift_at,enters,Query.long.injEq,reduceCtorEq,
        Bool.false_eq_true,ite_false,ite_true,decide_true] at hn
      exact hn.trans (congrArg (s.markerProfile o i (dedicated a) l (u-1)) (sub_zero v))


variable {t : ℕ} [NeZero t] (R : ZMod t → GuardRole k m)

theorem witnesses_combine (hR : Function.Injective (fun i => (R i).row))
    (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o) (x : Plane)
    (h : ∀ i, ∃ u : ∀ j : RankedRow k m, SharedCoordinates.Low s.layout j,
      s.RoleWitness o (R i) (x,u)) :
    ¬ Tiles (s.guardMask (s.blocksOfRoles R)) (Set.range (SharedCoordinates.point s.layout o)) := by
  choose u hu using h
  let L (i : ZMod t) := roleSupport (R i).row
  let z (j : RankedRow k m) : SharedCoordinates.Low s.layout j :=
    if hj : ∃ i, j ∈ L i then u hj.choose j else 0
  have hz (i : ZMod t) (j : RankedRow k m) (hj : j ∈ L i) : z j = u i j := by
    let he : ∃ l, j ∈ L l := ⟨i,hj⟩
    have hh : he.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (roleSupport_disjoint (fun e => hn (hR e))) he.choose_spec hj
    simp only [z,dif_pos he,hh]
  have hw (i : ZMod t) : s.RoleWitness o (R i) (x,z) :=
    (s.witness_congr o hd (R i) (x,z) (x,u i) rfl (hz i)).mpr (hu i)
  exact s.role_guard_collision R hR o hd (x,z) (fun i => (hw i).1) (fun i => (hw i).2)

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
