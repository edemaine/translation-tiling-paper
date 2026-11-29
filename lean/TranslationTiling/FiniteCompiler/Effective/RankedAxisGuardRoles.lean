import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardResponse
import TranslationTiling.FiniteCompiler.Effective.RankedAxisWordCoordinates

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

inductive GuardRole (k m : ℕ)
  | arithmetic (row : FourValueRow 0) (label : FourValueLabel row)
  | wang (row : WangSlot k m) (query : Query)

abbrev GuardRow (k m : ℕ) := FourValueRow 0 ⊕ WangSlot k m

def GuardRole.row : GuardRole k m → GuardRow k m
  | .arithmetic r _ => .inl r
  | .wang r _ => .inr r

def roleBlock : GuardRole k m → s.GuardBlock
  | .arithmetic r a => s.arithmeticBlock r a
  | .wang r q => s.slotBlock r q

def roleSupport : GuardRow k m → Set (RankedRow k m)
  | .inl r => {.inl r}
  | .inr r => Set.range (axisRow r)

theorem roleSupport_disjoint {r r' : GuardRow k m} (h : r ≠ r') :
    Disjoint (roleSupport r) (roleSupport r') := by
  apply Set.disjoint_left.mpr
  intro j hj hj'
  apply h
  rcases r with r | r <;> rcases r' with r' | r'
  · exact congrArg Sum.inl (Sum.inl.inj (hj.symm.trans hj'))
  · obtain ⟨a,rfl⟩ := hj'
    cases hj
  · obtain ⟨a,rfl⟩ := hj
    cases hj'
  · obtain ⟨a,rfl⟩ := hj
    obtain ⟨b,he⟩ := hj'
    exact congrArg Sum.inr (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj he))).symm

theorem role_shift_support (r : GuardRole k m) (j : RankedRow k m)
    (hj : j ∉ roleSupport r.row) :
    (s.roleBlock r).enterShift j = 0 ∧ (s.roleBlock r).headShift j = 0 := by
  cases r with
  | arithmetic r a => exact ⟨s.arithmeticBlock_outside r a j hj,rfl⟩
  | wang r q =>
    have he (a : Bool) : j ≠ axisRow r a := fun h => hj ⟨a,h.symm⟩
    exact ⟨s.slotShift_outside r _ j he,s.slotShift_outside r _ j he⟩

def observationRow : Observation k m → Option (GuardRow k m)
  | .inl i => some (.inl i)
  | .inr (.inl (i,_)) => some (.inr i)
  | .inr (.inr _) => none

theorem exit_row (r : GuardRole k m) :
    observationRow (s.roleBlock r).exit = some r.row := by cases r <;> rfl

theorem head_row (r : GuardRole k m) (i : Observation k m)
    (h : (s.roleBlock r).head = some i) : observationRow i = some r.row := by
  cases r with
  | arithmetic => cases h
  | wang r q =>
    cases q <;> try cases h
    rfl

variable {t : ℕ} [NeZero t] (R : ZMod t → GuardRole k m)

abbrev blocksOfRoles := s.roleBlock ∘ R

theorem role_distinct (hR : Function.Injective (fun i => (R i).row)) :
    s.DistinctReads (s.blocksOfRoles R) where
  exits i j he := hR (Option.some.inj
    ((s.exit_row (R i)).symm.trans ((congrArg observationRow he).trans (s.exit_row (R j)))))
  heads i j a hi hj := hR (Option.some.inj ((s.head_row (R i) a hi).symm.trans (s.head_row (R j) a hj)))
  disjoint i j h := by
    have he : i = j := hR (Option.some.inj
      ((s.head_row (R i) _ h).symm.trans (s.exit_row (R j))))
    subst j
    have hs (r : GuardRole k m) : (s.roleBlock r).head ≠ some (s.roleBlock r).exit := by
      cases r with
      | arithmetic _ _ => intro h; cases h
      | wang row q => exact s.slot_exit_head_distinct row q
    exact hs (R i) h

theorem role_low_agreement (hR : Function.Injective (fun i => (R i).row))
    (x : SharedCoordinates.Base s.layout)
    (z : ExitValues s (s.blocksOfRoles R) × HeadValues s (s.blocksOfRoles R)) (i : ZMod t) :
    let u := x-s.guardShift (s.blocksOfRoles R) z
    let v := s.guardLocal (s.blocksOfRoles R) i x (z.1 (i-1)) (z.2 i)
    u.1 = v.1 ∧ ∀ j ∈ roleSupport (R i).row, u.2 j = v.2 j :=
  s.guard_eq_local (s.blocksOfRoles R) (fun i => s.role_shift_support (R i))
    (fun i j h => roleSupport_disjoint (fun e => h (hR e))) x z i

def GuardDependencies (o : SharedCoordinates.Outputs s.layout) : Prop :=
  s.ArithmeticHolds o ∧
    (∀ F ∈ s.anchorTests, Tiles F (Set.range (SharedCoordinates.point s.layout o))) ∧
    s.MarkerDepends o

theorem observe_read_agree (o : SharedCoordinates.Outputs s.layout)
    (hd : s.GuardDependencies o) (j : Observation k m) (r : GuardRow k m)
    (hj : observationRow j = some r) (u v : SharedCoordinates.Base s.layout)
    (hp : u.1 = v.1) (hl : ∀ k ∈ roleSupport r, u.2 k = v.2 k) :
    s.outputAt o (s.observe j) u = s.outputAt o (s.observe j) v := by
  rcases j with j | ⟨j,a⟩ | j
  · have hr : .inl j = r := Option.some.inj hj
    subst r
    change o.privateOutput u (.inl j) = o.privateOutput v (.inl j)
    rw [s.arithmetic_privateAt o hd.1 hd.2.1 u,s.arithmetic_privateAt o hd.1 hd.2.1 v,hp]
    exact congrArg (fourValuePrivateAt (s.oldSlice o 0) v.1 j) (hl _ rfl)
  · have hr : .inr j = r := Option.some.inj hj
    subst r
    change s.outputAt o (s.observeMarker j a) u = s.outputAt o (s.observeMarker j a) v
    have h₀ := hl (axisRow j false) ⟨false,rfl⟩
    have h₁ := hl (axisRow j true) ⟨true,rfl⟩
    refine (s.marker_factors o hd.2.2 j a u).trans ?_
    refine Eq.trans ?_ (s.marker_factors o hd.2.2 j a v).symm
    calc
      _ = s.markerProfile o j a (AxisParameters.slotLine j.1 v.1)
          (s.atAxis u j false) (s.atAxis u j true) :=
        congrArg (fun p => s.markerProfile o j a (AxisParameters.slotLine j.1 p)
          (s.atAxis u j false) (s.atAxis u j true)) hp
      _ = _ := congrArg₂ (s.markerProfile o j a (AxisParameters.slotLine j.1 v.1))
        (show s.atAxis u j false = s.atAxis v j false from h₀)
        (show s.atAxis u j true = s.atAxis v j true from h₁)
  · cases hj

theorem observeOptional_read_agree (o : SharedCoordinates.Outputs s.layout)
    (hd : s.GuardDependencies o) (j : Option (Observation k m)) (r : GuardRow k m)
    (hj : ∀ a, j = some a → observationRow a = some r) (u v : SharedCoordinates.Base s.layout)
    (hp : u.1 = v.1) (hl : ∀ k ∈ roleSupport r, u.2 k = v.2 k) :
    s.outputAt o (s.observeOptional j) u = s.outputAt o (s.observeOptional j) v := by
  cases j with
  | none => exact Subsingleton.elim (α := ZMod 1) _ _
  | some j => exact s.observe_read_agree o hd j r (hj j rfl) u v hp hl

private theorem role_head_first (r : GuardRole k m) (j : Observation k m)
    (h : (s.roleBlock r).head = some j) :
    ∃ (row : WangSlot k m) (a : Fin 2), j = markerObservation row (dedicated a) ∧
      (s.roleBlock r).headShift (axisRow row false) = 0 := by
  cases r with
  | arithmetic => cases h
  | wang row q =>
    cases q with
    | long a b =>
      exact ⟨row,a,(Option.some.inj h).symm,by
        change s.slotShift row (leavesHead (.long a b)) (axisRow row false) = 0
        rw [s.slotShift_at]
        rfl⟩
    | _ => cases h

private theorem head_read_agree (o : SharedCoordinates.Outputs s.layout)
    (hd : s.MarkerDepends o) (r : GuardRole k m)
    (u v : SharedCoordinates.Base s.layout) (hp : u.1 = v.1)
    (hl : ∀ row : WangSlot k m, (s.roleBlock r).headShift (axisRow row false) = 0 →
        s.atAxis u row false = s.atAxis v row false) :
    s.outputAt o (s.observeOptional (s.roleBlock r).head) u =
      s.outputAt o (s.observeOptional (s.roleBlock r).head) v := by
  have he (j : Option (Observation k m)) (hj : (s.roleBlock r).head = j) :
      s.outputAt o (s.observeOptional j) u = s.outputAt o (s.observeOptional j) v := by
    cases j with
    | none => exact Subsingleton.elim (α := ZMod 1) _ _
    | some j =>
      obtain ⟨row,a,rfl,hs⟩ := s.role_head_first r j hj
      change s.outputAt o (s.observeMarker row (dedicated a)) u =
        s.outputAt o (s.observeMarker row (dedicated a)) v
      refine (s.marker_factors o hd row _ u).trans ?_
      refine Eq.trans ?_ (s.marker_factors o hd row _ v).symm
      change s.markerProfile o row _ _ _ _ = _
      rw [hp,hl row hs]
      exact s.dedicated_independent o hd row _ a.isLt _ _ _ _
  exact he _ rfl

theorem role_guard_iff (hR : Function.Injective (fun i => (R i).row))
    (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o) :
    let B := s.blocksOfRoles R
    Tiles (s.guardMask B) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x, Function.Bijective (fun z : ExitValues s B × HeadValues s B =>
        ((fun i => z.1 i + s.guardTail B o x i (z.1 (i-1)) (z.2 i)),
          fun i => z.2 i + s.guardHead B o x i (z.1 (i-1)))) := by
  let B := s.blocksOfRoles R
  apply s.guard_map_iff B (s.role_distinct R hR) o
  intro x z i
  let u := x-s.guardShift B z
  let v := s.guardLocal B i x (z.1 (i-1)) (z.2 i)
  let w := s.guardLocal B i x (z.1 (i-1)) 0
  obtain ⟨huv,hL⟩ := s.role_low_agreement R hR x z i
  refine ⟨s.observe_read_agree o hd _ _ (s.exit_row (R i)) u v huv hL,?_⟩
  refine (s.observeOptional_read_agree o hd _ _
    (s.head_row (R i)) u v huv hL).trans ?_
  apply s.head_read_agree o hd.2.2 (R i) v w rfl
  intro row h
  let low := axisRow row false
  have h' : (B i).headShift low = 0 := h
  change v.2 low = w.2 low
  unfold v w guardLocal
  dsimp only [Prod.snd_sub,Pi.sub_apply,Pi.add_apply]
  rw [if_pos rfl]
  split <;> split <;> simp_all only [Pi.zero_apply,add_zero]


end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
