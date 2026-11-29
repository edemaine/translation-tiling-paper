import TranslationTiling.FiniteCompiler.Effective.RankedAxisObservations
import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardMap

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

def OptionalObserved : Option (Observation k m) → Type
  | none => ZMod 1
  | some i => s.Observed i

instance optionalGroup (i : Option (Observation k m)) : AddCommGroup (s.OptionalObserved i) := by
  cases i <;> unfold OptionalObserved <;> infer_instance

instance optionalFintype (i : Option (Observation k m)) : Fintype (s.OptionalObserved i) := by
  cases i <;> unfold OptionalObserved <;> infer_instance

def observeOptional (i : Option (Observation k m)) : Factor s.layout →+ s.OptionalObserved i :=
  match i with
  | none => 0
  | some j => s.observe j

structure GuardBlock where
  exit : Observation k m
  head : Option (Observation k m)
  enterShift : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i
  headShift : ∀ i : RankedRow k m, SharedCoordinates.Low s.layout i

variable {t : ℕ} [NeZero t]
variable (B : ZMod t → s.GuardBlock)

abbrev ExitValues := ∀ i, s.Observed (B i).exit
abbrev HeadValues := ∀ i, s.OptionalObserved (B i).head

def guardObservation : Factor s.layout →+ (ExitValues s B × HeadValues s B) :=
  (AddMonoidHom.pi fun i => s.observe (B i).exit).prod
    (AddMonoidHom.pi fun i => s.observeOptional (B i).head)

structure DistinctReads : Prop where
  exits : Function.Injective (fun i => (B i).exit)
  heads : ∀ i j a, (B i).head = some a → (B j).head = some a → i = j
  disjoint : ∀ i j, (B i).head ≠ some (B j).exit

private def extendHeads (h : HeadValues s B) (i : Observation k m) : s.Observed i :=
  if he : ∃ a, (B a).head = some i then by
    have eq : s.OptionalObserved (B he.choose).head = s.Observed i := by rw [he.choose_spec]; rfl
    exact eq ▸ h he.choose
  else 0

private def extendReads (y : ExitValues s B) (h : HeadValues s B)
    (i : Observation k m) : s.Observed i :=
  if he : ∃ a, (B a).exit = i then cast (congrArg s.Observed he.choose_spec) (y he.choose)
  else s.extendHeads B h i

theorem guard_target (hB : DistinctReads s B) :
    Function.Surjective (fun v : SharedCoordinates.Ambient s.layout =>
      (baseProjection s.layout v,s.guardObservation B v.2)) := by
  rintro ⟨x,y,h⟩
  obtain ⟨v,hx,hv,_⟩ := s.target x (s.extendReads B y h) 0
  refine ⟨v,Prod.ext hx (Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
  · change s.observe (B i).exit v.2 = y i
    rw [← show s.observeAll v.2 (B i).exit = s.observe (B i).exit v.2 from rfl,hv]
    let he : ∃ a, (B a).exit = (B i).exit := ⟨i,rfl⟩
    have hi := hB.exits he.choose_spec
    unfold extendReads
    rw [dif_pos he]
    have ht (j : ZMod t) (hj : (B j).exit = (B i).exit) (heq : j = i) :
        cast (congrArg s.Observed hj) (y j) = y i := by
      subst j
      rfl
    exact ht _ he.choose_spec hi
  · have eq_of_head (a : Option (Observation k m)) (eq : (B i).head = a) :
        s.observeOptional a v.2 = (congrArg s.OptionalObserved eq) ▸ h i := by
      cases a with
      | none => exact Subsingleton.elim (α := ZMod 1) _ _
      | some a =>
        have he : ∃ j, (B j).head = some a := ⟨i,eq⟩
        have hi := hB.heads he.choose i a he.choose_spec eq
        have hno : ¬ ∃ j, (B j).exit = a := by
          rintro ⟨j,hj⟩
          exact hB.disjoint i j (eq.trans (congrArg some hj.symm))
        have hv' := congrFun hv a
        unfold extendReads extendHeads at hv'
        rw [dif_neg hno,dif_pos he] at hv'
        change s.observe a v.2 = _ at hv'
        refine hv'.trans ?_
        have ht (j : ZMod t) (hj : (B j).head = some a) (heq : j = i) :
            (cast (congrArg s.OptionalObserved hj) (h j) : s.OptionalObserved (some a)) =
              cast (congrArg s.OptionalObserved eq) (h i) := by
          subst j
          rfl
        exact ht _ he.choose_spec hi
    exact eq_of_head _ rfl

def guardShift (z : ExitValues s B × HeadValues s B) : SharedCoordinates.Base s.layout :=
  (0,∑ i : ZMod t,
    ((if z.1 (i-1) = 0 then 0 else (B i).enterShift) +
      (if z.2 i = 0 then 0 else (B i).headShift)))

def guardMask : Finset (SharedCoordinates.Ambient s.layout) :=
  ((Finset.univ : Finset (Factor s.layout)).map
    ⟨fun v => ((0 : Plane),v),fun _ _ h => congrArg Prod.snd h⟩).filter
      fun v => baseProjection s.layout v = s.guardShift B (s.guardObservation B v.2)

theorem mem_guardMask (v : SharedCoordinates.Ambient s.layout) :
    v ∈ s.guardMask B ↔ baseProjection s.layout v = s.guardShift B (s.guardObservation B v.2) := by
  simp only [guardMask,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨v.2,Prod.ext (congrArg Prod.fst h).symm rfl⟩,h⟩

theorem guardMask_iff (hB : DistinctReads s B) (o : SharedCoordinates.Outputs s.layout) :
    Tiles (s.guardMask B) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x, Function.Bijective (fun z => z +
        s.guardObservation B (SharedCoordinates.point s.layout o (x-s.guardShift B z)).2) :=
  tiles_offset_iff_permutation (baseProjection s.layout)
    ((s.guardObservation B).comp (AddMonoidHom.snd Plane (Factor s.layout)))
    (SharedCoordinates.point s.layout o) (baseProjection_point s.layout o)
    (s.guard_target B hB) (s.guardShift B) (s.guardMask B) (s.mem_guardMask B)

theorem guard_vertical (v : SharedCoordinates.Ambient s.layout) :
    v ∈ s.guardMask B → v.1 = 0 := by
  rcases v with ⟨p,v⟩
  rw [s.mem_guardMask B]
  intro h
  exact congrArg (fun z : SharedCoordinates.Base s.layout => z.1) h

theorem guard_satisfiable (hB : s.DistinctReads B) :
    ∃ o : SharedCoordinates.Outputs s.layout,
      Tiles (s.guardMask B) (Set.range (SharedCoordinates.point s.layout o)) := by
  let o : SharedCoordinates.Outputs s.layout := ⟨0, 0, 0⟩
  have he (x : SharedCoordinates.Base s.layout) (i : Observation k m) :
      s.observe i (SharedCoordinates.point s.layout o x).2 = 0 := by
    rcases i with i | ⟨i,j⟩ | i
    · rfl
    · change s.markerCRT i 0 j = 0
      rw [map_zero]
      rfl
    · rfl
  have hh (x : SharedCoordinates.Base s.layout) (i : Option (Observation k m)) :
      s.observeOptional i (SharedCoordinates.point s.layout o x).2 = 0 := by
    cases i with
    | none => rfl
    | some j => exact he x j
  refine ⟨o,(s.guardMask_iff B hB o).mpr (fun x => ?_)⟩
  have hf (x : SharedCoordinates.Base s.layout) :
      s.guardObservation B (SharedCoordinates.point s.layout o x).2 = 0 :=
    Prod.ext (funext fun i => he x _) (funext fun i => hh x _)
  simp only [hf,add_zero]
  exact ⟨fun _ _ h => h,fun a => ⟨a,rfl⟩⟩

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
