import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalGuardProof
import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardRoles

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open RankedAxis SharedCoordinates Compiler.Effective
open scoped Classical
noncomputable section

variable {k m : ℕ}

def wangCodeFor (row : WangSlot k m) (q : Query) : ReadCode :=
  let p (j : Marker) : ℕ × ℕ :=
    (1,primeAt k m (SlotParameters.wangCode k m row.1 row.2.1 row.2.2) j)
  let moves (f : Bool → Bool) :=
    ([false,true].filter f).map fun a => (rowNumber (axisRow row a),1)
  (p (queryExit q),((queryHead q).map p).getD (1,1),moves (enters q),moves (leavesHead q))

def roleCode : GuardRole k m → ReadCode
  | .arithmetic r a => arithmeticReadCode r a
  | .wang row q => wangCodeFor row q

theorem wangReadCodes_eq (r : WangSlot k m) (v : State) (short : Bool) :
    wangReadCodes k m (SlotParameters.wangCode k m r.1 r.2.1 r.2.2) v short =
      if v.val = 0 then [] else [wangCodeFor r (query v short)] := by
  rcases r with ⟨g,d,i⟩
  cases short <;> fin_cases v <;> rfl

theorem roleCode_exit (r : GuardRole k m) :
    (roleCode r).1 = (parameters k m).readModuli ((parameters k m).roleBlock r).exit := by
  rcases r with ⟨r,a⟩ | ⟨⟨g,d,i⟩,q⟩
  · rfl
  · change (1,primeAt k m (SlotParameters.wangCode k m g d i) (queryExit q)) =
      (1,(parameters k m).marker (g,d,i) (queryExit q))
    rw [numericalMarker_eq]

theorem roleCode_head (r : GuardRole k m) :
    (roleCode r).2.1 = (parameters k m).optionalModuli ((parameters k m).roleBlock r).head := by
  rcases r with ⟨r,a⟩ | ⟨⟨g,d,i⟩,q⟩
  · rfl
  · cases q <;> try rfl
    case long j b =>
      change (1,primeAt k m (SlotParameters.wangCode k m g d i) (dedicated j)) =
        (1,(parameters k m).marker (g,d,i) (dedicated j))
      rw [numericalMarker_eq]

def blockMoveList (r : ReadCode) (head : Bool) : List (ℕ × ℕ) :=
  if head then r.2.2.2 else r.2.2.1

theorem roleCode_move_support (r : GuardRole k m) (head : Bool) (i : ℕ) (u : ℕ)
    (hi : (i,u) ∈ blockMoveList (roleCode r) head) :
      ∃ j ∈ roleSupport r.row, rowNumber j = i := by
  rcases r with ⟨r,a⟩ | ⟨r,q⟩
  · cases head
    · change (i,u) ∈ [(r.val,_)] at hi
      exact ⟨.inl r,rfl,congrArg Prod.fst (List.mem_singleton.mp hi).symm⟩
    · cases hi
  · cases head <;>
      simp only [roleCode,wangCodeFor,blockMoveList,Bool.false_eq_true,ite_false,ite_true] at hi <;>
      obtain ⟨a,_,h⟩ := List.mem_map.mp hi <;>
      exact ⟨axisRow r a,⟨a,rfl⟩,congrArg Prod.fst h⟩

theorem roleCode_move_unique (r : GuardRole k m) (head : Bool) :
    ((blockMoveList (roleCode r) head).map Prod.fst).Nodup := by
  rcases r with ⟨r,a⟩ | ⟨r,q⟩
  · cases head <;> simp [roleCode,arithmeticReadCode,blockMoveList]
  · have he : Function.Injective (fun a => rowNumber (axisRow r a)) := by
      intro a b h
      have h' := (rowEquiv k m).injective (Fin.ext (by simpa only [rowEquiv_val] using h))
      exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h'))
    have hf (f : Bool → Bool) :
        ((([false,true].filter f).map (fun a => (rowNumber (axisRow r a),1))).map Prod.fst).Nodup := by
      rw [List.map_map]
      exact (List.Nodup.filter f (by decide)).map he
    cases head
    · exact hf (enters q)
    · exact hf (leavesHead q)

theorem roleCode_cast (r : GuardRole k m) (head : Bool) (i : RankedRow k m) (u : ℕ)
    (h : (rowNumber i,u) ∈ blockMoveList (roleCode r) head) :
    (u : SharedCoordinates.Low (parameters k m).layout i) =
      (parameters k m).displacement ((parameters k m).roleBlock r) head i := by
  rcases r with ⟨r,a⟩ | ⟨r,q⟩
  · cases head
    · change (rowNumber i,u) ∈ [(r.val,_)] at h
      obtain ⟨hi,hu⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      have he : i = (.inl r : RankedRow k m) := by
        apply (rowEquiv k m).injective
        apply Fin.ext
        rw [rowEquiv_val,rowEquiv_val]
        exact hi
      subst i
      rw [hu]
      unfold displacement roleBlock
      rw [(parameters k m).arithmeticBlock_at r a]
      unfold fourValueStep fourValueDigit
      rw [List.getD_eq_getElem _ _ a.isLt]
      rfl
    · cases h
  · have he :
        ∃ a : Bool, a ∈ [false,true].filter (if head then leavesHead q else enters q) ∧
          (rowNumber (axisRow r a),1) = (rowNumber i,u) := by
      cases head <;> exact List.mem_map.mp h
    obtain ⟨a,ha,he⟩ := he
    obtain ⟨hi,hu⟩ := Prod.mk.inj he
    have hrow : axisRow r a = i := by
      apply (rowEquiv k m).injective
      exact Fin.ext (by simpa only [rowEquiv_val] using hi)
    subst i
    subst u
    have hm := (List.mem_filter.mp ha).2
    cases head <;> change _ = (parameters k m).slotShift r _ (axisRow r a) <;>
      rw [(parameters k m).slotShift_at] <;> simp_all

theorem roleCode_no_move (r : GuardRole k m) (head : Bool) (i : RankedRow k m)
    (h : ∀ u, (rowNumber i,u) ∉ blockMoveList (roleCode r) head) :
    (parameters k m).displacement ((parameters k m).roleBlock r) head i = 0 := by
  rcases r with ⟨r,a⟩ | ⟨j,q⟩
  · cases head
    · apply (parameters k m).arithmeticBlock_outside
      rintro rfl
      apply h
      exact List.mem_cons_self ..
    · rfl
  · rcases i with r | ⟨j',a⟩ | r
    · cases head <;> rfl
    · by_cases he : j' = j
      · subst j'
        have ht : (if head then leavesHead q else enters q) a = false := by
          cases hh : (if head then leavesHead q else enters q) a
          · rfl
          · exfalso
            apply h 1
            have hm : a ∈ ([false,true].filter (if head then leavesHead q else enters q)) :=
              List.mem_filter.mpr ⟨by cases a <;> decide,hh⟩
            cases head <;> exact List.mem_map.mpr ⟨a,hm,rfl⟩
        cases head
        · change (parameters k m).slotShift j (enters q) (axisRow j a) = 0
          rw [(parameters k m).slotShift_at]
          simpa using congrArg (fun b : Bool => (if b then 1 else 0 : SharedCoordinates.Low (parameters k m).layout (axisRow j a))) ht
        · change (parameters k m).slotShift j (leavesHead q) (axisRow j a) = 0
          rw [(parameters k m).slotShift_at]
          simpa using congrArg (fun b : Bool => (if b then 1 else 0 : SharedCoordinates.Low (parameters k m).layout (axisRow j a))) ht
      · cases head
        · change (parameters k m).slotShift j (enters q) (axisRow j' a) = 0
          simp [slotShift,he]
        · change (parameters k m).slotShift j (leavesHead q) (axisRow j' a) = 0
          simp [slotShift,he]
    · cases head <;> rfl

theorem roleCode_disjoint (r : GuardRole k m) :
    List.Disjoint ((blockMoveList (roleCode r) false).map Prod.fst)
      ((blockMoveList (roleCode r) true).map Prod.fst) := by
  rcases r with ⟨r,a⟩ | ⟨r,q⟩
  · simp [roleCode,arithmeticReadCode,blockMoveList]
  · cases q <;>
      simp [roleCode,wangCodeFor,blockMoveList,enters,leavesHead,List.map_map,rowNumber,axisRow,Bool.toNat] <;>
      omega

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
