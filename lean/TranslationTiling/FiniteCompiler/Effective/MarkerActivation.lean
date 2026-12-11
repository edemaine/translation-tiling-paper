import TranslationTiling.FiniteCompiler.MarkerShift
import TranslationTiling.FiniteCompiler.Effective.SlotNumericalActivation
import TranslationTiling.FiniteCompiler.Effective.FourValueBatch

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Compiler.Effective Packed SharedCoordinates
open scoped Classical BigOperators

noncomputable section

set_option maxHeartbeats 2000000

variable {I : Type*} [Fintype I] [DecidableEq I] {L : Layout I}
  {i : I} {q : ℕ} [NeZero q]

/-- The read follows one shared coordinate and the private markers of
the current row. These coordinates are independent of its low and high
coordinates. -/
structure Read (L : Layout I) (i : I) (q : ℕ) where
  moduli : ZMod q → ℕ
  one_lt : ∀ j, 1 < moduli j
  coprime : Pairwise fun a b => (moduli a).Coprime (moduli b)
  low_coprime : ∀ j, (L.lowSize i).Coprime (moduli j)
  observe : Factor L →+ SlotShift.Shift moduli
  decode_observe : ∀ (n : ℕ) j, observe (SharedCoordinates.decode L n) j = (n : ZMod (moduli j))
  target : ∀ x : SharedCoordinates.Base L, ∀ y : SlotShift.Shift moduli × SharedCoordinates.Low L i,
    ∃ w : SharedCoordinates.Ambient L, SharedCoordinates.baseProjection L w = x ∧ (observe w.2,SharedCoordinates.highCoordinate L i w) = y

namespace Read

variable (A : Read L i q)

abbrev Values := SlotShift.Shift A.moduli
abbrev Input := SharedCoordinates.Low L i × A.Values
instance (j : ZMod q) : NeZero (A.moduli j) := ⟨(A.one_lt j).pos.ne'⟩

def moduliList : List ℕ :=
  List.ofFn fun j : Fin q => A.moduli (j.val : ZMod q)

theorem moduliList_get (j : ZMod q) :
    A.moduliList.getD j.val 0 = A.moduli j := by
  rw [List.getD_eq_getElem _ _ (by simp [moduliList,ZMod.val_lt j])]
  simp only [moduliList,List.getElem_ofFn,ZMod.natCast_zmod_val]

private theorem moduliList_prod : A.moduliList.prod = ∏ j, A.moduli j := by
  rw [moduliList,List.prod_ofFn]
  apply Fintype.prod_equiv (ZMod.finEquiv q).toEquiv
  intro j
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
  cases q with
  | zero => exact (Fin.elim0 j)
  | succ _ => rfl

def modulus : ℕ := L.lowSize i * A.moduliList.prod

instance : NeZero A.moduliList.prod := ⟨by
  rw [moduliList_prod]
  exact (Finset.prod_pos fun j _ => (A.one_lt j).pos).ne'⟩

instance : NeZero A.modulus :=
  ⟨(Nat.mul_pos (L.lowSize_pos i) (NeZero.pos A.moduliList.prod)).ne'⟩

def outputCRT : ZMod A.moduliList.prod ≃+* A.Values :=
  (ZMod.ringEquivCongr A.moduliList_prod).trans (ZMod.prodEquivPi A.moduli A.coprime)

def recordCRT : ZMod A.modulus ≃+* A.Input := by
  have h : (L.lowSize i).Coprime A.moduliList.prod := by
    rw [moduliList_prod]
    exact Nat.coprime_fintype_prod_right_iff.mpr A.low_coprime
  exact (ZMod.chineseRemainder h).trans ((RingEquiv.refl _).prodCongr A.outputCRT)

def offset (v : A.Input) : ℕ := (A.recordCRT.symm (v.1,v.2-SlotShift.shift v.2)).val

theorem offset_lt (v : A.Input) : A.offset v < A.modulus := ZMod.val_lt _

private theorem offset_crt (v : A.Input) :
    A.recordCRT (A.offset v : ZMod A.modulus) = (v.1,v.2-SlotShift.shift v.2) := by
  rw [offset,ZMod.natCast_zmod_val,A.recordCRT.apply_symm_apply]

theorem offset_low (v : A.Input) : (A.offset v : SharedCoordinates.Low L i) = v.1 := by
  have h : (A.recordCRT (A.offset v : ZMod A.modulus)).1 = (v.1,v.2-SlotShift.shift v.2).1 :=
    congrArg (fun x : A.Input => x.1) (A.offset_crt v)
  rw [map_natCast] at h
  exact h

theorem offset_read (v : A.Input) (j : ZMod q) :
    (A.offset v : ZMod (A.moduli j)) = v.2 j - SlotShift.shift v.2 j :=
  (congrArg (fun x : A.Input => x.2 j) (map_natCast A.recordCRT _)).symm.trans
    (congrArg (fun x : A.Input => x.2 j) (A.offset_crt v))

private theorem offset_shift_injective :
    Function.Injective (fun v : A.Input => (A.offset v,SlotShift.shift v.2)) := by
  intro a b he
  have hx : A.offset a = A.offset b := congrArg Prod.fst he
  have hy : SlotShift.shift a.2 = SlotShift.shift b.2 := congrArg Prod.snd he
  apply Prod.ext
  · rw [← A.offset_low a,← A.offset_low b,hx]
  · have h := congrArg Prod.snd ((A.offset_crt a).symm.trans (by rw [hx,A.offset_crt]))
    rw [hy] at h
    exact sub_left_inj.mp h

def horizontal (s : ℤ) (v : A.Input) : Plane :=
  ((A.offset v : ℤ),-s*(A.offset v : ℤ))

def source (s : ℤ) (x : SharedCoordinates.Base L) (v : A.Input) : SharedCoordinates.Base L :=
  SharedCoordinates.activationSource L i (A.horizontal s v) v.1 x

theorem source_line (s : ℤ) (x : SharedCoordinates.Base L) (v : A.Input) :
    (A.source s x v).1.2 + s*(A.source s x v).1.1 = x.1.2+s*x.1.1 := by
  change x.1.2 - (-s*(A.offset v : ℤ)) + s*(x.1.1-(A.offset v : ℤ)) = _
  ring

private def otherLows (_ : Read L i q) : List ℕ :=
  (((Finset.univ : Finset I).erase i).toList.map L.lowSize)

private def shiftCodes (v : A.Input) : CongruenceList :=
  List.ofFn fun j : Fin q =>
    let t : ZMod q := j.val
    (A.moduli t,(SlotShift.shift v.2 t).val)

private theorem shiftCodes_spec (v : A.Input) (n : ℕ) :
    Congruences (A.shiftCodes v) n ↔ A.observe (SharedCoordinates.decode L n) = SlotShift.shift v.2 := by
  unfold Congruences shiftCodes
  simp only [List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,funext_iff,A.decode_observe]
  have atIndex (j : ZMod q) :
      n % A.moduli j = (SlotShift.shift v.2 j).val % A.moduli j ↔
        (n : ZMod (A.moduli j)) = SlotShift.shift v.2 j := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ← (ZMod.val_injective (A.moduli j)).eq_iff,
      ZMod.val_natCast]
  constructor
  · intro h j
    have h' := (atIndex (j.val : ZMod q)).mp (h ⟨j.val,ZMod.val_lt j⟩)
    rwa [ZMod.natCast_zmod_val] at h'
  · intro h j
    exact (atIndex _).mpr (h (j.val : ZMod q))

private def lowCodes (A : Read L i q) : CongruenceList :=
  A.otherLows.map (·,0)

private theorem lowCodes_spec (n : ℕ) :
    Congruences A.lowCodes n ↔ ∀ j ≠ i, (n : SharedCoordinates.Low L j) = 0 := by
  simp only [lowCodes,otherLows,Congruences,List.mem_map,Finset.mem_toList,Finset.mem_erase,
    Finset.mem_univ,and_true,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h j hj
    exact (h (L.lowSize j,0) ⟨_,⟨j,hj,rfl⟩,rfl⟩).trans (Nat.zero_mod _)
  · rintro h _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    exact (h j hj).trans (Nat.zero_mod _).symm

def records (s : ℤ) : List (Plane × CongruenceList) :=
  (Finset.univ : Finset A.Input).toList.map
    fun v => (A.horizontal s v,A.lowCodes ++ A.shiftCodes v)

def codes (s : ℤ) : Compiler.CyclicTile :=
  congruenceBatchDeck (order L) (L.lowSize i) (A.records s)

theorem codes_iff [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    (s : ℤ) (o : SharedCoordinates.Outputs L) :
    Tiles ((A.codes s).toFinset.image (SharedCoordinates.decodePoint L)) (Set.range (SharedCoordinates.point L o)) ↔
      ∀ x, Function.Bijective (fun v : A.Input =>
        (A.observe (SharedCoordinates.point L o (A.source s x v)).2 + SlotShift.shift v.2,o.high (A.source s x v) i)) := by
  have hinj : Function.Injective (fun v : A.Input => (A.horizontal s v,SlotShift.shift v.2)) := by
    intro a b h
    apply A.offset_shift_injective
    exact Prod.ext (Int.ofNat_inj.mp (congrArg (fun p : Plane × A.Values => p.1.1) h))
      (congrArg (fun p : Plane × A.Values => p.2) h)
  have hc (v : A.Input) (n : ℕ) :
      Congruences (A.lowCodes ++ A.shiftCodes v) n ↔
        A.observe (SharedCoordinates.decode L n) = SlotShift.shift v.2 ∧ ∀ j ≠ i, (n : SharedCoordinates.Low L j) = 0 := by
    have hl := A.lowCodes_spec n
    have hs := A.shiftCodes_spec v n
    simp only [Congruences,List.mem_append,or_imp,forall_and] at hl hs ⊢
    rw [hl,hs,and_comm]
  have h := tiles_congruenceBatchDeck_iff L crt i A.observe
    (Finset.univ : Finset A.Input).toList (fun v => by simp)
    (A.horizontal s) (fun v => SlotShift.shift v.2) hinj
    (fun v => A.lowCodes ++ A.shiftCodes v) hc o A.target
  have he (v : A.Input) : (((A.horizontal s v).1 : ℤ) : SharedCoordinates.Low L i) = v.1 := by
    simpa only [horizontal,Int.cast_natCast] using A.offset_low v
  simpa only [codes,records,source,he] using h

private theorem shift_get (z : ℕ) (j : ZMod q) :
    (numericalSlotShift (A.moduliList.map (z % ·))).getD j.val 0 =
      (SlotShift.shift (A.outputCRT (z : ZMod A.moduliList.prod)) j).val := by
  have he : A.moduliList.map (z % ·) =
      List.ofFn (fun t : Fin q =>
        (A.outputCRT (z : ZMod A.moduliList.prod) (t.val : ZMod q)).val) := by
    have hc (t : Fin q) :
        A.outputCRT (z : ZMod A.moduliList.prod) (t.val : ZMod q) = (z : ZMod (A.moduli t.val)) := by
      exact congrFun (map_natCast A.outputCRT z) (t.val : ZMod q)
    change (List.ofFn (fun t : Fin q => A.moduli (t.val : ZMod q))).map (z % ·) = _
    rw [List.map_ofFn]
    congr 1
    funext t
    change z % A.moduli (t.val : ZMod q) = _
    rw [hc,ZMod.val_natCast]
  rw [he]
  exact numericalSlotShift_correct A.one_lt _ j

private def inputOf (l z : ℕ) : A.Input := (l,A.outputCRT (z : ZMod A.moduliList.prod))

private theorem inputOf_surj :
    ∀ v : A.Input, ∃ l < L.lowSize i, ∃ z < A.moduliList.prod, A.inputOf l z = v := by
  intro v
  let z := A.outputCRT.symm v.2
  refine ⟨v.1.val,ZMod.val_lt _,z.val,ZMod.val_lt _,?_⟩
  unfold inputOf
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact Prod.ext rfl (A.outputCRT.apply_symm_apply _)

private theorem numericalRecord_offset (s : ℤ) (remaining : List ℕ) (l z : ℕ) :
    (numericalSlotRecord (order L,s,[L.lowSize i],remaining,A.moduliList,[]) l z).1 =
      A.horizontal s (A.inputOf l z) := by
  let v := A.inputOf l z
  let observed := A.moduliList
  let shifts := numericalSlotShift (observed.map (z % ·))
  let cs : CongruenceList := [(L.lowSize i,l % L.lowSize i)] ++
    (List.range observed.length).map (fun j => (observed.getD j 0,
      differenceResidue (observed.getD j 0) ((observed.map (z % ·)).getD j 0) (shifts.getD j 0)))
  have hm (j : ZMod q) :
      differenceResidue (observed.getD j.val 0) ((observed.map (z % ·)).getD j.val 0)
        (shifts.getD j.val 0) = (v.2 j - SlotShift.shift v.2 j).val := by
    have hj : j.val < observed.length := by simpa [observed,moduliList] using ZMod.val_lt j
    have hr : ((observed.map (z % ·)).getD j.val 0) = z % A.moduli j := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,
        ← List.getD_eq_getElem _ _ hj,A.moduliList_get]
    rw [hr,A.moduliList_get,A.shift_get,differenceResidue_eq]
    simp only [v,inputOf,map_natCast,ZMod.natCast_mod,ZMod.natCast_zmod_val]
    rfl
  have hp (n : ℕ) : Congruences cs n ↔
      A.recordCRT (n : ZMod A.modulus) = (v.1,v.2-SlotShift.shift v.2) := by
    rw [map_natCast,Prod.ext_iff,funext_iff]
    have hlow : n % L.lowSize i = (l % L.lowSize i) % L.lowSize i ↔
        (n : SharedCoordinates.Low L i) = (l : SharedCoordinates.Low L i) := by
      rw [Nat.mod_mod, ← (ZMod.val_injective (L.lowSize i)).eq_iff,
        ZMod.val_natCast,ZMod.val_natCast]
    have he :
        Congruences cs n ↔
          (n % L.lowSize i = (l % L.lowSize i) % L.lowSize i) ∧
            ∀ j < observed.length, n % observed.getD j 0 =
              differenceResidue (observed.getD j 0) ((observed.map (z % ·)).getD j 0)
                (shifts.getD j 0) % observed.getD j 0 := by
      constructor
      · intro h
        exact ⟨h (L.lowSize i,l % L.lowSize i) (List.mem_append_left _ (List.mem_singleton_self _)),fun j hj => h _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩))⟩
      · rintro ⟨hl,hh⟩ c hc
        change c ∈ [_] ++ _ at hc
        rcases List.mem_append.mp hc with hc|hc
        · obtain rfl := List.mem_singleton.mp hc
          exact hl
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
          exact hh j (List.mem_range.mp hj)
    rw [he,hlow]
    change (_ ∧ _) ↔ ((n : SharedCoordinates.Low L i) = (l : SharedCoordinates.Low L i)) ∧ _
    apply and_congr_right
    intro _
    constructor
    · intro hn j
      have hj : j.val < observed.length := by simpa [observed,moduliList] using ZMod.val_lt j
      have h := hn j.val hj
      rw [hm,A.moduliList_get,Nat.mod_eq_of_lt (ZMod.val_lt _)] at h
      change (n : ZMod (A.moduli j)) = v.2 j - SlotShift.shift v.2 j
      exact ZMod.val_injective _ (by simpa only [ZMod.val_natCast] using h)
    · intro hn j hj
      have hj' : j < q := by simpa [observed,moduliList] using hj
      let u : ZMod q := j
      have hu : u.val = j := ZMod.val_natCast_of_lt hj'
      rw [← hu,hm,A.moduliList_get,Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have he : (n : ZMod (A.moduli u)) = v.2 u - SlotShift.shift v.2 u := hn u
      simpa only [ZMod.val_natCast] using congrArg ZMod.val he
  have h := residueSearch_of_equiv A.recordCRT.toEquiv (v.1,v.2-SlotShift.shift v.2) cs hp
  change evaluatedSlotOffset
    (([L.lowSize i] : List ℕ).prod * observed.prod * ([] : List ℕ).prod)
    (([L.lowSize i].map fun p => (p,l%p)) ++ ([] : List ℕ).map (·,0) ++ _) s =
      A.horizontal s v
  simp only [List.prod_singleton,List.prod_nil,mul_one,List.map_singleton,List.map_nil,List.append_nil]
  change evaluatedSlotOffset A.modulus cs s = _
  rw [evaluatedSlotOffset,h]
  rfl

private theorem numericalRecord_selected (s : ℤ) (remaining : List ℕ) (l z n : ℕ)
    (hr : ∀ r, r ∈ remaining ↔ ∃ j ≠ i, r = L.lowSize j) :
    Congruences (numericalSlotRecord (order L,s,[L.lowSize i],remaining,A.moduliList,[]) l z).2 n ↔
      Congruences ((L.lowSize i ^ 2,
        ((A.horizontal s (A.inputOf l z)).1 % (L.lowSize i ^ 2 : ℕ)).toNat) ::
        A.lowCodes ++ A.shiftCodes (A.inputOf l z)) n := by
  have hlo : ∀ r, r ∈ remaining ↔ r ∈ A.otherLows := by
    intro r
    simp only [otherLows,hr,List.mem_map,Finset.mem_toList,Finset.mem_erase,Finset.mem_univ,and_true]
    exact exists_congr (fun j => and_congr_right (fun _ => eq_comm))
  let obs := A.moduliList
  let shift := numericalSlotShift (obs.map (z % ·))
  have ho (p : ℕ × ℕ) :
      p ∈ (List.range obs.length).map (fun j => (obs.getD j 0,shift.getD j 0)) ↔
        p ∈ A.shiftCodes (A.inputOf l z) := by
    have hlen : obs.length = q := List.length_ofFn
    have hentry (j : ℕ) (hj : j < q) :
        (obs.getD j 0,shift.getD j 0) =
          (A.moduli (j : ZMod q),(SlotShift.shift (A.inputOf l z).2 (j : ZMod q)).val) := by
      have hval : (j : ZMod q).val = j := ZMod.val_natCast_of_lt hj
      exact Prod.ext (by simpa only [hval] using A.moduliList_get (j : ZMod q))
        (by
          change (numericalSlotShift (A.moduliList.map (z % ·))).getD j 0 =
            (SlotShift.shift (A.outputCRT (z : ZMod A.moduliList.prod)) (j : ZMod q)).val
          simpa only [hval] using A.shift_get z (j : ZMod q))
    simp only [List.mem_map,List.mem_range,hlen,shiftCodes,List.mem_ofFn]
    exact ⟨fun ⟨j,hj,hp⟩ => ⟨⟨j,hj⟩,(hentry j hj).symm.trans hp⟩,
      fun ⟨j,hj⟩ => ⟨j.val,j.isLt,(hentry j.val j.isLt).trans hj⟩⟩
  have hoff := A.numericalRecord_offset s remaining l z
  have hc :
      (numericalSlotRecord (order L,s,[L.lowSize i],remaining,A.moduliList,[]) l z).2 =
        [(L.lowSize i ^ 2,((A.horizontal s (A.inputOf l z)).1 % (L.lowSize i ^ 2 : ℕ)).toNat)] ++
          remaining.map (·,0) ++ (List.range obs.length).map (fun j => (obs.getD j 0,shift.getD j 0)) := by
    change [(L.lowSize i ^ 2,
      (((numericalSlotRecord (order L,s,[L.lowSize i],remaining,A.moduliList,[]) l z).1).1 %
        (L.lowSize i ^ 2 : ℕ)).toNat)] ++ remaining.map (·,0) ++ _ = _
    rw [hoff]
  rw [hc]
  apply forall_congr'
  intro p
  have he : p ∈ remaining.map (·,0) ↔ p ∈ A.lowCodes := by
    simp only [lowCodes,List.mem_map,hlo]
  simp only [List.singleton_append,List.mem_cons,List.mem_append,he,ho]

theorem numerical_eq (s : ℤ) (remaining : List ℕ)
    (hr : ∀ r, r ∈ remaining ↔ ∃ j ≠ i, r = L.lowSize j) :
    (numericalSlotActivation (order L,s,[L.lowSize i],remaining,A.moduliList,[])).toFinset =
      (A.codes s).toFinset := by
  ext p
  have hs (l z : ℕ) :
      p ∈ numericalBatchPoints (order L)
        (numericalSlotRecord (order L,s,[L.lowSize i],remaining,A.moduliList,[]) l z) ↔
      p ∈ congruenceBatchCodes (order L) (L.lowSize i)
        (A.horizontal s (A.inputOf l z)) (A.lowCodes ++ A.shiftCodes (A.inputOf l z)) := by
    unfold numericalBatchPoints congruenceBatchCodes
    simp only [List.mem_map,List.mem_filter,A.numericalRecord_offset,
      decide_eq_true_eq,A.numericalRecord_selected s remaining l z _ hr]
    rfl
  simp only [numericalSlotActivation,List.prod_singleton,codes,records,congruenceBatchDeck,
    List.mem_toFinset,List.flatMap_map,List.mem_flatMap,List.mem_range,
    Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨l,_,z,_,hp⟩
    exact ⟨A.inputOf l z,(hs _ _).mp hp⟩
  · rintro ⟨v,hv⟩
    obtain ⟨l,hl,z,hz,rfl⟩ := A.inputOf_surj v
    exact ⟨l,hl,z,hz,(hs _ _).mpr hv⟩

/-- If the observed outputs follow the row and only its low coordinate
changes, one of the private markers must vary. -/
theorem exists_nonconstant [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    (s : ℤ) (o : SharedCoordinates.Outputs L) (x : SharedCoordinates.Base L) (c : SharedCoordinates.Low L i → A.Values)
    (hc : ∀ v, A.observe (SharedCoordinates.point L o (A.source s x v)).2 = c v.1)
    (hd : ¬ A.moduli 0 ∣ L.lowSize i)
    (ht : Tiles ((A.codes s).toFinset.image (SharedCoordinates.decodePoint L)) (Set.range (SharedCoordinates.point L o))) :
    ∃ j ≠ 0, ¬ ∃ a, ∀ l, c l j = a := by
  have h := (A.codes_iff crt s o).mp ht x
  simp only [hc] at h
  exact MarkerShift.activation_nonconstant A.one_lt (by simpa using hd) c
    (fun v : A.Input => o.high (A.source s x v) i) h

/-- The shared contribution of other rows can be added as a constant
on the entire source fibre of the activation test. -/
theorem codes_of_blocks [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    (s : ℤ) (o : SharedCoordinates.Outputs L)
    (model : ∀ x : SharedCoordinates.Base L, ∃ (j : ZMod q) (P Q : Type)
        (D : LabeledBlocks (SharedCoordinates.Low L i) P Q (A.moduli 0) (A.moduli j))
        (other : A.Values),
      (∀ v : A.Input, A.observe (SharedCoordinates.point L o (A.source s x v)).2 =
        other + (match D.decode (x.2 i-v.1) with
          | .inl (_,y) => MarkerShift.blockOutput 0 y
          | .inr (_,y) => MarkerShift.blockOutput j y)) ∧
      (∀ v : A.Input, o.high (A.source s x v) i =
        D.T (x.1.1-(A.offset v : ℤ)) (x.2 i-v.1))) :
    Tiles ((A.codes s).toFinset.image (SharedCoordinates.decodePoint L)) (Set.range (SharedCoordinates.point L o)) := by
  apply (A.codes_iff crt s o).mpr
  intro x
  obtain ⟨j,P,Q,D,b,ho,hh⟩ := model x
  let H (v : A.Input) : ℤ := A.offset v
  have hH (v : A.Input) (l : ZMod q) :
      (H v : ZMod (A.moduli l)) = v.2 l - SlotShift.shift v.2 l := by
    rw [show H v = (A.offset v : ℤ) from rfl,Int.cast_natCast]
    exact A.offset_read v l
  have h := MarkerShift.partition_bijective A.one_lt j D x.1.1 (x.2 i) H hH
  have hh' := ((Equiv.addLeft b).prodCongr (Equiv.refl (SharedCoordinates.Low L i))).bijective.comp h
  convert hh' using 1
  funext v
  rw [ho,hh]
  simp only [Function.comp_apply,Equiv.prodCongr_apply,
    H,add_assoc]
  cases D.decode (x.2 i-v.1) <;> rfl

end Read
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
