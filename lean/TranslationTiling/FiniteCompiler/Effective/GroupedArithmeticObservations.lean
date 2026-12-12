import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticDependence
import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticPrimeBound
import TranslationTiling.FiniteCompiler.Effective.FourValueDigits
import TranslationTiling.FiniteCompiler.Effective.SharedKernel

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open Packed SharedCoordinates Effective
open scoped Classical

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

theorem ordinary_toOrdinary (i : Row) (hi : i.val < 18) : ordinaryRow ⟨i.val,hi⟩ = i := Fin.ext rfl

theorem arity_eq (i : Ordinary) :
    (blocks i).length = (rowDigits (fourValueRows 0) (ordinaryRow i)).length :=
  (by decide +kernel : ∀ i : Ordinary,
    (blocks i).length = (rowDigits (fourValueRows 0) (ordinaryRow i)).length) i

def ofLegacy (i : Ordinary) (a : FourValueLabel (k := 0) (ordinaryRow i)) : Label i :=
  (finCongr (arity_eq i)).symm a

theorem seedRow_eq (t : Fin 2) : seedRow t = fourValueSeedRow 0 t := by
  apply Fin.ext
  change 18+t.val = (fourValueRows 0).length-2+t.val
  rw [fourValueRows_length]

variable {I : Type*} [Fintype I] [DecidableEq I] {L : Layout I}
variable (F : Frame L)

namespace Frame

def cycleModuli (i : Row) (a : FourValueLabel (k := 0) i) : ℕ × ℕ :=
  if h : i.val < 18 then
    let j : Ordinary := ⟨i.val,h⟩
    let b : Label j := ofLegacy j ((ordinary_toOrdinary i h).symm ▸ a)
    (1,marker j b)
  else (L.firstSize (F.row i),L.secondSize (F.row i))

theorem cycleModuli_pos (i : Row) (a : FourValueLabel (k := 0) i) :
    0 < (F.cycleModuli i a).1 ∧ 0 < (F.cycleModuli i a).2 := by
  unfold cycleModuli
  split
  · exact ⟨Nat.one_pos,(marker_prime ..).pos⟩
  · rw [F.first_eq,F.second_eq]
    exact ⟨first_pos _,second_pos _⟩

abbrev CycleObserved (i : Row) (a : FourValueLabel (k := 0) i) :=
  ZMod (F.cycleModuli i a).1 × ZMod (F.cycleModuli i a).2

instance cycleFinite (i : Row) (a : FourValueLabel (k := 0) i) : Fintype (F.CycleObserved i a) := by
  haveI : NeZero (F.cycleModuli i a).1 := ⟨(F.cycleModuli_pos i a).1.ne'⟩
  haveI : NeZero (F.cycleModuli i a).2 := ⟨(F.cycleModuli_pos i a).2.ne'⟩
  infer_instance


theorem cycleModuli_first_dvd (i : Row) (a : FourValueLabel (k := 0) i) :
    (F.cycleModuli i a).1 ∣ L.firstSize (F.row (storage i)) := by
  by_cases hi : i.val < 18
  · simp [cycleModuli,hi]
  · simp [cycleModuli,storage,hi]

theorem cycleModuli_second_dvd (i : Row) (a : FourValueLabel (k := 0) i) :
    (F.cycleModuli i a).2 ∣ L.secondSize (F.row (storage i)) := by
  by_cases hi : i.val < 18
  · let k : Ordinary := ⟨i.val,hi⟩
    let b := ofLegacy k ((ordinary_toOrdinary i hi).symm ▸ a)
    have h := F.moduli_dvd_second k (labelIndex k b) (labelIndex_ne_zero k b)
    rw [moduli_label] at h
    simp only [cycleModuli,storage,dite_eq_left hi]
    exact h
  · simp [cycleModuli,storage,hi]

def usefulCycleRead (i : Row) (a : FourValueLabel (k := 0) i) :
    (ZMod (L.firstSize (F.row (storage i))) × ZMod (L.secondSize (F.row (storage i)))) →+ F.CycleObserved i a :=
  (ZMod.castHom (F.cycleModuli_first_dvd i a) _).toAddMonoidHom.prodMap
    (ZMod.castHom (F.cycleModuli_second_dvd i a) _).toAddMonoidHom

theorem usefulCycleRead_surj (i : Row) (a : FourValueLabel (k := 0) i) :
    Function.Surjective (F.usefulCycleRead i a) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := ZMod.castHom_surjective (F.cycleModuli_first_dvd i a) x
  obtain ⟨v,hv⟩ := ZMod.castHom_surjective (F.cycleModuli_second_dvd i a) y
  exact ⟨(u,v),Prod.ext hu hv⟩

def cycleRead (i : Row) (a : FourValueLabel (k := 0) i) : Factor L →+ F.CycleObserved i a :=
  (F.usefulCycleRead i a).comp (privateUseful L (F.row (storage i)))

theorem cycleRead_decode (i : Row) (a : FourValueLabel (k := 0) i) (n : ℕ) :
    F.cycleRead i a (SharedCoordinates.decode L n) =
      ((n : ZMod (F.cycleModuli i a).1),(n : ZMod (F.cycleModuli i a).2)) :=
  Prod.ext (map_natCast (ZMod.castHom (F.cycleModuli_first_dvd i a) _) n)
    (map_natCast (ZMod.castHom (F.cycleModuli_second_dvd i a) _) n)

def rowFunction (o : SharedCoordinates.Outputs L) (x : Plane) (u : ∀ j, SharedCoordinates.Low L j) (i : Row)
    (a : FourValueLabel (k := 0) i) (l : SharedCoordinates.Low L (F.row i)) :=
  F.cycleRead i a (SharedCoordinates.point L o (x,Function.update u (F.row i) l)).2

theorem rowFunction_factors {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (x : Plane)
    (u v : ∀ j, SharedCoordinates.Low L j) (i : Row) (a : FourValueLabel (k := 0) i)
    (hu : ∀ j ∈ F.group i, j ≠ F.row i → v j = u j) :
    F.cycleRead i a (SharedCoordinates.point L o (x,v)).2 = F.rowFunction o x u i a (v (F.row i)) := by
  apply congrArg (F.usefulCycleRead i a)
  apply F.owned_factors h i x
  intro j hj
  by_cases he : j = F.row i
  · subst j; rw [Function.update_self]
  · rw [Function.update_of_ne he]; exact hu j hj he

theorem rowFunction_line {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (i : Ordinary)
    (a : FourValueLabel (k := 0) (ordinaryRow i)) (x y : Plane) (hu : line i x = line i y)
    (u : ∀ j, SharedCoordinates.Low L j) :
    F.rowFunction o x u (ordinaryRow i) a = F.rowFunction o y u (ordinaryRow i) a := by
  funext l
  apply congrArg (F.usefulCycleRead (ordinaryRow i) a)
  exact F.group_line h i x y _ hu

variable [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
include crt

theorem cycle_ordinary (i : Ordinary) (a : FourValueLabel (k := 0) (ordinaryRow i)) (v w : Factor L) :
    F.cycleRead (ordinaryRow i) a v = F.cycleRead (ordinaryRow i) a w ↔
    F.markerProjection i (ofLegacy i a) v = F.markerProjection i (ofLegacy i a) w := by
  let k := ofLegacy i a
  have h₁ : (F.cycleModuli (ordinaryRow i) a).1 = 1 := by
    simp [cycleModuli,ordinaryRow,i.isLt]
  have h₂ : (F.cycleModuli (ordinaryRow i) a).2 = marker i k := by
    unfold cycleModuli
    rw [dite_eq_left (show (ordinaryRow i).val < 18 from i.isLt)]
    rfl
  have ht (v : Factor L) : ZMod.ringEquivCongr h₂ (F.cycleRead (ordinaryRow i) a v).2 =
      F.markerProjection i k v := by
    obtain ⟨n,_,hn⟩ := decode_bounded_surjective L crt v
    rw [← hn,F.cycleRead_decode,F.markerProjection_decode,map_natCast]

  constructor
  · intro he; rw [← ht,← ht,he]
  · intro he; apply Prod.ext
    · exact (ZMod.ringEquivCongr h₁).injective (Subsingleton.elim (α := ZMod 1) _ _)
    · apply (ZMod.ringEquivCongr h₂).injective; rwa [ht,ht]

theorem cycle_active_ordinary (o : SharedCoordinates.Outputs L) (i : Ordinary)
    (a : FourValueLabel (k := 0) (ordinaryRow i)) (x : Plane) (u : ∀ j, SharedCoordinates.Low L j) :
    DigitActive (F.rowFunction o x u (ordinaryRow i) a) ⊤ ↔
      DigitActive (fun l => F.markerProjection i (ofLegacy i a) (SharedCoordinates.point L o
        (x,Function.update u (F.current i) l)).2) ⊤ := by
  constructor
  · rintro ⟨p,q,h,hne⟩; exact ⟨p,q,h,fun he => hne ((F.cycle_ordinary crt i a _ _).mpr he)⟩
  · rintro ⟨p,q,h,hne⟩; exact ⟨p,q,h,fun he => hne ((F.cycle_ordinary crt i a _ _).mp he)⟩

theorem cycle_seed (t : Fin 2) (a : FourValueLabel (k := 0) (seedRow t)) (v w : Factor L) :
    F.cycleRead (seedRow t) a v = F.cycleRead (seedRow t) a w ↔
      privateUseful L (F.row (seedRow t)) v = privateUseful L (F.row (seedRow t)) w := by
  have ht : ¬(seedRow t).val < 18 := by change ¬18+t.val < 18; omega
  have hm : F.cycleModuli (seedRow t) a =
      (L.firstSize (F.row (seedRow t)),L.secondSize (F.row (seedRow t))) := by simp [cycleModuli,ht]
  let e := (ZMod.ringEquivCongr (congrArg Prod.fst hm)).prodCongr (ZMod.ringEquivCongr (congrArg Prod.snd hm))
  have he (v : Factor L) : e (F.cycleRead (seedRow t) a v) = privateUseful L (F.row (seedRow t)) v := by
    obtain ⟨n,_,hn⟩ := decode_bounded_surjective L crt v
    rw [← hn,F.cycleRead_decode,privateUseful_decode]
    exact map_natCast e n
  rw [← he v,← he w,e.injective.eq_iff]

theorem cycle_active_seed (o : SharedCoordinates.Outputs L) (t : Fin 2)
    (a : FourValueLabel (k := 0) (seedRow t)) (x : Plane) (u : ∀ j, SharedCoordinates.Low L j) :
    DigitActive (F.rowFunction o x u (seedRow t) a) ⊤ ↔
      DigitActive (fun l => o.privateOutput (x,Function.update u (F.row (seedRow t)) l) (F.row (seedRow t))) ⊤ := by
  constructor
  · rintro ⟨p,q,h,hne⟩; exact ⟨p,q,h,fun he => hne ((F.cycle_seed crt t a _ _).mpr he)⟩
  · rintro ⟨p,q,h,hne⟩; exact ⟨p,q,h,fun he => hne ((F.cycle_seed crt t a _ _).mp he)⟩


end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open Packed Compiler.Effective Effective

noncomputable section

def readData : List (List (ℕ × ℕ)) :=
  List.ofFn fun i : Row => List.ofFn (baseFrame.cycleModuli i)

def numberedRead (i a : ℕ) : ℕ × ℕ :=
  (readData.getD i []).getD a (1,1)

@[fun_prop] theorem numberedRead_primrec :
    Primrec (fun z : ℕ × ℕ => numberedRead z.1 z.2) :=
  (Primrec.list_getD (1,1)).comp
    ((Primrec.list_getD []).comp (Primrec.const readData) Primrec.fst) Primrec.snd

theorem readData_get (i : Row) :
    readData.getD i.val [] = List.ofFn (baseFrame.cycleModuli i) := by
  have hi : i.val < readData.length := by simp only [readData,List.length_ofFn]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_ofFn ..

@[simp] theorem numberedRead_eq (i : Row) (a : FourValueLabel (k := 0) i) :
    numberedRead i.val a.val = baseFrame.cycleModuli i a := by
  unfold numberedRead
  rw [readData_get]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact a.isLt),List.getElem_ofFn]

theorem numberedRead_dvd (i a : ℕ) (hi : i < 20) :
    (numberedRead i a).1 ∣ (numberedRow (storage ⟨i,hi⟩).val).2.1 ∧
      (numberedRead i a).2 ∣ (numberedRow (storage ⟨i,hi⟩).val).2.2 := by
  let r : Row := ⟨i,hi⟩
  by_cases ha : a < (rowDigits (fourValueRows 0) r).length
  · have he := numberedRead_eq r ⟨a,ha⟩
    change numberedRead i a = _ at he
    rw [he,show numberedRow (storage r).val = _ from numberedRow_eq (storage r)]
    exact ⟨baseFrame.cycleModuli_first_dvd r _,
      baseFrame.cycleModuli_second_dvd r _⟩
  · have hd : numberedRead i a = (1,1) := by
      change (readData.getD r.val []).getD a (1,1) = _
      rw [readData_get]
      exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact Nat.le_of_not_gt ha)
    rw [hd]
    exact ⟨one_dvd _,one_dvd _⟩

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
