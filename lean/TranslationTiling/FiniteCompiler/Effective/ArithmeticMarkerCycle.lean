import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerDependence
import TranslationTiling.FiniteCompiler.Effective.FourValueDigits
import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerPrimeBound

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Packed SharedCoordinates Effective
open scoped Classical

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
set_option allowUnsafeReducibility true
attribute [local reducible] baseFrame Frame.current ordinaryRow seedRow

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

theorem cycleModuli_first (i : Row) (a : FourValueLabel (k := 0) i) :
    (F.cycleModuli i a).1 = F.ownFirst i := by
  by_cases h : i.val < 18 <;> simp [cycleModuli,ownFirst,h]

theorem cycleModuli_second_dvd (i : Row) (a : FourValueLabel (k := 0) i) :
    (F.cycleModuli i a).2 ∣ L.secondSize (F.row i) := by
  unfold cycleModuli
  split
  · rename_i h
    let j : Ordinary := ⟨i.val,h⟩
    let b := ofLegacy j ((ordinary_toOrdinary i h).symm ▸ a)
    have he := F.marker_dvd_second j b
    rwa [show F.current j = F.row i from congrArg F.row (ordinary_toOrdinary i h)] at he
  · exact dvd_refl _

def cycleTail (i : Row) (a : FourValueLabel (k := 0) i) :
    ZMod (L.secondSize (F.row i)) →+ ZMod (F.cycleModuli i a).2 :=
  (ZMod.castHom (F.cycleModuli_second_dvd i a) _).toAddMonoidHom

def usefulCycleRead (i : Row) (a : FourValueLabel (k := 0) i) :
    (ZMod (L.firstSize (F.row i)) × ZMod (L.secondSize (F.row i))) →+ F.CycleObserved i a :=
  (((ZMod.ringEquivCongr (F.cycleModuli_first i a).symm).toAddMonoidHom.comp
    (ZMod.castHom (F.ownFirst_dvd i) _).toAddMonoidHom).comp
    (AddMonoidHom.fst ..)).prod ((F.cycleTail i a).comp (AddMonoidHom.snd ..))

def cycleRead (i : Row) (a : FourValueLabel (k := 0) i) :
    Factor L →+ F.CycleObserved i a :=
  (F.usefulCycleRead i a).comp (privateUseful L (F.row i))

theorem cycleRead_decode (i : Row) (a : FourValueLabel (k := 0) i) (n : ℕ) :
    F.cycleRead i a (SharedCoordinates.decode L n) =
      ((n : ZMod (F.cycleModuli i a).1),(n : ZMod (F.cycleModuli i a).2)) := by
  apply Prod.ext
  · change ZMod.ringEquivCongr (F.cycleModuli_first i a).symm
      (ZMod.castHom (F.ownFirst_dvd i) (ZMod (F.ownFirst i)) (n : ZMod (L.firstSize (F.row i)))) = _
    rw [map_natCast,map_natCast]
  · exact map_natCast (ZMod.castHom (F.cycleModuli_second_dvd i a) (ZMod (F.cycleModuli i a).2)) n

theorem usefulCycleRead_surj (i : Row) (a : FourValueLabel (k := 0) i) :
    Function.Surjective (F.usefulCycleRead i a) := by
  haveI : NeZero (F.cycleModuli i a).1 := ⟨(F.cycleModuli_pos i a).1.ne'⟩
  haveI : NeZero (F.cycleModuli i a).2 := ⟨(F.cycleModuli_pos i a).2.ne'⟩
  rintro ⟨x,y⟩
  refine ⟨((x.val : ZMod (L.firstSize (F.row i))),(y.val : ZMod (L.secondSize (F.row i)))),Prod.ext ?_ ?_⟩
  · change ZMod.ringEquivCongr (F.cycleModuli_first i a).symm
      (ZMod.castHom (F.ownFirst_dvd i) (ZMod (F.ownFirst i)) (x.val : ZMod (L.firstSize (F.row i)))) = x
    rw [map_natCast,map_natCast,ZMod.natCast_zmod_val]
  · change ZMod.castHom (F.cycleModuli_second_dvd i a) (ZMod (F.cycleModuli i a).2)
      (y.val : ZMod (L.secondSize (F.row i))) = y
    rw [map_natCast,ZMod.natCast_zmod_val]

def rowFunction (o : SharedCoordinates.Outputs L) (x : Plane) (i : Row)
    (a : FourValueLabel (k := 0) i) (u : SharedCoordinates.Low L (F.row i)) : F.CycleObserved i a :=
  F.cycleRead i a (SharedCoordinates.point L o (x,Function.update 0 (F.row i) u)).2

theorem use_own (i : Row) (a : FourValueLabel (k := 0) i) {u v : Factor L}
    (h : F.ownPair i u = F.ownPair i v) :
    F.cycleRead i a u = F.cycleRead i a v := by
  apply Prod.ext
  · exact congrArg (fun z : ZMod (F.ownFirst i) × ZMod (L.secondSize (F.row i)) =>
      ZMod.ringEquivCongr (F.cycleModuli_first i a).symm z.1) h
  · exact congrArg (fun z : ZMod (F.ownFirst i) × ZMod (L.secondSize (F.row i)) =>
      F.cycleTail i a z.2) h

theorem cycle_factors {o : SharedCoordinates.Outputs L} (h : F.Dependence o)
    (i : Row) (a : FourValueLabel (k := 0) i) (x : SharedCoordinates.Base L) :
    F.cycleRead i a (SharedCoordinates.point L o x).2 = F.rowFunction o x.1 i a (x.2 (F.row i)) :=
  F.use_own i a (F.owned_factors h i x)

theorem cycle_ordinary (i : Ordinary) (a : FourValueLabel (k := 0) (ordinaryRow i))
    (u v : Factor L) :
    F.cycleRead (ordinaryRow i) a u = F.cycleRead (ordinaryRow i) a v ↔
      F.markerProjection i (ofLegacy i a) u = F.markerProjection i (ofLegacy i a) v := by
  have h₁ : (F.cycleModuli (ordinaryRow i) a).1 = 1 :=
    (F.cycleModuli_first _ _).trans (if_pos i.isLt)
  have h₂ : (F.cycleModuli (ordinaryRow i) a).2 = marker i (ofLegacy i a) := by
    unfold cycleModuli
    rw [dite_eq_left (show (ordinaryRow i).val < 18 from i.isLt)]
  have h₂' (y : Factor L) :
      ZMod.ringEquivCongr h₂ (F.cycleRead (ordinaryRow i) a y).2 =
        F.markerProjection i (ofLegacy i a) y := by
    let z := (privateUseful L (F.current i) y).2
    letI : NeZero (L.secondSize (F.current i)) := ⟨by rw [F.second_eq]; exact (second_pos _).ne'⟩
    have he : (z.val : ZMod (L.secondSize (F.current i))) = z := ZMod.natCast_zmod_val _
    change ZMod.ringEquivCongr h₂ (ZMod.castHom (F.cycleModuli_second_dvd (ordinaryRow i) a)
      (ZMod (F.cycleModuli (ordinaryRow i) a).2) z) =
      ZMod.castHom (F.marker_dvd_second i (ofLegacy i a)) (ZMod (marker i (ofLegacy i a))) z
    rw [← he,map_natCast,map_natCast,map_natCast]
  constructor
  · intro he
    rw [← h₂',← h₂',he]
  · intro h
    apply Prod.ext
    · exact (ZMod.ringEquivCongr h₁).injective (Subsingleton.elim (α := ZMod 1) _ _)
    · exact (ZMod.ringEquivCongr h₂).injective (by rw [h₂',h₂',h])

theorem cycle_seed (t : Fin 2) (a : FourValueLabel (k := 0) (seedRow t))
    (u v : Factor L) :
    F.cycleRead (seedRow t) a u = F.cycleRead (seedRow t) a v ↔
      privateUseful L (F.row (seedRow t)) u = privateUseful L (F.row (seedRow t)) v := by
  have h : ¬ (seedRow t).val < 18 := by change ¬ 18+t.val < 18; omega
  have he : (F.cycleModuli (seedRow t) a).2 = L.secondSize (F.row (seedRow t)) := by
    unfold cycleModuli
    rw [dite_eq_right h]
  have ha : F.ownFirst (seedRow t) = L.firstSize (F.row (seedRow t)) := if_neg h
  let e := (ZMod.ringEquivCongr ((F.cycleModuli_first (seedRow t) a).trans ha)).prodCongr
    (ZMod.ringEquivCongr he)
  have hp (w : Factor L) : e (F.cycleRead (seedRow t) a w) = privateUseful L (F.row (seedRow t)) w := by
    apply Prod.ext
    · let z := (privateUseful L (F.row (seedRow t)) w).1
      haveI : NeZero (L.firstSize (F.row (seedRow t))) := ⟨by rw [F.first_eq]; exact (first_pos _).ne'⟩
      have hz : (z.val : ZMod (L.firstSize (F.row (seedRow t)))) = z := ZMod.natCast_zmod_val _
      change ZMod.ringEquivCongr ((F.cycleModuli_first (seedRow t) a).trans ha)
        (ZMod.ringEquivCongr (F.cycleModuli_first (seedRow t) a).symm
          (ZMod.castHom (F.ownFirst_dvd (seedRow t)) (ZMod (F.ownFirst (seedRow t))) z)) = z
      rw [← hz,map_natCast,map_natCast,map_natCast]
    · let z := (privateUseful L (F.row (seedRow t)) w).2
      haveI : NeZero (L.secondSize (F.row (seedRow t))) := ⟨by rw [F.second_eq]; exact (second_pos _).ne'⟩
      have hz : (z.val : ZMod (L.secondSize (F.row (seedRow t)))) = z := ZMod.natCast_zmod_val _
      change ZMod.ringEquivCongr he (ZMod.castHom (F.cycleModuli_second_dvd (seedRow t) a)
        (ZMod (F.cycleModuli (seedRow t) a).2) z) = z
      rw [← hz,map_natCast,map_natCast]
  rw [← hp u,← hp v,e.injective.eq_iff]

theorem rowFunction_line {o : SharedCoordinates.Outputs L} (h : F.Dependence o)
    (i : Ordinary) (a : FourValueLabel (k := 0) (ordinaryRow i)) (x y : Plane)
    (hx : line i x = line i y) (u : SharedCoordinates.Low L (F.row (ordinaryRow i))) :
    F.rowFunction o x (ordinaryRow i) a u = F.rowFunction o y (ordinaryRow i) a u := by
  rw [rowFunction,rowFunction,F.cycle_ordinary]
  have hh := F.pair_line h i x y (Function.update 0 (F.current i) u) hx
  unfold markerProjection
  have he := congrArg
    (fun z : ZMod (L.firstSize (F.anchor i)) × ZMod (L.secondSize (F.current i)) => z.2) hh
  exact congrArg (ZMod.castHom (F.marker_dvd_second i (ofLegacy i a)) (ZMod (marker i (ofLegacy i a)))) he

theorem cycle_active_ordinary (o : SharedCoordinates.Outputs L) (i : Ordinary)
    (a : FourValueLabel (k := 0) (ordinaryRow i)) (x : Plane) :
    DigitActive (F.rowFunction o x (ordinaryRow i) a) ⊤ ↔
    DigitActive (fun l : SharedCoordinates.Low L (F.current i) =>
      F.markerProjection i (ofLegacy i a)
        (SharedCoordinates.point L o (x,Function.update 0 (F.current i) l)).2) ⊤ := by
  simp only [DigitActive,rowFunction,ne_eq,F.cycle_ordinary]

theorem cycle_active_seed (o : SharedCoordinates.Outputs L) (t : Fin 2)
    (a : FourValueLabel (k := 0) (seedRow t)) (x : Plane) :
    DigitActive (F.rowFunction o x (seedRow t) a) ⊤ ↔
    DigitActive (fun l : SharedCoordinates.Low L (F.row (seedRow t)) =>
      o.privateOutput (x,Function.update 0 (F.row (seedRow t)) l) (F.row (seedRow t))) ⊤ := by
  simp only [DigitActive,rowFunction,ne_eq,F.cycle_seed] <;> rfl



end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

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
    (numberedRead i a).1 ∣ (numberedRow i).2.1 ∧
      (numberedRead i a).2 ∣ (numberedRow i).2.2 := by
  let r : Row := ⟨i,hi⟩
  by_cases ha : a < (rowDigits (fourValueRows 0) r).length
  · have he := numberedRead_eq r ⟨a,ha⟩
    change numberedRead i a = _ at he
    rw [he,show numberedRow i = _ from numberedRow_eq r]
    exact ⟨(baseFrame.cycleModuli_first r _).symm ▸ baseFrame.ownFirst_dvd r,
      baseFrame.cycleModuli_second_dvd r _⟩
  · have hd : numberedRead i a = (1,1) := by
      change (readData.getD r.val []).getD a (1,1) = _
      rw [readData_get]
      exact List.getD_eq_default _ _ (by rw [List.length_ofFn]; exact Nat.le_of_not_gt ha)
    rw [hd]
    exact ⟨one_dvd _,one_dvd _⟩

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
