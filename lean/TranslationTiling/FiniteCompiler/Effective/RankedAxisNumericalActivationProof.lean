import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalActivation
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalInvariance
import TranslationTiling.FiniteCompiler.Effective.RankedAxisWords

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler Compiler.Effective
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m) (g : Bool) (d : Fin k)
variable (c : Fin m → RankedAxis.Cap) [NeZero (count c)]

theorem projection_decode (n : ℕ) (j : ZMod (count c)) :
    s.projection g d c (decode s.layout n) j = (n : ZMod (s.shiftModulus g d c j)) := by
  have he (i : ObservationKey m) : s.observationOfKey g d i (decode s.layout n) =
      (n : ZMod (s.prime (observationTag g d i))) := by
    rcases i with ⟨i,a | b⟩
    · exact s.observedFallback_decode (g,i,a,false) n
    · exact s.observedMarker_decode (g,d,i) b n
  exact he ((index c) j).val

def moduliList : List ℕ :=
  List.ofFn fun i : Fin (count c) => s.shiftModulus g d c (i.val : ZMod (count c))

theorem list_shift_check (h n : ℕ) :
    ((s.moduliList g d c).map (n % ·) =
      numericalSlotShift (inputShift (s.moduliList g d c) h n)) ↔
    (∀ j : ZMod (count c), (n : ZMod (s.shiftModulus g d c j)) =
      SlotShift.shift (fun a : ZMod (count c) =>
        ((h+n : ℕ) : ZMod (s.shiftModulus g d c a))) j) := by
  let J := count c
  let ps := s.moduliList g d c
  let v : Shift s g d c := fun j => ((h+n : ℕ) : ZMod (s.shiftModulus g d c j))
  have he : inputShift ps h n = List.ofFn fun i : Fin J => (v (i.val : ZMod J)).val := by
    simp only [inputShift,ps,moduliList,List.map_ofFn,v,ZMod.val_natCast,J]
    rfl
  have hlen : ps.length = J := List.length_ofFn
  have hp (j : ZMod J) :
    (ps.map (n % ·)).getD j.val 0 = (n : ZMod (s.shiftModulus g d c j)).val := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map,hlen]; exact ZMod.val_lt j)]
    simp only [ps,moduliList,List.getElem_map,List.getElem_ofFn,ZMod.natCast_zmod_val,
      ZMod.val_natCast]
  have hs (j : ZMod J) :
    (numericalSlotShift (inputShift ps h n)).getD j.val 0 = (SlotShift.shift v j).val := by
    rw [he]
    exact numericalSlotShift_correct (fun j => (s.shiftModulus_prime g d c j).one_lt) v j
  constructor
  · intro h j
    apply ZMod.val_injective _
    rw [← hp,← hs,h]
  · intro hz
    have hlen' : (numericalSlotShift (inputShift ps h n)).length = J := by
      unfold numericalSlotShift
      split <;> simp [inputShift,hlen]
    apply List.ext_getElem
    · rw [List.length_map,hlen,hlen']
    · intro i hi hi'
      have hj : i < J := by rwa [List.length_map,hlen] at hi
      let j : ZMod J := (i : ℕ)
      have hv : j.val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hj]
      have hh := (hp j).trans ((congrArg ZMod.val (hz j)).trans (hs j).symm)
      rw [hv,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hi'] at hh
      exact hh

theorem mem_mask_cases (v : SharedCoordinates.Ambient s.layout) :
    v ∈ s.mask g d c ↔
      ∃ z : ShiftPair s g d c, SlotActivationBatch s.layout (selectedRows g d c)
        (s.projection g d c) (s.offset g d c z) (SlotShift.shift z.2) v := by
  simp only [mask,selectedSlotTile,slotActivationTile,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Finset.mem_filter,Finset.mem_map]
  constructor
  · rintro ⟨z,_,hz⟩
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,⟨v.2,Prod.ext hz.1.symm rfl⟩,hz⟩

theorem offset_h_nat_bound (v : ShiftPair s g d c) : (s.offset g d c v).1.toNat < s.localOrder g d :=
  ZMod.val_lt _

/-- CRT uniqueness can be checked using just the ordinary residues of each
prime in the digit. -/
theorem offset_identify (h : ℕ) (hh : h < s.localOrder g d) (v : ShiftPair s g d c)
    (hr : ∀ j : LocalPrime m, (h : ZMod (s.localModulus g d j)) = s.residues g d c v j) :
    s.offset g d c v = ((h:ℤ),-AxisParameters.slopeNumber g*h) := by
  let z := (s.localCRT g d).symm (s.residues g d c v)
  have hz : z = (h : ZMod (s.localOrder g d)) := by
    apply (s.localCRT g d).injective
    rw [RingEquiv.apply_symm_apply,map_natCast]
    exact funext fun j => (hr j).symm
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt hh] at hval
  exact Prod.ext (congrArg Int.ofNat hval) (congrArg (fun h : ℕ => -AxisParameters.slopeNumber g*h) hval)


def localUsed (j : LocalPrime m) : Bool :=
  match j with
  | .inl (i,.inl a) => RankedAxis.selects (c i) a
  | .inl (i,.inr b) => observes c (i,.inr b)
  | .inr (i,a,false) => observes c (i,.inl a)
  | .inr (_,_,true) => false

theorem offset_zero_hidden (v : ShiftPair s g d c) (j : LocalPrime m)
    (hj : localUsed c j = false) :
    ((s.offset g d c v).1 : ZMod (s.localModulus g d j)) = 0 := by
  have he : s.residues g d c v j = 0 := by
    rcases j with ⟨i,a|b⟩ | ⟨i,a,b⟩
    · change RankedAxis.selects (c i) a = false at hj
      exact dif_neg (fun h => Bool.false_ne_true (hj.symm.trans h))
    · change observes c (i,.inr b) = false at hj
      exact dif_neg (fun h => Bool.false_ne_true (hj.symm.trans h))
    · cases b
      · change observes c (i,.inl a) = false at hj
        exact dif_neg (fun h => Bool.false_ne_true (hj.symm.trans h))
      · rfl
  exact (s.offset_residue g d c v j).trans he

theorem modulus_of_observation (j : ActObservation c) :
    s.localModulus g d (obsLocal j.val) = s.shiftModulus g d c ((index c).symm j) :=
  (s.obsChange_modulus g d c j).symm

theorem offset_from_residues (h : ℕ) (hh : h < s.localOrder g d)
    (n : ℕ)
    (hob : ∀ j : ZMod (count c), (n : ZMod (s.shiftModulus g d c j)) =
      SlotShift.shift (fun i : ZMod (count c) =>
        ((h+n : ℕ) : ZMod (s.shiftModulus g d c i))) j)
    (hhide : ∀ j, localUsed c j = false → (h : ZMod (s.localModulus g d j)) = 0) :
    let v : ShiftPair s g d c := (fun i => (h : SharedCoordinates.Low s.layout i.val),
      fun j => ((h+n : ℕ) : ZMod (s.shiftModulus g d c j)))
    s.offset g d c v = ((h : ℤ),-AxisParameters.slopeNumber g*h) := by
  dsimp only
  let v : ShiftPair s g d c := (fun i => (h : SharedCoordinates.Low s.layout i.val),
      fun j => ((h+n : ℕ) : ZMod (s.shiftModulus g d c j)))
  change s.offset g d c v = _
  apply s.offset_identify g d c h hh v
  intro j
  cases hJ : localUsed c j
  · exact (hhide j hJ).trans
      ((s.offset_residue g d c v j).symm.trans (s.offset_zero_hidden g d c v j hJ)).symm
  · have obs (a : ActObservation c) :
        (h : ZMod (s.localModulus g d (obsLocal a.val))) =
          s.residues g d c v (obsLocal a.val) := by
      let i := (index c).symm a
      have hm : s.shiftModulus g d c i = s.localModulus g d (obsLocal a.val) :=
        s.obsChange_modulus g d c a
      have hI : (h : ZMod (s.shiftModulus g d c i)) = v.2 i-SlotShift.shift v.2 i := by
        rw [← hob i]
        change (h : ZMod (s.shiftModulus g d c i)) = (↑(h+n):ZMod (s.shiftModulus g d c i))-(n:ℕ)
        rw [Nat.cast_add,add_sub_cancel_right]
      have hCast (p q : ℕ) (e : p = q) :
          cast (congrArg ZMod e) (h : ZMod p) = (h : ZMod q) := by
        cases e
        rfl
      rw [s.residue_observed g d c v a]
      change (h : ZMod (s.localModulus g d (obsLocal a.val))) =
        cast (congrArg ZMod hm) (v.2 i-SlotShift.shift v.2 i)
      exact (hCast _ _ hm).symm.trans (congrArg (cast (congrArg ZMod hm)) hI)
    rcases j with ⟨j,a|b⟩ | ⟨j,a,b⟩
    · change RankedAxis.selects (c j) a = true at hJ
      let pos (proof : RankedAxis.selects (c j) a = true) : ZMod (s.low (g,d,j) a) :=
        v.1 (selectedEquiv g d c ⟨(j,a),proof⟩)
      change _ = dite _ pos (fun _ => 0)
      exact (dite_eq_left (t := pos) (e := fun _ => 0) hJ).symm
    · exact obs ⟨(j,.inr b),hJ⟩
    · cases b
      · exact obs ⟨(j,.inl a),hJ⟩
      · cases hJ


theorem observationRank_val (i : Fin m) (j : Bool ⊕ RankedAxis.Marker) :
    (observationRank m (i,j)).val = 7*i.val +
      match j with | .inl a => a.toNat | .inr b => b.val+2 := by
  rcases j with a | b
  · cases a
    · change 0 + 7*i.val = 7*i.val + 0
      omega
    · change 1 + 7*i.val = 7*i.val + 1
      omega
  · change (2+b.val)+7*i.val = 7*i.val+(b.val+2)
    omega

theorem rawObservation_rank (code : Fin (5^m)) (j : ObservationKey m) :
    rawObservation code.val (observationRank m j).val ↔ observes (rawCap m code) j = true := by
  rcases j with ⟨i,a|b⟩
  · rw [observationRank_val]
    have hr : (7*i.val+a.toNat)/7 = i.val := by have := Bool.toNat_le a; omega
    have hm : (7*i.val+a.toNat)%7 = a.toNat := by have := Bool.toNat_le a; omega
    unfold rawObservation observes RankedAxis.selects
    dsimp only
    rw [hr,hm]
    cases a
    · simp [Bool.toNat,rawCap_val]
      exact Iff.of_eq (decide_eq_true_eq (p := numericalCap code.val i.val < 4)).symm
    · simp [Bool.toNat,rawCap_val,decide_eq_true_eq]
  · rw [observationRank_val]
    have hr : (7*i.val+(b.val+2))/7 = i.val := by omega
    have hm : (7*i.val+(b.val+2))%7 = b.val+2 := by omega
    unfold rawObservation observes RankedAxis.readsMarker
    dsimp only
    rw [hr,hm,rawCap_val]
    simp only [Bool.and_eq_true_iff,Bool.or_eq_true,decide_eq_true_eq]
    omega


theorem range_eq_finRange_values (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_range,List.getElem_map,List.getElem_finRange,Fin.val_cast]

private theorem sort_eq_observed (code : Fin (5^m)) :
    ((List.finRange (m*7)).filter fun i => decide (rawObservation code.val i.val)) =
      (observationSet (rawCap m code)).sort := by
  apply List.Perm.eq_of_sortedLE
  · exact ((List.sortedLT_finRange _).pairwise.filter _).sortedLT.sortedLE
  · exact ((observationSet _).sortedLT_sort).sortedLE
  refine (List.perm_ext_iff_of_nodup
    (((List.sortedLT_finRange _).pairwise.filter _).sortedLT.nodup)
    ((observationSet _).sort_nodup _)).mpr ?_
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    Finset.mem_sort,observationSet,Finset.mem_filter,Finset.mem_univ]
  simpa only [Equiv.apply_symm_apply] using rawObservation_rank code ((observationRank m).symm i)

private theorem rawObservedPrime_eq (g : Bool) (d : Fin k) (j : ObservationKey m) :
    (let v := (observationRank m j).val
     let i := v/7
     let a := v%7
     if a < 2 then AxisParameters.axisFallbackAt m
       (AxisParameters.axisFallbackCode m g i (a = 1) false)
     else primeAt k m (SlotParameters.wangCode k m g d i) (a-2)) =
       (parameters k m).prime (observationTag g d j) := by
  rcases j with ⟨i,a|b⟩
  · rw [observationRank_val]
    cases a
    · simp only [show false.toNat = 0 by rfl]
      rw [show (7*i.val+0)/7 = i.val by omega,show (7*i.val+0)%7 = 0 by omega]
      exact numericalFallback_eq g i false false
    · simp only [show true.toNat = 1 by rfl]
      rw [show (7*i.val+1)/7 = i.val by omega,show (7*i.val+1)%7 = 1 by omega]
      exact numericalFallback_eq g i true false
  · rw [observationRank_val]
    dsimp only
    rw [show (7*i.val+(b.val+2))/7 = i.val by omega,
      show (7*i.val+(b.val+2))%7 = b.val+2 by omega,if_neg (by omega)]
    rw [Nat.add_sub_cancel]
    exact numericalMarker_eq g d i b

theorem observedPrimes_eq (code : Fin (5^m)) [NeZero (count (rawCap m code))] :
    observedPrimes k m g d code =
      (parameters k m).moduliList g d (rawCap m code) := by
  let c := rawCap m code
  unfold observedPrimes moduliList
  rw [Nat.mul_comm 7 m,range_eq_finRange_values,List.filter_map,List.map_map]
  change ((List.finRange (m*7)).filter
    (fun i => decide (rawObservation code.val i.val))).map _ = _
  rw [sort_eq_observed]
  apply List.ext_getElem
  · simp only [List.length_map,Finset.length_sort,List.length_ofFn,count,c]
  · intro i hi hj
    let j : Fin (count c) := ⟨i,by simpa only [List.length_ofFn] using hj⟩
    have hfin {l : ℕ} [NeZero l] (a : Fin l) :
        (ZMod.finEquiv l).symm (a.val : ZMod l) = a := by
      cases l with
      | zero => exact Fin.elim0 a
      | succ l =>
        apply Fin.ext
        change ((a.val : ℕ) : ZMod (l+1)).val = a.val
        rw [ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt]
    have hjcast := hfin j
    simp only [List.getElem_map,List.getElem_ofFn]
    change _ = (parameters k m).shiftModulus g d c (j.val : ZMod (count c))
    let e : Fin (count c) ≃ ActObservation c :=
      (((observationSet c).orderIsoOfFin (k := count c) rfl).toEquiv.trans (observationEquiv c))
    change _ = (parameters k m).prime (observationTag g d
      (e ((ZMod.finEquiv (count c)).symm (j.val : ZMod (count c)))).val)
    rw [hjcast]
    let r := (observationSet c).orderEmbOfFin rfl j
    have hr : r = (observationSet c).sort[i]'(by
      simpa only [List.length_map] using hi) := Finset.orderEmbOfFin_apply _ _ _
    have hk : observationRank m ((observationRank m).symm r) = r :=
      (observationRank m).apply_symm_apply r
    rw [←hr,←hk]
    exact rawObservedPrime_eq g d ((observationRank m).symm r)

theorem numericalCapWeight_eq (code : Fin (5^m)) :
    numericalCapWeight m code = RankedAxis.capWeight (rawCap m code) := by
  unfold numericalCapWeight RankedAxis.capWeight
  rw [range_eq_finRange_values]
  simp only [List.finRange,List.map_ofFn,Function.comp_apply,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [RankedAxis.capRank,rawCap_val]
  rfl


theorem rowNumber_inj {x y : RankedRow k m} (h : rowNumber x = rowNumber y) : x = y := by
  apply (rowEquiv k m).injective
  apply Fin.ext
  simpa only [rowEquiv_val] using h

private def axis (m : ℕ) : (Fin m × Bool) ≃ Fin (2*m) :=
  ((Equiv.prodCongr (.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm _ _))

private theorem axis_val (i : Fin m) (a : Bool) :
    (axis m (i,a)).val = 2*i.val+a.toNat := by
  cases a
  · change 0+2*i.val = 2*i.val+0
    omega
  · change 1+2*i.val = 2*i.val+1
    omega

private theorem axis_proj (j : Fin (2*m)) :
    j.val/2 = ((axis m).symm j).1.val ∧ j.val%2 = ((axis m).symm j).2.toNat := by
  obtain ⟨⟨i,a⟩,rfl⟩ := (axis m).surjective j
  rw [Equiv.symm_apply_apply,axis_val]
  cases a <;> simp [Bool.toNat] <;> omega

private theorem chosen_eq (code : Fin (5^m)) :
    (activationModuli k m g d code).1 =
      (((List.finRange (2*m)).map (axis m).symm).filter
        fun i => RankedAxis.selects (rawCap m code i.1) i.2).map
          (fun i => (parameters k m).low (g,d,i.1) i.2) := by
  let P := (parameters k m)
  have hrow (i : Fin m) (a : Bool) :
      (decide ((a.toNat = 0 ∧ numericalCap code.val i.val < 4) ∨
        (a.toNat ≠ 0 ∧ numericalCap code.val i.val < 2))) =
        RankedAxis.selects (rawCap m code i) a := by
    cases a <;> simp [RankedAxis.selects,rawCap_val,Bool.toNat] <;> exact Bool.decide_congr Iff.rfl
  change (((List.range (2*m)).map (fun j => (j/2,j%2))).filter
    fun (i,a) => decide ((a = 0 ∧ numericalCap code.val i < 4) ∨
      (a ≠ 0 ∧ numericalCap code.val i < 2))).map
        (fun (i,a) => primeAt k m (SlotParameters.wangCode k m g d i) (5+a)) = _
  rw [range_eq_finRange_values]
  simp only [List.map_map,List.filter_map]
  have hF (j : Fin (2*m)) :
      (decide ((j.val%2 = 0 ∧ numericalCap code.val (j.val/2) < 4) ∨
        (j.val%2 ≠ 0 ∧ numericalCap code.val (j.val/2) < 2))) =
          RankedAxis.selects (rawCap m code ((axis m).symm j).1) ((axis m).symm j).2 := by
    rw [(axis_proj j).1,(axis_proj j).2]
    exact hrow _ _
  have hG (j : Fin (2*m)) : primeAt k m (SlotParameters.wangCode k m g d (j.val/2))
      (5+j.val%2) = P.low (g,d,((axis m).symm j).1) ((axis m).symm j).2 := by
    rw [(axis_proj j).1,(axis_proj j).2]
    exact numericalLow_eq _ _ _ _
  simp only [Function.comp_def,hF,hG,P]

theorem chosen_mem (code : Fin (5^m)) (p : ℕ) :
    p ∈ (activationModuli k m g d code).1 ↔
      ∃ i : Fin m × Bool, RankedAxis.selects (rawCap m code i.1) i.2 = true ∧
        (parameters k m).low (g,d,i.1) i.2 = p := by
  simp only [chosen_eq,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,⟨⟨j,rfl⟩,hi⟩,he⟩
    exact ⟨_,hi,he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,⟨⟨axis m i,(axis m).symm_apply_apply i⟩,hi⟩,he⟩

theorem observed_mem (code : Fin (5^m)) [NeZero (count (rawCap m code))] (p : ℕ) :
    p ∈ observedPrimes k m g d code ↔
      ∃ j : ActObservation (rawCap m code), (parameters k m).localModulus g d (obsLocal j.val) = p := by
  rw [observedPrimes_eq]
  unfold moduliList
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨index (rawCap m code) (i.val : ZMod (count (rawCap m code))),?_⟩
    convert hi using 1
    rw [modulus_of_observation,Equiv.symm_apply_apply]
  · rintro ⟨i,hi⟩
    let q := (index (rawCap m code)).symm i
    refine ⟨⟨q.val,ZMod.val_lt q⟩,?_⟩
    change (parameters k m).shiftModulus g d (rawCap m code) (q.val : ZMod _) = p
    rw [ZMod.natCast_zmod_val,←modulus_of_observation]
    exact hi


private def localKind : (Bool ⊕ RankedAxis.Marker) ⊕ (Bool × Bool) ≃ Fin 11 :=
  (Equiv.sumCongr
    ((Equiv.sumComm _ _).trans (((Equiv.refl _).sumCongr finTwoEquiv.symm).trans finSumFinEquiv))
    ((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv

private theorem localKind_group (a : Bool ⊕ RankedAxis.Marker) :
    (localKind (.inl a)).val = labelIndex a := by
  rcases a with (a|a) <;> try cases a <;> rfl

private theorem localKind_fallback (a b : Bool) :
    (localKind (.inr (a,b))).val = 7+(b.toNat+2*a.toNat) := by
  cases a <;> cases b <;> rfl

private def localPair (m : ℕ) : LocalPrime m ≃ Fin m × Fin 11 :=
  (Equiv.prodSumDistrib _ _ _).symm.trans ((Equiv.refl _).prodCongr localKind)

private def localPrimeCode (k m : ℕ) (g : Bool) (d i l : ℕ) : ℕ :=
  if l < 7 then primeAt k m (SlotParameters.wangCode k m g d i) l
  else let a := l-7
       AxisParameters.axisFallbackAt m (AxisParameters.axisFallbackCode m g i (2 ≤ a) (a%2 = 1))

private theorem localPrimeCode_eq (j : LocalPrime m) :
    localPrimeCode k m g d (localPair m j).1 (localPair m j).2 =
      (parameters k m).localModulus g d j := by
  rcases j with ⟨i,a|b⟩ | ⟨i,a,b⟩
  · change localPrimeCode k m g d i (localKind (.inl (.inl a))).val = (parameters k m).low (g,d,i) a
    rw [localKind_group]
    cases a
    · unfold localPrimeCode labelIndex
      rw [ite_eq_left (by decide : 5 < 7)]
      exact numericalLow_eq g d i false
    · unfold localPrimeCode labelIndex
      rw [ite_eq_left (by decide : 6 < 7)]
      exact numericalLow_eq g d i true
  · change localPrimeCode k m g d i (localKind (.inl (.inr b))).val = (parameters k m).marker (g,d,i) b
    rw [localKind_group]
    unfold localPrimeCode labelIndex
    rw [ite_eq_left (b.isLt.trans (by decide))]
    exact numericalMarker_eq g d i b
  · change localPrimeCode k m g d i (localKind (.inr (a,b))).val = (parameters k m).fallback (g,i,a,b)
    rw [localKind_fallback]
    cases a <;> cases b <;> (unfold localPrimeCode; exact numericalFallback_eq _ _ _ _)

theorem numericalLocalPrimes_mem (p : ℕ) :
    p ∈ numericalLocalPrimes k m g d ↔ ∃ j : LocalPrime m, (parameters k m).localModulus g d j = p := by
  change p ∈ (List.range m).flatMap (fun i => (List.range 11).map (localPrimeCode k m g d i)) ↔ _
  simp only [List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,l,hl,h⟩
    let x := (localPair m).symm (⟨i,hi⟩,⟨l,hl⟩)
    refine ⟨x,?_⟩
    rw [← localPrimeCode_eq g d x,(localPair m).apply_symm_apply]
    exact h
  · rintro ⟨j,rfl⟩
    exact ⟨(localPair m j).1,(localPair m j).1.isLt,
      (localPair m j).2,(localPair m j).2.isLt,localPrimeCode_eq g d j⟩

open scoped BigOperators in
theorem numericalLocalPrimes_order :
    (numericalLocalPrimes k m g d).prod = (parameters k m).localOrder g d := by
  change ((List.range m).flatMap (fun i => (List.range 11).map (localPrimeCode k m g d i))).prod = _
  rw [List.flatMap, List.prod_flatten,range_eq_finRange_values m]
  simp only [List.map_map,List.finRange,List.map_ofFn,Function.comp_apply,List.prod_ofFn]
  have h (i : Fin m) :
      ((List.range 11).map (localPrimeCode k m g d i)).prod =
        ∏ l : Fin 11, localPrimeCode k m g d i l := by
    rw [range_eq_finRange_values 11]
    simp only [List.map_map,List.finRange,List.map_ofFn,Function.comp_apply,List.prod_ofFn]
  simp only [h, ← Fintype.prod_prod_type', localOrder]
  exact Fintype.prod_equiv (localPair m).symm _ _ (by
    intro a
    rw [← localPrimeCode_eq g d ((localPair m).symm a), Equiv.apply_symm_apply])


private theorem localTag_inj : Function.Injective (localTag g d : LocalPrime m → _) := by
  rintro (⟨i,a⟩ | ⟨i,a,b⟩) (⟨j,c⟩ | ⟨j,c,e⟩) h <;> simp_all [localTag]

private theorem localModulus_inj :
    Function.Injective ((parameters k m).localModulus g d : LocalPrime m → ℕ) :=
  (parameters k m).prime_injective.comp (localTag_inj g d)

private theorem chosen_local_iff (code : Fin (5^m)) (j : LocalPrime m) :
    (parameters k m).localModulus g d j ∈ (activationModuli k m g d code).1 ↔
      ∃ i : Fin m × Bool, j = .inl (i.1,.inl i.2) ∧ RankedAxis.selects (rawCap m code i.1) i.2 = true := by
  rw [chosen_mem]
  constructor
  · rintro ⟨i,hi,he⟩
    change (parameters k m).localModulus g d (.inl (i.1,.inl i.2)) =
      (parameters k m).localModulus g d j at he
    exact ⟨i,((localModulus_inj g d) he).symm,hi⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨i,hi,rfl⟩

private theorem observed_local_iff (code : Fin (5^m)) [NeZero (count (rawCap m code))] (j : LocalPrime m) :
    (parameters k m).localModulus g d j ∈ observedPrimes k m g d code ↔
      ∃ a : ActObservation (rawCap m code), j = obsLocal a.val := by
  rw [observed_mem]
  exact exists_congr fun a => (localModulus_inj g d).eq_iff.trans eq_comm

private theorem used_iff (code : Fin (5^m)) [NeZero (count (rawCap m code))] (j : LocalPrime m) :
    localUsed (rawCap m code) j = true ↔
      (parameters k m).localModulus g d j ∈ (activationModuli k m g d code).1 ∨
      (parameters k m).localModulus g d j ∈ observedPrimes k m g d code := by
  rw [chosen_local_iff,observed_local_iff]
  rcases j with ⟨i,a|b⟩ | ⟨i,a,b⟩ <;> constructor
  · intro h
    exact Or.inl ⟨(i,a),rfl,h⟩
  · rintro (⟨⟨j,v⟩,h,he⟩ | ⟨⟨⟨j,v|w⟩,ho⟩,h⟩)
    · cases h; exact he
    · cases h
    · cases h
  · intro h
    exact Or.inr ⟨⟨(i,.inr b),h⟩,rfl⟩
  · rintro (⟨⟨j,v⟩,h,he⟩ | ⟨⟨⟨j,v|w⟩,ho⟩,h⟩)
    · cases h
    · cases h
    · cases h; exact ho
  · intro h
    cases b
    · exact Or.inr ⟨⟨(i,.inl a),h⟩,rfl⟩
    · cases h
  · rintro (⟨⟨j,v⟩,h,he⟩ | ⟨⟨⟨j,v|w⟩,ho⟩,h⟩)
    · cases h
    · cases h; exact ho
    · cases h

private theorem hidden_mem (code : Fin (5^m)) [NeZero (count (rawCap m code))] (p : ℕ) :
    p ∈ (activationModuli k m g d code).2.2.2 ↔
      ∃ j : LocalPrime m, (parameters k m).localModulus g d j = p ∧ localUsed (rawCap m code) j = false := by
  change p ∈ (numericalLocalPrimes k m g d).filter (fun p =>
    decide (p ∉ (activationModuli k m g d code).1 ∧ p ∉ observedPrimes k m g d code)) ↔ _
  rw [List.mem_filter,decide_eq_true_eq,numericalLocalPrimes_mem]
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    refine ⟨j,rfl,?_⟩
    have he := (used_iff g d code j).not.mpr (not_or_intro h.1 h.2)
    exact Bool.eq_false_iff.mpr he
  · rintro ⟨j,rfl,h⟩
    have he := (used_iff g d code j).not.mp (Bool.eq_false_iff.mp h)
    exact ⟨⟨j,rfl⟩,not_or.mp he⟩


private theorem chosen_rows (code : Fin (5^m)) (i : RankedRow k m) :
    (parameters k m).layout.lowSize i ∈ (activationModuli k m g d code).1 ↔
      i ∈ selectedRows g d (rawCap m code) := by
  rw [chosen_mem]
  constructor
  · rintro ⟨⟨j,a⟩,h,he⟩
    have hi : axisRow (g,d,j) a = i := by
      rcases i with i | ⟨u,v⟩ | u
      · exfalso
        let L := fourValueLayout 0
        have hd₁ : L.lowSize i ∣ rowModulus L i := by
          unfold rowModulus
          have hb : L.lowSize i ∣ L.lowSize i ^ 2 := by
            rw [pow_two]
            exact dvd_mul_right _ _
          exact (hb.trans
            (dvd_mul_right (L.lowSize i ^ 2) (L.firstSize i))).trans
            (dvd_mul_right _ (L.secondSize i))
        have hd₂ : rowModulus L i ∣ ∏ j, rowModulus L j :=
          Finset.dvd_prod_of_mem (rowModulus L) (Finset.mem_univ i)
        have hl : L.lowSize i ∣ order L := dvd_mul_of_dvd_right (hd₁.trans hd₂) _
        have hp := (parameters k m).coprime_arithmetic (.inl ((g,d,j),.inl a))
        change (parameters k m).low (g,d,j) a = (fourValueLayout 0).lowSize i at he
        change ((parameters k m).low (g,d,j) a).Coprime _ at hp
        rw [he] at hp
        have hone := Nat.eq_one_of_dvd_coprimes hp (dvd_refl _) hl
        exact ((parameters k m).prime_isPrime (.inl ((g,d,j),.inl a))).ne_one (he.trans hone)
      · change (parameters k m).prime (.inl ((g,d,j),.inl a)) =
          (parameters k m).prime (.inl (u,.inl v)) at he
        have hh := (parameters k m).prime_injective he
        cases hh
        rfl
      · exact False.elim (((parameters k m).prime_isPrime (.inl ((g,d,j),.inl a))).ne_one he)
    exact Finset.mem_image.mpr ⟨⟨(j,a),h⟩,Finset.mem_univ _,hi⟩
  · intro h
    obtain ⟨⟨⟨j,a⟩,hj⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(j,a),hj,rfl⟩

private theorem chosen_rows_mem (code : Fin (5^m)) (r : ℕ) :
    r ∈ (activationModuli k m g d code).1 ↔
      ∃ i ∈ selectedRows g d (rawCap m code), (parameters k m).layout.lowSize i = r := by
  constructor
  · intro h
    obtain ⟨⟨j,a⟩,_,rfl⟩ := (chosen_mem g d code r).mp h
    exact ⟨axisRow (g,d,j) a,(chosen_rows g d code _).mp h,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact (chosen_rows g d code i).mpr hi

private theorem remaining_rows_mem (code : Fin (5^m)) (r : ℕ) :
    r ∈ (activationModuli k m g d code).2.1 ↔
      ∃ i ∉ selectedRows g d (rawCap m code), (parameters k m).layout.lowSize i = r := by
  change r ∈ (((List.range (20+2*(2*k*m)+8*m)).filter fun j =>
     decide ((numericalRow k m j).1 ∉ (activationModuli k m g d code).1)).map
       fun j => (numericalRow k m j).1) ↔ _
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨j,⟨hj,hn⟩,hr⟩
    let i := (rowEquiv k m).symm ⟨j,hj⟩
    have he : rowNumber i = j := by
      rw [← rowEquiv_val]
      exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply _)
    rw [←he,numericalRow_eq] at hn hr
    exact ⟨i,(chosen_rows g d code i).not.mp hn,hr⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨rowNumber i,⟨?_,?_⟩,?_⟩
    · rw [← rowEquiv_val]
      exact (rowEquiv k m i).isLt
    · rw [numericalRow_eq]
      exact (chosen_rows g d code i).not.mpr hi
    · rw [numericalRow_eq]


private theorem same_mod_iff (p a b : ℕ) [NeZero p] :
    a % p = b % p ↔ (a : ZMod p) = (b : ZMod p) := by
  rw [← (ZMod.val_injective p).eq_iff,ZMod.val_natCast,ZMod.val_natCast]

private theorem activationCheck_iff (code : Fin (5^m)) [NeZero (count (rawCap m code))] (h n : ℕ) :
    ActivationCheck (activationModuli k m g d code) h n ↔
      (∀ i ∈ selectedRows g d (rawCap m code),
        (n : Square (parameters k m).layout i) = (h : Square (parameters k m).layout i)) ∧
      (∀ i ∉ selectedRows g d (rawCap m code),
        (n : SharedCoordinates.Low (parameters k m).layout i) = 0) ∧
      (∀ j : LocalPrime m, localUsed (rawCap m code) j = false →
        (h : ZMod ((parameters k m).localModulus g d j)) = 0) ∧
      (∀ j : ZMod (count (rawCap m code)), (n : ZMod ((parameters k m).shiftModulus g d (rawCap m code) j)) =
        SlotShift.shift (fun i => ((h+n : ℕ) :
          ZMod ((parameters k m).shiftModulus g d (rawCap m code) i))) j) := by
  let P := parameters k m
  let c := rawCap m code
  let mods := activationModuli k m g d code
  unfold ActivationCheck
  dsimp only
  change (_ ∧ _ ∧ _ ∧ (observedPrimes k m g d code).map (n % ·) =
    numericalSlotShift (inputShift (observedPrimes k m g d code) h n)) ↔ _
  rw [observedPrimes_eq, list_shift_check]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · constructor
    · intro hw i hi
      letI : NeZero ((P.layout.lowSize i)^2) := ⟨pow_ne_zero _ (P.layout.lowSize_pos i).ne'⟩
      exact (same_mod_iff _ n h).mp (hw _ ((chosen_rows_mem g d code _).mpr ⟨i,hi,rfl⟩))
    · intro hw r hr
      obtain ⟨i,hi,rfl⟩ := (chosen_rows_mem g d code r).mp hr
      letI : NeZero ((P.layout.lowSize i)^2) := ⟨pow_ne_zero _ (P.layout.lowSize_pos i).ne'⟩
      exact (same_mod_iff _ n h).mpr (hw i hi)
  · constructor
    · intro hw i hi
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr
        (hw _ ((remaining_rows_mem g d code _).mpr ⟨i,hi,rfl⟩)))
    · intro hw r hr
      obtain ⟨i,hi,rfl⟩ := (remaining_rows_mem g d code r).mp hr
      exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp (hw i hi))
  · constructor
    · intro hw j hj
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr
        (hw _ ((hidden_mem g d code _).mpr ⟨j,rfl,hj⟩)))
    · intro hw p hp
      obtain ⟨j,rfl,hj⟩ := (hidden_mem g d code p).mp hp
      exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp (hw j hj))

theorem numericalActivation_correct (code : Fin (5^m)) [NeZero (count (rawCap m code))] :
    (numericalActivation k m g d code).toFinset.image (decodePoint (parameters k m).layout) =
      (parameters k m).mask g d (rawCap m code) := by
  let P := parameters k m
  let c := rawCap m code
  let rows := selectedRows g d c
  let ψ := P.projection g d c
  let shape (h : ℕ) : Plane := ((h:ℤ),-AxisParameters.slopeNumber g*h)
  let mods := activationModuli k m g d code
  let N := order P.layout
  have hdecode (v : SharedCoordinates.Ambient P.layout) :
      v ∈ (numericalActivation k m g d code).toFinset.image (decodePoint P.layout) ↔
        ∃ h < P.localOrder g d, ∃ n < N,
          ActivationCheck mods h n ∧ decodePoint P.layout (shape h,n) = v := by
    simp only [numericalActivation,numericalOrder_eq,numericalLocalPrimes_order,Finset.mem_image,
      List.mem_toFinset,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,decide_eq_true_eq]
    aesop
  have hcoord (n : ℕ) (i : RankedRow k m) :
      CyclicShear.low (P.layout.lowSize i) ((decode P.layout n).2 i).1.1 =
      (n : SharedCoordinates.Low P.layout i) := CyclicShear.low_natCast _ _
  ext v
  rw [hdecode,P.mem_mask_cases g d c]
  constructor
  · rintro ⟨h,hh,n,_,hc,rfl⟩
    obtain ⟨hs,hr,hhid,hobs⟩ := (activationCheck_iff g d code h n).mp hc
    let z : ShiftPair P g d c := (fun i => (h : SharedCoordinates.Low P.layout i.val),
      fun j => ((h+n : ℕ) : ZMod (P.shiftModulus g d c j)))
    have hshape : P.offset g d c z = shape h := P.offset_from_residues g d c h hh n hobs hhid
    refine ⟨z,?_⟩
    unfold SlotActivationBatch
    rw [hshape]
    refine ⟨rfl,funext fun j => (P.projection_decode g d c n j).trans (hobs j),?_,?_⟩
    · intro i hi
      exact (hs i hi).trans (Int.cast_natCast h).symm
    · intro i hi
      exact (hcoord n i).trans (hr i hi)
  · rintro ⟨z,hz⟩
    let x := (P.localCRT g d).symm (P.residues g d c z)
    let h := x.val
    have hh : h < P.localOrder g d := P.offset_h_nat_bound g d c z
    have hshape : P.offset g d c z = shape h := rfl
    let n := (P.crt.symm v.2).val
    have hn : n < N := ZMod.val_lt _
    have hcast : decode P.layout n = v.2 := by
      rw [show decode P.layout n = P.crt (n : ZMod N) from (map_natCast P.crt n).symm]
      change P.crt ((P.crt.symm v.2).val : ZMod N) = v.2
      rw [ZMod.natCast_zmod_val,RingEquiv.apply_symm_apply]
    unfold SlotActivationBatch at hz
    rw [hshape] at hz
    refine ⟨h,hh,n,hn,(activationCheck_iff g d code h n).mpr ⟨?_,?_,?_,?_⟩,Prod.ext hz.1.symm hcast⟩
    · intro i hi
      change ((decode P.layout n).2 i).1.1 = _
      rw [hcast]
      exact (hz.2.2.1 i hi).trans (Int.cast_natCast h)
    · intro i hi
      rw [← hcoord n i,hcast]
      exact hz.2.2.2 i hi
    · intro j hj
      have he := P.offset_zero_hidden g d c z j hj
      rw [hshape] at he
      exact (Int.cast_natCast h).symm.trans he
    · have hv (j : ZMod (count c)) : (n : ZMod (P.shiftModulus g d c j)) = SlotShift.shift z.2 j := by
        rw [← P.projection_decode g d c n j,hcast,hz.2.1]
      have he : (fun j : ZMod (count c) => ((h+n : ℕ) : ZMod (P.shiftModulus g d c j))) = z.2 := by
        funext j
        have hs := P.offset_observed g d c z j
        rw [hshape] at hs
        rw [Nat.cast_add,hv j,← Int.cast_natCast]
        change ((shape h).1 : ZMod (P.shiftModulus g d c j)) + SlotShift.shift z.2 j = z.2 j
        rw [hs,sub_add_cancel]
      rw [he]
      exact hv


end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
