import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticQuotient
import TranslationTiling.FiniteCompiler.Effective.QuotientCompilerDeck
import TranslationTiling.FiniteCompiler.Effective.CommonSlotNumericalDeck

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates Packed
open scoped Classical BigOperators
open FiniteCompiler.SlotWords
open PairSmall (Code pEquiv qEquiv)
noncomputable section
set_option maxHeartbeats 1500000

variable {k m : ℕ} (s : SlotParameters k m) (hs : s.prime = rankedSlotPrime k m)
local notation "N" => order s.layout
local notation "M" => seedQuotientOrder (order s.layout)
local notation "hQ" => seedQuotientOrder_dvd s.layout
local instance : NeZero N := ⟨s.positive_order.ne'⟩
local instance : NeZero M := ⟨by
  have h := seedQuotientOrder_factor s.layout
  exact fun hz => s.positive_order.ne' (by rw [h,hz,zero_mul])⟩

include hs

private theorem rowDivisors {j : ℕ} (hj : j < 18+2*k*m+4*m) :
    (numericalSlotRow k m j).1^2 ∣ M ∧ (numericalSlotRow k m j).2.1 ∣ M ∧
      (numericalSlotRow k m j).2.2 ∣ M := by
  let i := (slotRowEquiv k m).symm ⟨j,hj⟩
  have he : slotRowNumber i = j := by
    rw [← slotRowEquiv_val]
    exact congrArg Fin.val ((slotRowEquiv k m).apply_symm_apply ⟨j,hj⟩)
  rw [← he,numericalSlotRow_eq s hs]
  have hd := rowModulus_dvd_seedQuotient s.layout i
  unfold rowModulus at hd
  exact ⟨(dvd_mul_right ..).trans ((dvd_mul_right ..).trans hd),
    (dvd_mul_left ..).trans ((dvd_mul_right ..).trans hd),(dvd_mul_left ..).trans hd⟩

private theorem lowDivisor {j : ℕ} (hj : j < 18+2*k*m+4*m) :
    (numericalSlotRow k m j).1 ∣ M :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (rowDivisors s hs hj).1

private theorem markerDivisor (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 3) :
    numericalMarker k m (wangCode k m g d i) j ∣ M := by
  rw [numericalMarker_eq s hs]
  let row : SlotRow k m := wangRow (g,d,i)
  have hd : s.marker (g,d,i) j ∣ s.layout.secondSize row :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  exact hd.trans ((dvd_mul_left ..).trans (rowModulus_dvd_seedQuotient s.layout row))

private theorem fallbackDivisor (g : Bool) (i : Fin m) (b : Bool) :
    numericalFallback k m (fallbackCode m g i b) ∣ M := by
  rw [numericalFallback_eq s hs]
  exact (dvd_mul_left ..).trans (rowModulus_dvd_seedQuotient s.layout (.inr (.inr (g,i,b))))

private theorem lowsDivisors (r : ℕ) (hr : r ∈ numericalSlotLows k m) : r ∣ M := by
  obtain ⟨i,rfl⟩ := (numericalSlotLows_mem s hs r).mp hr
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans (rowModulus_dvd_seedQuotient s.layout i)))

private theorem invarianceFull {a b : ℕ} (ha : a ∣ M) (hb : b ∣ M) (p : Plane) (t : Option ℕ) :
    FullFibres hQ (numericalSlotInvariance N k m a b p t) := by
  apply fullFibres_invarianceCodes hQ (lowsDivisors s hs) ha hb
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact lowDivisor s hs (List.mem_range.mp hj)

private theorem localFull {p g : ℕ} (hp : p ∣ M) (J : List ℕ) :
    ∀ F ∈ numericalLocalMasks N k m p g J, FullFibres hQ F := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · exact invarianceFull s hs (one_dvd M) hp _ _
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hF
    exact invarianceFull s hs (one_dvd M) hp _ _

private theorem activationFull (g : Bool) (d : Fin k) (xs : List ℕ)
    (hx : ∀ i ∈ xs, i < m) :
    FullFibres hQ (numericalSlotActivation (numberedSlotBatch N k m g d xs)) := by
  unfold numericalSlotActivation
  apply fullFibres_flatMap
  intro low _
  apply fullFibres_flatMap
  intro output _
  unfold numericalBatchPoints
  apply fullFibres_filter hQ
  intro x y he
  apply congruences_congr _ he
  intro c hc
  simp only [numericalSlotRecord,numberedSlotBatch,List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have hl : wangCode k m g d i < 2*k*m := wangCode_lt g d ⟨i,hx i hi⟩
    exact (rowDivisors s hs (by omega : 18+wangCode k m g d i < 18+2*k*m+4*m)).1
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact lowDivisor s hs (List.mem_range.mp (List.mem_filter.mp hj).1)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hj' : j < (numberedObservations k m g d xs).length := List.mem_range.mp hj
    rw [List.getD_eq_getElem _ _ hj']
    have helem := List.getElem_mem (l := numberedObservations k m g d xs) hj'
    obtain ⟨a,ha,helem'⟩ := List.mem_map.mp helem
    rw [← helem']
    dsimp only
    have ha' : a/4 < xs.length := by have := List.mem_range.mp ha; omega
    let i : Fin m := ⟨xs.getD (a/4) 0,hx _ (getD_mem_of_lt _ _ _ ha')⟩
    split
    · exact fallbackDivisor s hs g i false
    · exact markerDivisor s hs g d i ⟨a%4-1,by omega⟩

private theorem cycleFull (xs : GuardedAssignments)
    (hx : ∀ p ∈ xs, p.1 < 18 ∨ ∃ (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 3),
      p = (18+wangCode k m g d i,j.val)) :
    ∀ F ∈ numericalSlotCycle N k m xs, FullFibres hQ F := by
  intro F hF
  unfold numericalSlotCycle at hF
  split at hF
  · simp at hF
  · obtain rfl := List.mem_singleton.mp hF
    apply fullFibres_cycleCodes hQ
    intro row hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    have hlow := lowDivisor s hs (List.mem_range.mp hi)
    dsimp only
    split
    · let p := xs.getD (((xs.map Prod.fst).idxOf i+xs.length-1)%xs.length) (0,0)
      have hpx : p ∈ xs := getD_mem_of_lt _ _ _ (Nat.mod_lt _ (by omega))
      change (numericalSlotRow k m i).1 ∣ M ∧
        (numericalCycleRead k m p.1 p.2).1 ∣ M ∧
        (numericalCycleRead k m p.1 p.2).2 ∣ M
      rcases hx p hpx with hp | ⟨g,d,j,v,hp⟩
      · simp only [numericalCycleRead,show ¬ (18 ≤ p.1 ∧ p.1 < 18+2*k*m) by omega,ite_false,ite_true,hp]
        let i : ArithmeticMarkers.CommonEight.Row := ⟨p.1,hp⟩
        have hd := ArithmeticMarkers.CommonEight.numberedRead_dvd p.1 p.2 hp
        let ix := (ArithmeticMarkers.CommonEight.storage i).val
        have hix : ix < 18 := (ArithmeticMarkers.CommonEight.storage i).isLt
        have hv := (rowDivisors s hs (by omega : ix < 18+2*k*m+4*m)).2
        simp only [numericalSlotRow,hix,ite_true] at hv
        exact ⟨hlow,hd.1.trans hv.1,hd.2.trans hv.2⟩
      · have hl := wangCode_lt g d j
        simp only [hp,numericalCycleRead,show 18 ≤ 18+wangCode k m g d j ∧
          18+wangCode k m g d j < 18+2*k*m by omega,Nat.add_sub_cancel_left]
        exact ⟨hlow,one_dvd _,markerDivisor s hs g d j v⟩
    · exact ⟨hlow,one_dvd _,one_dvd _⟩

omit hs in
private theorem guardRead_valid (p : RawMask) (w : ℕ) (x : ℕ × ℕ)
    (hx : x ∈ expandSlotMask k m w p) :
    x.1 < 18 ∨ ∃ (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 3),
      x = (18+wangCode k m g d i,j.val) := by
  simp only [expandSlotMask,List.mem_append,indexedLabels,List.mem_filterMap,List.mem_range,
    List.mem_flatMap] at hx
  rcases hx with ⟨i,hi,he⟩ | ⟨g,_,d,hd,i,hi,he⟩
  · left
    have he' : ∃ a, p[i]?.getD none = some a ∧ (i,a) = x := by simpa using he
    obtain ⟨a,_,rfl⟩ := he'
    exact hi.trans (by decide)
  · right
    let c : ℕ := if g then 17 else 16
    change ((p.getD c none).bind _).map (18+wangCode k m g d i,·) = some x at he
    cases hz : p.getD c none with
    | none => simp only [hz,Option.bind_none,Option.map_none,reduceCtorEq] at he
    | some a =>
      let v := numericalWordDigit m w (a / slotRadix m w ^ d % slotRadix m w) i
      have hv : v < 4 := SlotWords.numericalWordDigit_lt m w _ i
      by_cases h : v = 0
      · simp only [hz,Option.bind_some,show (numericalWordDigit m w
          (a / slotRadix m w ^ d % slotRadix m w) i) = 0 from h,ite_true,
          Option.map_none,reduceCtorEq] at he
      · refine ⟨g,⟨d,hd⟩,⟨i,hi⟩,⟨v-1,by omega⟩,?_⟩
        have h' : numericalWordDigit m w (a / slotRadix m w ^ d % slotRadix m w) i ≠ 0 := h
        exact (Option.some.inj (by simpa only [hz,Option.bind_some,h',ite_false,Option.map_some] using he)).symm

private theorem testsFull (T : LeanWang.TileSet) (w : ℕ) :
    ∀ F ∈ numericalAnchorMasks N k m ++ numericalMarkerMasks N k m ++
      numericalFallbackMasks N k m ++ numericalSlotActivationMasks N k m w ++
      numericalSeedMasks N k m ++ numericalGuardMasks T N k m w, FullFibres hQ F := by
  intro F hF
  simp only [List.mem_append] at hF
  rcases hF with ((((ha | hm) | hf) | hv) | hs') | hg
  · simp only [numericalAnchorMasks,List.mem_flatMap,List.mem_map,List.mem_range] at ha
    obtain ⟨i,hi,j,_,rfl⟩ := ha
    have h := (rowDivisors s hs (by omega : i < 18+2*k*m+4*m)).2
    exact invarianceFull s hs h.1 h.2 _ _
  · simp only [numericalMarkerMasks,List.mem_flatMap,List.mem_range] at hm
    obtain ⟨g,_,d,hd,i,hi,j,hj,hm⟩ := hm
    exact localFull s hs (markerDivisor s hs g ⟨d,hd⟩ ⟨i,hi⟩ ⟨j,hj⟩) _ _ hm
  · simp only [numericalFallbackMasks,List.mem_flatMap,List.mem_range] at hf
    obtain ⟨g,_,i,hi,hf⟩ := hf
    exact localFull s hs (fallbackDivisor s hs g ⟨i,hi⟩ false) _ _ hf
  · simp only [numericalSlotActivationMasks,List.mem_flatMap,List.mem_range,List.mem_map] at hv
    obtain ⟨g,_,d,hd,xs,hx,rfl⟩ := hv
    exact activationFull s hs g ⟨d,hd⟩ xs (fun i hi => List.mem_range.mp
      (((selectedPositions_mem _ _ _).mp hx).1.subset hi))
  · obtain ⟨xs,hxs,hF'⟩ := List.mem_flatMap.mp hs'
    exact cycleFull s hs xs (fun p hp => Or.inl (verticalSeedTests_index hxs hp)) _ hF'
  · obtain ⟨p,_,hF'⟩ := List.mem_flatMap.mp hg
    exact cycleFull s hs (expandSlotMask k m w p) (fun x => guardRead_valid p w x) _ hF'

theorem quotientReady (T : LeanWang.TileSet) (w : ℕ) :
    let L := numericalKernel N s.period :: numericalSlotTests T N k m w
    SeedQuotientReady N s.period L := by
  have he : N = order ArithmeticMarkers.CommonEight.layout * ∏ i : AddedRow k m, rowModulus s.layout (.inr i) :=
    s.order_split
  have hfactor : M = ArithmeticMarkers.CommonEight.quotientOrder * ∏ i : AddedRow k m, rowModulus s.layout (.inr i) := by
    have hb : order ArithmeticMarkers.CommonEight.layout = ArithmeticMarkers.CommonEight.quotientOrder * (35*discardedOrder) :=
      ArithmeticMarkers.CommonEight.order_eq.trans ArithmeticMarkers.CommonEight.quotient_factor
    unfold seedQuotientOrder
    rw [he,hb,mul_right_comm ArithmeticMarkers.CommonEight.quotientOrder (35*discardedOrder)]
    exact Nat.mul_div_cancel _ (by decide)
  have hd : ArithmeticMarkers.CommonEight.quotientOrder ∣ M := by rw [hfactor]; exact dvd_mul_right ..
  have hs' (r : ℕ) (hr : r ∈ extraLows k m) : r ∣ M := by
    obtain ⟨i,rfl⟩ := (extraLows_mem s hs r).mp hr
    exact (lowsDivisors s hs _) ((numericalSlotLows_mem s hs _).mpr ⟨.inr i,rfl⟩)
  refine ⟨seedQuotientOrder_factor s.layout,period_dvd_seedQuotient s.layout,?_⟩
  intro F hF
  rcases List.mem_cons.mp hF with rfl|hF
  · exact fullFibres_numericalKernel _ s.period_pos (period_dvd_seedQuotient s.layout)
  · unfold numericalSlotTests at hF
    simp only [List.append_assoc] at hF
    rcases List.mem_append.mp hF with hA|hF
    · obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hA
      exact fullFibres_arithmeticLiftWith hQ ArithmeticMarkers.CommonEight.quotientOrder_dvd hd hs'
        (ArithmeticMarkers.CommonEight.baseline_full G hG)
    · exact testsFull s hs T w F (by simpa only [List.append_assoc] using hF)

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
