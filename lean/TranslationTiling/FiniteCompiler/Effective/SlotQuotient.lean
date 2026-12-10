import TranslationTiling.FiniteCompiler.Effective.QuotientCompilerDeck
import TranslationTiling.FiniteCompiler.Effective.SlotNumericalDeck

namespace TranslationTiling.FiniteCompiler.Packed.SlotParameters

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates
open scoped Classical BigOperators
open FiniteCompiler.SlotWords
noncomputable section
set_option maxHeartbeats 1500000

variable {k m : ℕ} (s : SlotParameters k m) (hs : s.prime = rankedSlotPrime k m)
local notation "N" => order s.layout
local notation "M" => reducedOrder (order s.layout)
local notation "hQ" => reducedOrder_dvd (order s.layout) (discardedOrder_dvd_layout s.layout)
local instance : NeZero N := ⟨s.positive_order.ne'⟩
local instance : NeZero M := ⟨by
  have h := reducedOrder_factor (discardedOrder_dvd_layout s.layout)
  exact fun hz => s.positive_order.ne' (by rw [h,hz,zero_mul])⟩

theorem tailSeedTests_zero_index {xs : GuardedAssignments} (hxs : xs ∈ tailSeedTests 0)
    {p : ℕ × ℕ} (hp : p ∈ xs) : p.1 < 20 := by
  obtain ⟨⟨t,i,v⟩,ht,rfl⟩ := List.mem_map.mp hxs
  simp only [seedTestTemplates,List.mem_flatMap,List.mem_append,List.mem_map] at ht
  obtain ⟨⟨a,b⟩,_,⟨u,_,he⟩ | ⟨u,_,he⟩⟩ := ht
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    all_goals
      have ha : a.val < 2 := a.isLt
      have hb : b.val < 9 := b.isLt
      have hat : a.val = t := congrArg Prod.fst he
      have hbi := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) he
      dsimp only at hbi ⊢
      omega

include hs

private theorem rowDivisors {j : ℕ} (hj : j < 20+2*k*m+4*m) :
    (numericalSlotRow k m j).1^2 ∣ M ∧ (numericalSlotRow k m j).2.1 ∣ M ∧
      (numericalSlotRow k m j).2.2 ∣ M := by
  let i := (slotRowEquiv k m).symm ⟨j,hj⟩
  have he : slotRowNumber i = j := by
    rw [← slotRowEquiv_val]
    exact congrArg Fin.val ((slotRowEquiv k m).apply_symm_apply ⟨j,hj⟩)
  rw [← he,numericalSlotRow_eq s hs]
  have hd := rowModulus_dvd_reduced s.layout i
  unfold rowModulus at hd
  exact ⟨(dvd_mul_right ..).trans ((dvd_mul_right ..).trans hd),
    (dvd_mul_left ..).trans ((dvd_mul_right ..).trans hd),(dvd_mul_left ..).trans hd⟩

private theorem lowDivisor {j : ℕ} (hj : j < 20+2*k*m+4*m) :
    (numericalSlotRow k m j).1 ∣ M :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (rowDivisors s hs hj).1

private theorem markerDivisor (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 3) :
    numericalMarker k m (wangCode k m g d i) j ∣ M := by
  rw [numericalMarker_eq s hs]
  let row : SlotRow k m := wangRow (g,d,i)
  have hd : s.marker (g,d,i) j ∣ s.layout.secondSize row :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  exact hd.trans ((dvd_mul_left ..).trans (rowModulus_dvd_reduced s.layout row))

private theorem fallbackDivisor (g : Bool) (i : Fin m) (b : Bool) :
    numericalFallback k m (fallbackCode m g i b) ∣ M := by
  rw [numericalFallback_eq s hs]
  exact (dvd_mul_left ..).trans (rowModulus_dvd_reduced s.layout (.inr (.inr (g,i,b))))

private theorem lowsDivisors (r : ℕ) (hr : r ∈ numericalSlotLows k m) : r ∣ M := by
  obtain ⟨i,rfl⟩ := (numericalSlotLows_mem s hs r).mp hr
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans (rowModulus_dvd_reduced s.layout i)))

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
    exact (rowDivisors s hs (by omega : 20+wangCode k m g d i < 20+2*k*m+4*m)).1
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
    (hx : ∀ p ∈ xs, p.1 < 20 ∨ ∃ (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 3),
      p = (20+wangCode k m g d i,j.val)) :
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
      · simp only [numericalCycleRead,show ¬ (20 ≤ p.1 ∧ p.1 < 20+2*k*m) by omega,ite_false,ite_true,hp]
        exact ⟨hlow,(rowDivisors s hs (by omega : p.1 < 20+2*k*m+4*m)).2⟩
      · have hl := wangCode_lt g d j
        simp only [hp,numericalCycleRead,show 20 ≤ 20+wangCode k m g d j ∧
          20+wangCode k m g d j < 20+2*k*m by omega,Nat.add_sub_cancel_left]
        exact ⟨hlow,one_dvd _,markerDivisor s hs g d j v⟩
    · exact ⟨hlow,one_dvd _,one_dvd _⟩

omit hs in
private theorem guardRead_valid (p : RawMask) (w : ℕ) (x : ℕ × ℕ)
    (hx : x ∈ expandSlotMask k m w p) :
    x.1 < 20 ∨ ∃ (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 3),
      x = (20+wangCode k m g d i,j.val) := by
  simp only [expandSlotMask,List.mem_append,indexedLabels,List.mem_filterMap,List.mem_range,
    List.mem_flatMap] at hx
  rcases hx with ⟨i,hi,he⟩ | ⟨g,_,d,hd,i,hi,he⟩
  · left
    have he' : ∃ a, p[i]?.getD none = some a ∧ (i,a) = x := by simpa using he
    obtain ⟨a,_,rfl⟩ := he'
    exact hi.trans (by decide)
  · right
    let c : ℕ := if g then 18 else 19
    change ((p.getD c none).bind _).map (20+wangCode k m g d i,·) = some x at he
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
    have h := (rowDivisors s hs (by omega : i < 20+2*k*m+4*m)).2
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
    exact cycleFull s hs xs (fun p hp => Or.inl (tailSeedTests_zero_index hxs hp)) _ hF'
  · obtain ⟨p,_,hF'⟩ := List.mem_flatMap.mp hg
    exact cycleFull s hs (expandSlotMask k m w p) (fun x => guardRead_valid p w x) _ hF'

theorem quotientReady (T : LeanWang.TileSet) (w : ℕ) :
    QuotientReady N s.period (numericalKernel N s.period :: numericalSlotTests T N k m w) := by
  have he : N = arithmeticOrder * ∏ i : AddedRow k m, rowModulus s.layout (.inr i) := by
    rw [s.order_split,fourValueLayout_order]
  have hc : Nat.Coprime M discardedOrder := by
    rw [he,reducedOrder_arithmetic_mul]
    apply Nat.Coprime.mul_left smallArithmeticOrder_coprime
    have h := arithmetic_coprime s
    change Nat.Coprime arithmeticOrder _ at h
    rw [arithmeticOrder_factor] at h
    exact (h.coprime_dvd_left (dvd_mul_left ..)).symm
  have hd : smallArithmeticOrder ∣ M := by rw [he,reducedOrder_arithmetic_mul]; exact dvd_mul_right ..
  have hs' (r : ℕ) (hr : r ∈ extraLows k m) : r ∣ M := by
    obtain ⟨i,rfl⟩ := (extraLows_mem s hs r).mp hr
    exact (lowsDivisors s hs _) ((numericalSlotLows_mem s hs _).mpr ⟨.inr i,rfl⟩)
  let : DecidableEq (SharedCoordinates.Ambient s.layout) := fun a b => Classical.propDecidable (a = b)
  have hK : (numericalKernel N s.period).toFinset.image (decodePoint s.layout) = productKernel s.layout := s.numericalKernel_decodes
  have hrows (r : ℕ) : r ∈ guardedModuli arithmeticRows ++ extraLows k m ↔
      ∃ i, s.layout.lowSize i = r := by
    rw [List.mem_append,extraLows_mem s hs]
    have h0 : r ∈ guardedModuli arithmeticRows ↔
        ∃ i : FourValueRow 0, s.layout.lowSize (.inl i) = r := by
      simp only [guardedModuli,List.mem_map,List.mem_range]
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨⟨j,by simpa [fourValueRows_length] using hj⟩,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨i,by simpa [fourValueRows_length] using i.isLt,rfl⟩
    rw [h0]
    constructor
    · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
      · exact ⟨.inl i,hi⟩
      · exact ⟨.inr i,hi⟩
    · rintro ⟨i,hi⟩
      cases i with
      | inl i => exact Or.inl ⟨i,hi⟩
      | inr i => exact Or.inr ⟨i,hi⟩
  have hb : arithmeticOrder ∣ N := by rw [he]; exact dvd_mul_right ..
  simpa only [numericalSlotTests,numericalArithmeticMasks,List.append_assoc,List.cons_append,
    show order (fourValueLayout 0) = arithmeticOrder from fourValueLayout_order 0] using
    quotientReady_of_tests s.positive_order s.period_pos (discardedOrder_dvd_layout s.layout)
      hc (period_dvd_reduced s.layout) hb hd
      (extraLows k m) hs' (lowKernel_of_rows s.layout hrows s.period_pos s.period_dvd hK s.crt
        (fun n => map_natCast s.crt n)) _ (testsFull s hs T w)

end
end TranslationTiling.FiniteCompiler.Packed.SlotParameters
