import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalRows
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalInvariance
import TranslationTiling.FiniteCompiler.Effective.RankedAxisFrame
import TranslationTiling.FiniteCompiler.Effective.RankedAxisDependence
import TranslationTiling.FiniteCompiler.Effective.AxisSlotNumericalLocalMasks

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler Compiler.Effective FiniteCompiler.Effective
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] Primrec PrimrecPred
attribute [local irreducible] primeAt slotSearchCap slotPrimeAt AxisParameters.axisFallbackAt
  numericalOrder numericalRow

/-- Low residues of the zero vector or the generator at one chosen row. -/
def numericalLowTargets (k m : ℕ) (target : Option ℕ) : CongruenceList :=
  (List.range (20+2*(2*k*m)+8*m)).map fun i =>
    let r := (numericalRow k m i).1
    (r,if target = some i then 1 % r else 0)

theorem numericalLowTargets_primrec :
    Primrec (fun z : ℕ × ℕ × Option ℕ => numericalLowTargets z.1 z.2.1 z.2.2) := by
  unfold numericalLowTargets
  apply mapList (by fun_prop)
  have h : Primrec (fun z : (ℕ × ℕ × Option ℕ) × ℕ => (z.1.1,z.1.2.1,z.2)) := by fun_prop
  have hl := Primrec.fst.comp (numericalRow_primrec.comp h)
  fun_prop

/-- A numerical dependence test reads a useful pair and shifts either
along its line or by one generator in the base. -/
def numericalInvariance (N k m a b : ℕ) (h : Plane) (target : Option ℕ) : CyclicTile :=
  invarianceCodes N (numericalLows k m) a b h (numericalLowTargets k m target)

private abbrev NumericalInvarianceArgs := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × Plane × Option ℕ

theorem numericalInvariance_primrec :
    Primrec (fun z : (ℕ × ℕ × ℕ) × (ℕ × ℕ) × Plane × Option ℕ =>
      numericalInvariance z.1.1 z.1.2.1 z.1.2.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2) := by
  have hl := numericalLows_primrec.comp (show Primrec (fun z : NumericalInvarianceArgs => z.1.2) by fun_prop)
  have hc := numericalLowTargets_primrec.comp
    (show Primrec (fun z : NumericalInvarianceArgs => (z.1.2.1,z.1.2.2,z.2.2.2)) by fun_prop)
  have h : Primrec (fun z : NumericalInvarianceArgs =>
      ((z.1.1,numericalLows z.1.2.1 z.1.2.2),z.2.1,z.2.2.1,
        numericalLowTargets z.1.2.1 z.1.2.2 z.2.2.2)) := by fun_prop
  exact invarianceCodes_primrec.comp h

/-- The arithmetic rows are independent of each added low coordinate. -/
def numericalAnchorMasks (N k m : ℕ) : List CyclicTile :=
  (List.range 20).flatMap fun i =>
    let row := numericalRow k m i
    (((List.range (20+2*(2*k*m)+8*m)).filter fun j => decide (20 ≤ j)).map fun j =>
      numericalInvariance N k m row.2.1 row.2.2 0 (some j))

private abbrev AnchorIndex := ((ℕ × ℕ × ℕ) × ℕ) × ℕ

theorem numericalAnchorMasks_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => numericalAnchorMasks z.1 z.2.1 z.2.2) := by
  unfold numericalAnchorMasks
  apply flatMapList (Primrec.const (List.range 20))
  have hr : Primrec (fun z : (ℕ × ℕ × ℕ) × ℕ => List.range (20+2*(2*z.1.2.1*z.1.2.2)+8*z.1.2.2)) := by
    fun_prop
  have hg : PrimrecPred (fun z : AnchorIndex => 20 ≤ z.2) := by fun_prop
  apply mapList (filterList (p := fun _ j => 20 ≤ j) hr hg)
  have hp : Primrec (fun z : AnchorIndex => (z.1.1.2.1,z.1.1.2.2,z.1.2)) := by fun_prop
  have hl := numericalRow_primrec.comp hp
  apply numericalInvariance_primrec.comp (g := fun z : AnchorIndex =>
    (z.1.1,(numericalRow z.1.1.2.1 z.1.1.2.2 z.1.2).2,0,some z.2))
  fun_prop

/-- The useful prime is constant along a line and independent of the
low coordinates outside the selected rows. -/
def numericalLocalMasks (N k m p slope : ℕ) (excluded : List ℕ) : List CyclicTile :=
  numericalInvariance N k m 1 p (1,-(slope : ℤ)) none ::
    (((List.range (20+2*(2*k*m)+8*m)).filter fun j => decide (j ∉ excluded)).map fun j =>
      numericalInvariance N k m 1 p 0 (some j))

private abbrev LocalMaskInput := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ

theorem numericalLocalMasks_primrec : Primrec (fun z : LocalMaskInput =>
    numericalLocalMasks z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  unfold numericalLocalMasks
  apply consList
  · apply numericalInvariance_primrec.comp (g := fun z : LocalMaskInput =>
      ((z.1,z.2.1,z.2.2.1),(1,z.2.2.2.1),(1,-(z.2.2.2.2.1 : ℤ)),none))
    fun_prop
  · have hd : Primrec (fun z : LocalMaskInput => (z.2.1,z.2.2.1)) := by fun_prop
    have hc : Primrec (fun z : ℕ × ℕ => List.range (20+2*(2*z.1*z.2)+8*z.2)) := by fun_prop
    have hr := hc.comp hd
    have ht : PrimrecPred (fun z : LocalMaskInput × ℕ => z.2 ∉ z.1.2.2.2.2.2) := by fun_prop
    have hf := filterList (p := fun z j => j ∉ z.2.2.2.2.2) hr ht
    let args (z : LocalMaskInput × ℕ) :
        (ℕ × ℕ × ℕ) × (ℕ × ℕ) × Plane × Option ℕ :=
      ((z.1.1,z.1.2.1,z.1.2.2.1),(1,z.1.2.2.2.1),0,some z.2)
    have hargs : Primrec args := by unfold args; fun_prop
    have hmask := numericalInvariance_primrec.comp hargs
    exact mapList hf hmask



private def numericalSlope (g : Bool) : ℕ := if g then 0 else 2

private abbrev MarkIndex := ((((ℕ × ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ

private def markerArgs (z : MarkIndex) : LocalMaskInput :=
  let N := z.1.1.1.1.1
  let k := z.1.1.1.1.2.1
  let m := z.1.1.1.1.2.2
  let g := z.1.1.1.2
  let a := SlotParameters.wangCode k m g z.1.1.2 z.1.2
  (N,k,m,primeAt k m a z.2,numericalSlope g,if z.2 < 2 then [20+2*a] else [20+2*a,21+2*a])

private def localMasksOf (a : LocalMaskInput) : List CyclicTile :=
  numericalLocalMasks a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2

def numericalMarkerAt (z : MarkIndex) : List CyclicTile :=
  localMasksOf (markerArgs z)

def numericalMarkerMasks (N k m : ℕ) : List CyclicTile :=
  [false,true].flatMap fun g =>
    (List.range k).flatMap fun d =>
      (List.range m).flatMap fun i =>
        (List.range 5).flatMap fun j => numericalMarkerAt (((((N,k,m),g),d),i),j)

def numericalFallbackMasks (N k m : ℕ) : List CyclicTile :=
  [false,true].flatMap fun g =>
    (List.range m).flatMap fun i =>
      [false,true].flatMap fun a =>
        let p := AxisParameters.axisFallbackAt m (AxisParameters.axisFallbackCode m g i a false)
        let rows := (List.range k).map fun d => 20+2*SlotParameters.wangCode k m g d i+a.toNat
        numericalLocalMasks N k m p (numericalSlope g) rows

@[fun_prop] private theorem numericalSlope_primrec : Primrec numericalSlope := Primrec.dom_bool _
@[fun_prop] private theorem numericalBool_primrec : Primrec Bool.toNat := Primrec.dom_bool _
attribute [local fun_prop] numericalLocalMasks_primrec AxisParameters.wangCode_primrec
attribute [local irreducible] numericalLocalMasks

private theorem markerArgs_primrec : Primrec markerArgs := by
  let N (z : MarkIndex) := z.1.1.1.1.1
  let k (z : MarkIndex) := z.1.1.1.1.2.1
  let m (z : MarkIndex) := z.1.1.1.1.2.2
  let g (z : MarkIndex) := z.1.1.1.2
  let a (z : MarkIndex) := SlotParameters.wangCode (k z) (m z) (g z) z.1.1.2 z.1.2
  let p (z : MarkIndex) := primeAt (k z) (m z) (a z) z.2
  let rows (z : MarkIndex) := if z.2 < 2 then [20+2*a z] else [20+2*a z,21+2*a z]
  have hN : Primrec N := by unfold N; fun_prop
  have hk : Primrec k := by unfold k; fun_prop
  have hm : Primrec m := by unfold m; fun_prop
  have hg : Primrec g := by unfold g; fun_prop
  have hd : Primrec (fun z : MarkIndex => z.1.1.2) := by fun_prop
  have hi : Primrec (fun z : MarkIndex => z.1.2) := by fun_prop
  have hj : Primrec (fun z : MarkIndex => z.2) := Primrec.snd
  have ha : Primrec a := AxisParameters.wangCode_primrec.comp (hk.pair (hm.pair (hg.pair (hd.pair hi))))
  have hp : Primrec p := primeAt_primrec.comp (hk.pair (hm.pair (ha.pair hj)))
  have hs : Primrec (fun z : MarkIndex => numericalSlope (g z)) := numericalSlope_primrec.comp hg
  have hlt : PrimrecPred (fun z : MarkIndex => z.2 < 2) := Primrec.nat_lt.comp hj (Primrec.const 2)
  have twice := Primrec.nat_mul.comp (Primrec.const 2) ha
  have hfirst := Primrec.nat_add.comp (Primrec.const 20) twice
  have hsecond := Primrec.nat_add.comp (Primrec.const 21) twice
  have hrows : Primrec rows := Primrec.ite hlt (consList hfirst (Primrec.const []))
    (consList hfirst (consList hsecond (Primrec.const [])))
  have harg := hN.pair (hk.pair (hm.pair (hp.pair (hs.pair hrows))))
  have he (z : MarkIndex) : (N z,k z,m z,p z,numericalSlope (g z),rows z) = markerArgs z := rfl
  exact @Primrec.of_eq MarkIndex LocalMaskInput _ _
    (fun z => (N z,k z,m z,p z,numericalSlope (g z),rows z)) markerArgs harg he

private theorem numericalMarkerAt_primrec : Primrec numericalMarkerAt :=
  (show Primrec localMasksOf from numericalLocalMasks_primrec).comp markerArgs_primrec

attribute [local irreducible] numericalMarkerAt

@[fun_prop] theorem numericalMarkerMasks_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => numericalMarkerMasks z.1 z.2.1 z.2.2) := by
  unfold numericalMarkerMasks
  refine flatMapList (Primrec.const [false,true]) ?_
  refine flatMapList (Primrec.list_range.comp (show Primrec (fun z : (ℕ × ℕ × ℕ) × Bool => z.1.2.1) by fun_prop)) ?_
  refine flatMapList (Primrec.list_range.comp (show Primrec (fun z : ((ℕ × ℕ × ℕ) × Bool) × ℕ => z.1.1.2.2) by fun_prop)) ?_
  exact flatMapList (Primrec.const (List.range 5)) numericalMarkerAt_primrec

private abbrev FallbackIndex := (((ℕ × ℕ × ℕ) × Bool) × ℕ) × Bool

private def excludedFallback (k m : ℕ) (g : Bool) (i : ℕ) (a : Bool) : List ℕ :=
  (List.range k).map fun d => 20+2*SlotParameters.wangCode k m g d i+a.toNat

@[fun_prop] private theorem excludedFallback_primrec :
    Primrec (fun z : ℕ × ℕ × Bool × ℕ × Bool =>
      excludedFallback z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold excludedFallback
  let h := AxisParameters.wangCode_primrec.comp
    (show Primrec (fun z : (ℕ × ℕ × Bool × ℕ × Bool) × ℕ =>
      (z.1.1,z.1.2.1,z.1.2.2.1,z.2,z.1.2.2.2.1)) by fun_prop)
  exact mapList (by fun_prop) (by fun_prop)

@[fun_prop] theorem numericalFallbackMasks_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => numericalFallbackMasks z.1 z.2.1 z.2.2) := by
  unfold numericalFallbackMasks
  apply flatMapList (Primrec.const [false,true])
  apply flatMapList (by fun_prop)
  apply flatMapList (Primrec.const [false,true])
  let args (z : FallbackIndex) :=
    (z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.2.2,
      AxisParameters.axisFallbackAt z.1.1.1.2.2
        (AxisParameters.axisFallbackCode z.1.1.1.2.2 z.1.1.2 z.1.2 z.2 false),
      numericalSlope z.1.1.2,excludedFallback z.1.1.1.2.1 z.1.1.1.2.2 z.1.1.2 z.1.2 z.2)
  have h : Primrec args := by unfold args; fun_prop
  exact (numericalLocalMasks_primrec.comp h).of_eq (by intro z; rfl)


noncomputable section
open scoped Classical

variable {k m : ℕ}
local instance numericalDependenciesAmbientDecEq : DecidableEq (SharedCoordinates.Ambient (parameters k m).layout) :=
  fun a b => Classical.propDecidable (a = b)

def optionalLowStep (target : Option (RankedRow k m)) (i : RankedRow k m) :
    SharedCoordinates.Low (parameters k m).layout i := if target = some i then 1 else 0

private theorem numericalLowTargets_mem
    (target : Option (RankedRow k m)) (c : ℕ × ℕ) :
    c ∈ numericalLowTargets k m (target.map rowNumber) ↔
      ∃ i, ((parameters k m).layout.lowSize i,(optionalLowStep target i).val) = c := by
  have htarget (i : RankedRow k m) :
      target.map rowNumber = some (rowNumber i) ↔ target = some i := by
    cases target with
    | none => simp
    | some j =>
      simp only [Option.map_some,Option.some.injEq,← rowEquiv_val]
      exact ⟨fun h => (rowEquiv k m).injective (Fin.ext h), fun h => congrArg (fun u : RankedRow k m => (rowEquiv k m u).val) h⟩
  have hdata (i : RankedRow k m) :
      (let r := (numericalRow k m (rowNumber i)).1
       (r, if target.map rowNumber = some (rowNumber i) then 1 % r else 0)) =
        ((parameters k m).layout.lowSize i,(optionalLowStep target i).val) := by
    dsimp only
    rw [numericalRow_eq i]
    by_cases hi : target = some i
    · simp [optionalLowStep,hi,ZMod.val_one_eq_one_mod]
    · simp [optionalLowStep,hi,mt (htarget i).mp hi]
  simp only [numericalLowTargets,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,h⟩
    let a := (rowEquiv k m).symm ⟨i,hi⟩
    have he : rowNumber a = i := by
      rw [← rowEquiv_val]
      exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply ⟨i,hi⟩)
    refine ⟨a,(hdata a).symm.trans ?_⟩
    simpa only [he] using h
  · rintro ⟨a,rfl⟩
    refine ⟨rowNumber a,?_,hdata a⟩
    rw [← rowEquiv_val]
    exact (rowEquiv k m a).isLt

theorem numberedInvariance_correct 
    {a b : ℕ} (ψ : Factor (parameters k m).layout →+ ZMod a × ZMod b)
    (hψ : ∀ n : ℕ, ψ (decode (parameters k m).layout n) = ((n : ZMod a),(n : ZMod b)))
    (h : Plane) (target : Option (RankedRow k m)) :
    (numericalInvariance (order (parameters k m).layout) k m a b h (target.map rowNumber)).toFinset.image
        (decodePoint (parameters k m).layout) = productInvariance (parameters k m).layout ψ (h,optionalLowStep target) :=
  (parameters k m).numericalInvariance_correct ψ hψ _ numericalLows_mem _ h _
    (numericalLowTargets_mem target)

theorem optionalLowStep_some (r : RankedRow k m) :
    (0,optionalLowStep (some r)) = lowStep (parameters k m).layout r := by
  refine Prod.ext rfl (funext fun i => ?_)
  change optionalLowStep (some r) i = Function.update (0 : ∀ j : RankedRow k m, SharedCoordinates.Low (parameters k m).layout j) r 1 i
  by_cases hi : i = r
  · subst i
    simp [optionalLowStep]
  · simp [optionalLowStep,hi,Ne.symm hi,Function.update_of_ne]

private theorem numericalAnchorAt_correct 
    (i : FourValueRow 0) (r : AddedRow k m) :
    let row := numericalRow k m i.val
    (numericalInvariance (order (parameters k m).layout) k m row.2.1 row.2.2 0
      (some (rowNumber (.inr r)))).toFinset.image (decodePoint (parameters k m).layout) =
        productInvariance (parameters k m).layout (privateUseful (parameters k m).layout (.inl i)) (lowStep (parameters k m).layout (.inr r)) := by
  dsimp only
  have h := numericalRow_eq (.inl i : RankedRow k m)
  simp only [rowNumber] at h
  rw [h,← optionalLowStep_some]
  exact numberedInvariance_correct (privateUseful (parameters k m).layout (.inl i))
    (privateUseful_decode (parameters k m).layout (.inl i)) 0 (some (.inr r))

theorem numericalAnchorMasks_correct 
    (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ numericalAnchorMasks (order (parameters k m).layout) k m, G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
      F ∈ (parameters k m).anchorTests := by
  unfold numericalAnchorMasks anchorTests
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,List.mem_filter,decide_eq_true_eq,
    Finset.mem_toList,Finset.mem_univ,true_and,Prod.exists]
  constructor
  · rintro ⟨G,⟨i,hi,j,⟨hj,hj'⟩,rfl⟩,rfl⟩
    let a : FourValueRow 0 := ⟨i,by simpa using hi⟩
    let r := (rowEquiv k m).symm ⟨j,hj⟩
    have hnum : rowNumber r = j := by
      rw [← rowEquiv_val]
      exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply ⟨j,hj⟩)
    obtain ⟨b,hb⟩ : ∃ b : AddedRow k m, r = .inr b := by
      cases h : r with
      | inl a =>
        have hlt : a.val < 20 := by simpa using a.isLt
        have he : a.val = j := by simpa only [h,rowNumber] using hnum
        omega
      | inr b => exact ⟨b,rfl⟩
    have hrow : rowNumber (.inr b) = j := by rw [← hb,hnum]
    exact ⟨a,b,by simpa only [hrow] using (numericalAnchorAt_correct a b).symm⟩
  · rintro ⟨i,r,rfl⟩
    let j := rowNumber (.inr r)
    have hbound : j < 20+2*(2*k*m)+8*m := by
      rw [show j = (rowEquiv k m (.inr r)).val from (rowEquiv_val _).symm]
      exact (rowEquiv k m (.inr r)).isLt
    have hge : 20 ≤ j := by
      rcases r with ⟨⟨g,d,r⟩,e⟩ | ⟨g,r,a,b⟩ <;> simp only [j,rowNumber] <;> omega
    refine ⟨_,⟨i.val,by simpa using i.isLt,j,⟨hbound,hge⟩,rfl⟩,?_⟩
    exact numericalAnchorAt_correct i r

private theorem numericalOneObservation_correct
    {p : ℕ} (ψ : Factor (parameters k m).layout →+ ZMod p)
    (hψ : ∀ n : ℕ, ψ (decode (parameters k m).layout n) = (n : ZMod p))
    (h : Plane) (target : Option (RankedRow k m)) :
    (numericalInvariance (order (parameters k m).layout) k m 1 p h
      (target.map rowNumber)).toFinset.image (decodePoint (parameters k m).layout) =
      productInvariance (parameters k m).layout ψ (h,optionalLowStep target) := by
  let joint := (0 : Factor (parameters k m).layout →+ ZMod 1).prod ψ
  have hjoint (n : ℕ) : joint (decode (parameters k m).layout n) = ((n : ZMod 1),(n : ZMod p)) :=
    Prod.ext (Subsingleton.elim _ _) (hψ n)
  refine (numberedInvariance_correct joint hjoint h target).trans ?_
  ext v
  simp [productInvariance,joint]

/-- Decoding the numerical list gives the line test and all requested
low-coordinate independence tests for this observed prime. -/
theorem numericalLocalMasks_correct
    {p : ℕ} (ψ : Factor (parameters k m).layout →+ ZMod p)
    (hψ : ∀ n : ℕ, ψ (decode (parameters k m).layout n) = (n : ZMod p))
    (slope : ℕ) (excluded : List ℕ) (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ numericalLocalMasks (order (parameters k m).layout) k m p slope excluded,
      G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
    F = productInvariance (parameters k m).layout ψ ((1,-(slope : ℤ)),0) ∨
      ∃ i : RankedRow k m, rowNumber i ∉ excluded ∧
        F = productInvariance (parameters k m).layout ψ (0,optionalLowStep (some i)) := by
  have hzero : optionalLowStep (none : Option (RankedRow k m)) = 0 := by
    funext i
    simp [optionalLowStep]
  have hline := numericalOneObservation_correct ψ hψ (1,-(slope : ℤ)) none
  rw [hzero] at hline
  simp only [Option.map_none] at hline
  simp only [numericalLocalMasks,List.mem_cons,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨G,rfl | ⟨j,⟨hj,hout⟩,rfl⟩,rfl⟩
    · exact Or.inl hline
    · let i := (rowEquiv k m).symm ⟨j,hj⟩
      have he : rowNumber i = j := by
        rw [← rowEquiv_val]
        exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply ⟨j,hj⟩)
      exact Or.inr ⟨i,he.symm ▸ hout,by
        simpa only [Option.map_some,he] using numericalOneObservation_correct ψ hψ 0 (some i)⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨_,Or.inl rfl,hline⟩
    · refine ⟨_,Or.inr ⟨rowNumber i,⟨?_,hi⟩,rfl⟩,?_⟩
      · rw [← rowEquiv_val]
        exact (rowEquiv k m i).isLt
      · exact numericalOneObservation_correct ψ hψ 0 (some i)


private theorem numberedRow_inj {i j : RankedRow k m} : rowNumber i = rowNumber j → i = j := by
  intro h
  apply (rowEquiv k m).injective
  exact Fin.ext (by simpa only [rowEquiv_val] using h)

private theorem marker_exclusions (g : Bool) (d : Fin k) (i : Fin m) (j : RankedAxis.Marker)
    (x : RankedRow k m) :
    let a := SlotParameters.wangCode k m g d i
    rowNumber x ∈ (if j.val < 2 then [20+2*a] else [20+2*a,21+2*a]) ↔
      x ∈ markerControls (g,d,i) j := by
  have h₁ : rowNumber (axisRow (g,d,i) false : RankedRow k m) =
      20+2*SlotParameters.wangCode k m g d i := rfl
  have h₂ : rowNumber (axisRow (g,d,i) true : RankedRow k m) =
      21+2*SlotParameters.wangCode k m g d i := by
    change 20+2*SlotParameters.wangCode k m g d i+1 = _
    omega
  dsimp only
  rw [← h₁,← h₂]
  by_cases ht : j.val < 2
  · simp only [ht,ite_true,List.mem_singleton,Set.mem_setOf_eq,markerControls,
      show ¬ 2 ≤ j.val by omega,false_and,or_false]
    exact ⟨numberedRow_inj,congrArg rowNumber⟩
  · simp only [ht,ite_false,List.mem_cons,List.not_mem_nil,or_false,Set.mem_setOf_eq,markerControls,
       show 2 ≤ j.val by omega,true_and]
    exact or_congr ⟨numberedRow_inj,congrArg rowNumber⟩ ⟨numberedRow_inj,congrArg rowNumber⟩

private theorem fallback_exclusions (g : Bool) (i : Fin m) (a : Bool) (x : RankedRow k m) :
    rowNumber x ∈ (List.range k).map (fun d => 20+2*SlotParameters.wangCode k m g d i+a.toNat) ↔
      x ∈ fallbackControls g i a := by
  simp only [List.mem_map,List.mem_range,fallbackControls,Set.mem_range]
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨⟨d,hd⟩,numberedRow_inj h⟩
  · rintro ⟨d,rfl⟩
    exact ⟨d,d.isLt,rfl⟩

private theorem localMasks_dependence
    {p : ℕ} (ψ : Factor (parameters k m).layout →+ ZMod p)
    (hψ : ∀ n : ℕ, ψ (decode (parameters k m).layout n) = (n : ZMod p))
    (g : Bool) (excluded : List ℕ) (control : Set (RankedRow k m))
    (hcontrol : ∀ i, rowNumber i ∈ excluded ↔ i ∈ control)
    (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ numericalLocalMasks (order (parameters k m).layout) k m p (numericalSlope g) excluded,
      G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
      F ∈ (parameters k m).dependenceTests ψ g control := by
  rw [numericalLocalMasks_correct ψ hψ]
  have hsl : (numericalSlope g : ℤ) = AxisParameters.slopeNumber g := by cases g <;> rfl
  simp only [hsl,optionalLowStep_some,hcontrol,dependenceTests,List.mem_cons,List.mem_map,
    Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro (h | ⟨i,hi,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,he.symm⟩
  · rintro (h | ⟨i,hi,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,hi,he.symm⟩

theorem numericalMarkerMasks_correct (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ numericalMarkerMasks (order (parameters k m).layout) k m,
      G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
      ∃ (g : Bool) (d : Fin k) (i : Fin m) (j : RankedAxis.Marker), F ∈ (parameters k m).dependenceTests
        ((parameters k m).observeMarker (g,d,i) j) g (markerControls (g,d,i) j) := by
  simp only [numericalMarkerMasks,numericalMarkerAt,localMasksOf,markerArgs,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨G,⟨g,_,d,hd,i,hi,j,hj,hG⟩,hF⟩
    let d' : Fin k := ⟨d,hd⟩
    let i' : Fin m := ⟨i,hi⟩
    let j' : RankedAxis.Marker := ⟨j,hj⟩
    have h := numericalMarker_eq g d' i' j'
    change G ∈ numericalLocalMasks _ _ _ (primeAt k m (SlotParameters.wangCode k m g d' i') j')
      (numericalSlope g) _ at hG
    rw [h] at hG
    refine ⟨g,d',i',j',?_⟩
    exact (localMasks_dependence _ ((parameters k m).observedMarker_decode (g,d',i') j')
      g _ _ (marker_exclusions g d' i' j') F).mp ⟨G,hG,hF⟩
  · rintro ⟨g,d,i,j,h⟩
    obtain ⟨G,hG,hF⟩ := (localMasks_dependence _ ((parameters k m).observedMarker_decode (g,d,i) j)
      g _ _ (marker_exclusions g d i j) F).mpr h
    refine ⟨G,⟨g,by cases g <;> decide,d,d.isLt,i,i.isLt,j,j.isLt,?_⟩,hF⟩
    rw [numericalMarker_eq g d i j]
    exact hG

theorem numericalFallbackMasks_correct (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ numericalFallbackMasks (order (parameters k m).layout) k m,
      G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
      ∃ (g : Bool) (i : Fin m) (a : Bool), F ∈ (parameters k m).dependenceTests
        ((parameters k m).observeFallback (g,i,a,false)) g (fallbackControls g i a) := by
  simp only [numericalFallbackMasks,List.mem_flatMap,List.mem_range]
  constructor
  · rintro ⟨G,⟨g,_,i,hi,a,_,hG⟩,hF⟩
    let i' : Fin m := ⟨i,hi⟩
    have h := numericalFallback_eq (k := k) g i' a false
    change G ∈ numericalLocalMasks _ _ _ (AxisParameters.axisFallbackAt m
      (AxisParameters.axisFallbackCode m g i' a false)) (numericalSlope g) _ at hG
    rw [h] at hG
    refine ⟨g,i',a,?_⟩
    exact (localMasks_dependence _ ((parameters k m).observedFallback_decode (g,i',a,false))
      g _ _ (fallback_exclusions g i' a) F).mp ⟨G,hG,hF⟩
  · rintro ⟨g,i,a,h⟩
    obtain ⟨G,hG,hF⟩ := (localMasks_dependence _ ((parameters k m).observedFallback_decode (g,i,a,false))
      g _ _ (fallback_exclusions g i a) F).mpr h
    refine ⟨G,⟨g,by cases g <;> decide,i,i.isLt,a,by cases a <;> decide,?_⟩,hF⟩
    rw [numericalFallback_eq (k := k) g i a false]
    exact hG


end


end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
