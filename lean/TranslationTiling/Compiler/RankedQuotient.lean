import TranslationTiling.FiniteCompiler.Effective.SlotQuotient
import TranslationTiling.FiniteCompiler.Effective.QuotientCompilerDeck
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalKernel
import TranslationTiling.Compiler.RankedAxisNumericalArithmetic

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open Compiler Compiler.Effective Compiler.Size FiniteCompiler.Effective SharedCoordinates
open SlotParameters (numericalKernel wangCode wangCode_lt)
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1800000

variable {k m : ℕ}
local notation "N" => order (layout (parameters k m))
local notation "M" => reducedOrder (order (layout (parameters k m)))
local notation "hQ" => reducedOrder_dvd (order (layout (parameters k m))) (discardedOrder_dvd_layout (layout (parameters k m)))
local instance : NeZero N := ⟨(parameters k m).positive_order.ne'⟩
local instance : NeZero M := ⟨by
  have h := reducedOrder_factor (discardedOrder_dvd_layout (parameters k m).layout)
  exact fun hz => (parameters k m).positive_order.ne' (by rw [h,hz,zero_mul])⟩

private theorem rowDivisors {j : ℕ} (hj : j < 20+2*(2*k*m)+8*m) :
    (numericalRow k m j).1^2 ∣ M ∧ (numericalRow k m j).2.1 ∣ M ∧
      (numericalRow k m j).2.2 ∣ M := by
  let i := (rowEquiv k m).symm ⟨j,hj⟩
  have he : rowNumber i = j := by
    rw [← rowEquiv_val]
    exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply ⟨j,hj⟩)
  rw [← he,numericalRow_eq]
  have hd := rowModulus_dvd_reduced (parameters k m).layout i
  unfold rowModulus at hd
  exact ⟨(dvd_mul_right ..).trans ((dvd_mul_right ..).trans hd),
    (dvd_mul_left ..).trans ((dvd_mul_right ..).trans hd),(dvd_mul_left ..).trans hd⟩

private theorem lowDivisor {j : ℕ} (hj : j < 20+2*(2*k*m)+8*m) :
    (numericalRow k m j).1 ∣ M :=
  (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (rowDivisors hj).1

private theorem markerDivisor {i j : ℕ} (hi : i < 2*k*m) (hj : j < 5) :
    primeAt k m i j ∣ M := by
  have h := (rowDivisors (k := k) (m := m) (j := 20+2*i) (by omega)).2.2
  simp only [numericalRow,show ¬ 20+2*i<20 by omega,ite_false,
    show 20+2*i < 20+2*(2*k*m) by omega,ite_true,Nat.add_sub_cancel_left,
    show 2*i/2=i by omega,show 2*i%2=0 by omega] at h
  interval_cases j
  · exact (dvd_mul_right ..).trans ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans h)))
  · exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans h)))
  · exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans h))
  · exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans h)
  · exact (dvd_mul_left ..).trans h

private theorem axisDivisor {i a : ℕ} (hi : i < 2*k*m) (ha : a < 2) :
    primeAt k m i (5+a)^2 ∣ M := by
  have h := (rowDivisors (k := k) (m := m) (j := 20+2*i+a) (by omega)).1
  have he : 20+2*i+a-20=2*i+a := by omega
  simpa only [numericalRow,show ¬ 20+2*i+a<20 by omega,ite_false,
    show 20+2*i+a<20+2*(2*k*m) by omega,ite_true,he,
    show (2*i+a)/2=i by omega,show (2*i+a)%2=a by omega] using h

set_option maxRecDepth 10000 in
private theorem fallbackDivisor (g : Bool) {i : ℕ} (hi : i < m) (a b : Bool) :
    AxisParameters.axisFallbackAt m (AxisParameters.axisFallbackCode m g i a b) ∣ M := by
  rw [numericalFallback_eq (k := k) g ⟨i,hi⟩ a b]
  exact (dvd_mul_left ..).trans (rowModulus_dvd_reduced (parameters k m).layout (.inr (.inr (g,⟨i,hi⟩,a,b))))

private theorem lowsDivisors (r : ℕ) (hr : r ∈ numericalLows k m) : r ∣ M := by
  obtain ⟨i,rfl⟩ := (numericalLows_mem r).mp hr
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    ((dvd_mul_right ..).trans ((dvd_mul_right ..).trans (rowModulus_dvd_reduced (parameters k m).layout i)))

private theorem invarianceFull {a b : ℕ} (ha : a ∣ M) (hb : b ∣ M) (p : Plane) (t : Option ℕ) :
    FullFibres hQ (numericalInvariance N k m a b p t) := by
  apply fullFibres_invarianceCodes hQ lowsDivisors ha hb
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  exact lowDivisor (List.mem_range.mp hj)

private theorem localFull {p g : ℕ} (hp : p ∣ M) (J : List ℕ) :
    ∀ F ∈ numericalLocalMasks N k m p g J, FullFibres hQ F := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hF
  · exact invarianceFull (one_dvd M) hp _ _
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hF
    exact invarianceFull (one_dvd M) hp _ _

private theorem activationFull (g : Bool) (d : Fin k) (c : ℕ) :
    FullFibres hQ (numericalActivation k m g d c) := by
  unfold numericalActivation
  rw [numericalOrder_eq]
  apply fullFibres_flatMap
  intro x _
  apply fullFibres_filter hQ
  intro n n' he
  have eqMap {ps : List ℕ} (hp : ∀ r ∈ ps, r ∣ M) :
      ps.map (n % ·) = ps.map (n' % ·) :=
    List.map_congr_left (fun r hr => eq_mod_of_eq_mod (hp _ hr) he)
  simp only [ActivationCheck,activationModuli,inputShift]
  apply and_congr
  · apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq] at hr
    obtain ⟨⟨i,a⟩,⟨⟨j,hj,heq⟩,_⟩,rfl⟩ := hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    have hi : j/2 < m := by omega
    have hc : wangCode k m g d (j/2) < 2*k*m := wangCode_lt g d ⟨_,hi⟩
    rw [eq_mod_of_eq_mod (axisDivisor hc (by omega)) he]
  · apply and_congr
    · apply forall_congr'
      intro r
      apply forall_congr'
      intro hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      rw [eq_mod_of_eq_mod (lowDivisor (List.mem_range.mp (List.mem_filter.mp hj).1)) he]
    · apply and_congr_right
      intro _
      have hp (r : ℕ) (hr : r ∈ observedPrimes k m g d c) : r ∣ M := by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
        have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
        dsimp only
        split
        · exact fallbackDivisor g (by omega : j/7<m) _ _
        · have hi : j/7 < m := by omega
          have hc : wangCode k m g d (j/7) < 2*k*m := wangCode_lt g d ⟨_,hi⟩
          exact markerDivisor hc (by omega)
      rw [eqMap hp]
      have hm : (observedPrimes k m g d c).map ((x+n)%·) =
          (observedPrimes k m g d c).map ((x+n')%·) := by
        apply List.map_congr_left
        intro r hr
        rw [Nat.add_mod x n,Nat.add_mod x n',eq_mod_of_eq_mod (hp _ hr) he]
      rw [hm]

private def readDivisors (q : ℕ) (r : ReadCode) : Prop :=
  r.1.1 ∣ q ∧ r.1.2 ∣ q ∧ r.2.1.1 ∣ q ∧ r.2.1.2 ∣ q

private theorem guardFull (rs : List ReadCode) (hr : ∀ r ∈ rs, readDivisors M r) :
    FullFibres hQ (numericalGuard k m rs) := by
  unfold numericalGuard
  rw [numericalOrder_eq]
  apply fullFibres_cycleCodes hQ
  intro row hrow
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hrow
  refine ⟨lowDivisor (List.mem_range.mp hi),?_⟩
  let moves := guardMoves rs
  have get (j : ℕ) : readDivisors M (rs.getD j ((1,1),(1,1),[],[])) := by
    by_cases hj : j < rs.length
    · exact hr _ (getD_mem_of_lt _ _ _ hj)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      exact ⟨one_dvd _,one_dvd _,one_dvd _,one_dvd _⟩
  have hmove (v : MoveCode) (hv : v ∈ moves) : v.2.1 ∣ M ∧ v.2.2.1 ∣ M := by
    simp only [moves,guardMoves,List.mem_flatMap,List.mem_append,List.mem_map] at hv
    rcases hv with ⟨j,_,(⟨p,_,rfl⟩ | ⟨p,_,rfl⟩)⟩
    · exact ⟨(get ((j+rs.length-1)%rs.length)).1,(get ((j+rs.length-1)%rs.length)).2.1⟩
    · exact (get j).2.2
  change (moves.getD ((moves.map Prod.fst).idxOf i) (0,1,1,0)).2.1 ∣ M ∧
    (moves.getD ((moves.map Prod.fst).idxOf i) (0,1,1,0)).2.2.1 ∣ M
  by_cases hi' : (moves.map Prod.fst).idxOf i < moves.length
  · exact hmove _ (getD_mem_of_lt _ _ _ hi')
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    exact ⟨one_dvd _,one_dvd _⟩

private theorem arithReadDivisors {i : ℕ} (hi : i < 20) (j : ℕ) :
    readDivisors M (arithmeticReadCode i j) := by
  have hv := (rowDivisors (k := k) (m := m) (j := i) (by omega)).2
  simp only [numericalRow,hi,ite_true] at hv
  exact ⟨hv.1,hv.2,one_dvd _,one_dvd _⟩

private theorem wangReadDivisors {i state : ℕ} (hi : i < 2*k*m) (ht : state < 15) (b : Bool) :
    ∀ r ∈ wangReadCodes k m i state b, readDivisors M r := by
  intro r hr
  unfold wangReadCodes at hr
  split at hr
  · simp at hr
  · split at hr
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨one_dvd _,markerDivisor hi (by omega),one_dvd _,one_dvd _⟩
    · split at hr
      · obtain rfl := List.mem_singleton.mp hr
        exact ⟨one_dvd _,markerDivisor hi (by omega),one_dvd _,one_dvd _⟩
      · split at hr
        · split at hr
          · obtain rfl := List.mem_singleton.mp hr
            exact ⟨one_dvd _,markerDivisor hi (by omega),one_dvd _,one_dvd _⟩
          · obtain rfl := List.mem_singleton.mp hr
            exact ⟨one_dvd _,markerDivisor hi (by omega),one_dvd _,markerDivisor hi (by omega)⟩
        · obtain rfl := List.mem_singleton.mp hr
          exact ⟨one_dvd _,markerDivisor hi (by omega),one_dvd _,one_dvd _⟩

private theorem rankedReadDivisors (w : ℕ) (p : RawMask) (short : ℕ) :
    ∀ r ∈ rankedReadCodes k m w p short, readDivisors M r := by
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hr
    obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hij
    have hi : i < 20 := by
      have h' : a = i := (show p[a]?.getD none = some j ∧ a = i by simpa using he).2
      exact h' ▸ (List.mem_range.mp ha).trans (by decide : 18<20)
    exact arithReadDivisors hi j
  · obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hr
    split at hg
    · simp at hg
    · obtain ⟨d,hd,i,hi,hf⟩ := by
        simpa only [List.mem_flatMap,List.mem_range] using hg
      exact wangReadDivisors (wangCode_lt g (⟨d,hd⟩ : Fin k) (⟨i,hi⟩ : Fin m))
        (Nat.mod_lt _ (by decide : 0<15)) _ _ hf

theorem rankedGuardCodesFor_full (qs : List RawMask) (w : ℕ) :
    ∀ F ∈ rankedGuardCodesFor qs k m w, FullFibres hQ F := by
  intro F hF
  simp only [rankedGuardCodesFor,List.mem_append,List.mem_map,List.mem_flatMap] at hF
  rcases hF with ⟨p,_,rfl⟩ | ⟨p,_,short,_,rfl⟩
  · exact guardFull _ (rankedReadDivisors w p 0)
  · exact guardFull _ (rankedReadDivisors w p short)

theorem rankedGuardCodes_full (T : LeanWang.TileSet) (w : ℕ) :
    ∀ F ∈ rankedGuardCodes T k m w, FullFibres hQ F :=
  rankedGuardCodesFor_full _ w

private theorem tailSeedTests_zero_index {xs : GuardedAssignments} (hxs : xs ∈ tailSeedTests 0)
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

private theorem testsFull (w : ℕ) (guards : List CyclicTile) (hguards : ∀ F ∈ guards, FullFibres hQ F) :
    ∀ F ∈ numericalAnchorMasks N k m ++ numericalMarkerMasks N k m ++
      numericalFallbackMasks N k m ++ rankedActivationCodes k m w ++
      rankedSeedCodes k m ++ guards, FullFibres hQ F := by
  intro F hF
  simp only [List.mem_append] at hF
  rcases hF with ((((ha | hm) | hf) | hv) | hs') | hg
  · simp only [numericalAnchorMasks,List.mem_flatMap,List.mem_map,List.mem_range] at ha
    obtain ⟨i,hi,j,_,rfl⟩ := ha
    have h := (rowDivisors (k := k) (m := m) (j := i) (by omega)).2
    exact invarianceFull h.1 h.2 _ _
  · simp only [numericalMarkerMasks,List.mem_flatMap,List.mem_range] at hm
    obtain ⟨g,_,d,hd,i,hi,j,hj,hm⟩ := hm
    exact localFull (markerDivisor (wangCode_lt g (⟨d,hd⟩ : Fin k) (⟨i,hi⟩ : Fin m)) hj) _ _ hm
  · simp only [numericalFallbackMasks,List.mem_flatMap,List.mem_range] at hf
    obtain ⟨g,_,i,hi,a,_,hf⟩ := hf
    exact localFull (fallbackDivisor g hi a false) _ _ hf
  · simp only [rankedActivationCodes,List.mem_flatMap,List.mem_range,List.mem_map] at hv
    obtain ⟨g,_,d,hd,c,_,rfl⟩ := hv
    exact activationFull g ⟨d,hd⟩ c
  · obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hs'
    apply guardFull
    rintro r hr
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp hr
    exact arithReadDivisors (tailSeedTests_zero_index hxs (List.mem_reverse.mp hp)) j
  · exact hguards F hg

theorem quotientReady (w : ℕ) (guards : List CyclicTile) (hguards : ∀ F ∈ guards, FullFibres hQ F) :
    QuotientReady N (parameters k m).period (rankedDeckWithGuards guards k m w) := by
  have he : N = arithmeticOrder * ∏ i : AddedRow k m, rowModulus (parameters k m).layout (.inr i) := by
    rw [(parameters k m).order_split,fourValueLayout_order]
  have hc : Nat.Coprime M discardedOrder := by
    rw [he,reducedOrder_arithmetic_mul]
    apply Nat.Coprime.mul_left smallArithmeticOrder_coprime
    have h := arithmetic_coprime (parameters k m)
    change Nat.Coprime arithmeticOrder _ at h
    rw [arithmeticOrder_factor] at h
    exact (h.coprime_dvd_left (dvd_mul_left ..)).symm
  have hd : smallArithmeticOrder ∣ M := by rw [he,reducedOrder_arithmetic_mul]; exact dvd_mul_right ..
  have hb : arithmeticOrder ∣ N := by rw [he]; exact dvd_mul_right ..
  have hs' (r : ℕ) (hr : r ∈ rankedExtraLows k m) : r ∣ M := by
    obtain ⟨i,rfl⟩ := (rankedExtraLows_mem r).mp hr
    exact lowsDivisors _ ((numericalLows_mem _).mpr ⟨.inr i,rfl⟩)
  have hrows (r : ℕ) : r ∈ guardedModuli arithmeticRows ++ rankedExtraLows k m ↔
      ∃ i, (parameters k m).layout.lowSize i = r := by
    rw [List.mem_append,rankedExtraLows_mem]
    have h0 : r ∈ guardedModuli arithmeticRows ↔
        ∃ i : FourValueRow 0, (parameters k m).layout.lowSize (.inl i) = r := by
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
  let p := parameters k m
  let : DecidableEq (SharedCoordinates.Ambient p.layout) := fun a b => Classical.propDecidable (a = b)
  have hK : (numericalKernel N p.period).toFinset.image (decodePoint p.layout) = productKernel p.layout := by
    rw [← p.numericalKernel_decodes]
    ext v
    simp only [Finset.mem_image,List.mem_toFinset,p]
  have hk := lowKernel_of_rows p.layout hrows p.period_pos p.period_dvd hK p.crt
    (fun n => map_natCast p.crt n)
  let Fs := numericalAnchorMasks N k m ++ numericalMarkerMasks N k m ++
    numericalFallbackMasks N k m ++ rankedActivationCodes k m w ++ rankedSeedCodes k m ++ guards
  have hdeck : rankedDeckWithGuards guards k m w =
      numericalKernel N p.period ::
        arithmeticBaseline.map (SlotParameters.numericalArithmeticLift N arithmeticOrder
          (rankedExtraLows k m)) ++ Fs := by
    simp only [rankedDeckWithGuards,rankedArithmeticCodes,numericalOrder_eq,numericalPeriod_eq,
      Fs,p,List.append_assoc,List.cons_append,fourValueLayout_order]
  rw [hdeck]
  exact quotientReady_of_tests p.positive_order p.period_pos (discardedOrder_dvd_layout p.layout)
    hc (period_dvd_reduced p.layout) hb hd (rankedExtraLows k m) hs' hk Fs (testsFull w guards hguards)


end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
