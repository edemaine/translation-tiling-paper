import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticPrimeBoundSmall
import TranslationTiling.FiniteCompiler.Effective.CommonSlotPrimeWindow
import TranslationTiling.FiniteCompiler.Effective.CommonSlotLayout
import TranslationTiling.FiniteCompiler.Effective.SlotPrimeMatching
import TranslationTiling.FiniteCompiler.Effective.SlotSmallPrimeCertificates
import TranslationTiling.FiniteCompiler.Effective.CommonSlotKernelGeometry
import Mathlib.Logic.Equiv.Fin.Basic

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open SharedCoordinates Compiler.Size Compiler.Effective FiniteCompiler.Effective Packed
open Packed.SlotParameters (matchedPrimeAt matchedPrimeAt_primrec matchedPrimeAt_spec
  matchedPrimeAt_injective matchedPrimeAt_congruent slotFallbackAt slotFallbackAt_le
  slotFallbackAt_primrec slotFirstFallbackIndex)
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

attribute [local irreducible] slotSearchCap slotPrimeAt matchedPrimeAt

private def slotRank (k m : ℕ) : WangSlot k m ≃ Fin (2*k*m) :=
  ((finTwoEquiv.symm.prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_assoc 2 k m).symm)

private def fallbackRank (m : ℕ) : SlotFallback m ≃ Fin (4*m) :=
  ((finTwoEquiv.symm.prodCongr ((Equiv.refl _).prodCongr finTwoEquiv.symm |>.trans
    finProdFinEquiv)).trans finProdFinEquiv).trans (finCongr (by ring))

private def markerRank (k m : ℕ) : WangSlot k m × Fin 3 ≃ Fin (6*k*m) :=
  (((slotRank k m).prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr (by ring))

private def rankedPrime {I : Type*} {count : ℕ} (threshold : ℕ) (rank : I ≃ Fin count)
    (i : I) : ℕ := slotPrimeAt threshold count (rank i).val

private theorem rankedPrime_injective {I : Type*} {count : ℕ} (threshold : ℕ)
    (rank : I ≃ Fin count) : Function.Injective (rankedPrime threshold rank) :=
  (slotPrimeAt_injective threshold count).comp rank.injective

private theorem rankedPrime_spec {I : Type*} {count : ℕ} (threshold : ℕ)
    (rank : I ≃ Fin count) (i : I) :
    (rankedPrime threshold rank i).Prime ∧ threshold < rankedPrime threshold rank i ∧
      rankedPrime threshold rank i ≤ slotSearchCap threshold count :=
  slotPrimeAt_spec (rank i).isLt

private def baseOrder : ℕ := ArithmeticMarkers.CommonEight.fullOrder

private def twoDigitLows : List ℕ := [1039, 1297, 3191, 4703]

private def twoDigitMarkers : List ℕ :=
  [281, 509, 827, 397, 449, 569, 251, 307, 467, 373, 607, 617]

/-- For three through ten digits, take a prefix of each slope's ten rows. -/
private def shortDigitPrimes : List (ℕ × List ℕ) :=
  [(1163, [421, 449, 739]),
   (1283, [281, 509, 541]),
   (1297, [397, 569, 661]),
   (1361, [601, 619, 937]),
   (2251, [503, 523, 887]),
   (2287, [409, 587, 1117]),
   (3581, [439, 487, 593]),
   (3079, [641, 673, 677]),
   (2131, [827, 859, 1039]),
   (2683, [631, 881, 997]),
   (3191, [307, 467, 761]),
   (4703, [373, 607, 617]),
   (4733, [311, 367, 647]),
   (7333, [359, 419, 491]),
   (3889, [401, 691, 1619]),
   (5521, [563, 659, 983]),
   (7907, [599, 643, 733]),
   (7877, [571, 613, 821]),
   (7213, [751, 769, 857]),
   (6763, [701, 953, 1171])]

private def shortDigitIndex (k i : ℕ) : ℕ :=
  if i<k then i else 10+(i-k)

private def shortDigitRow (k i : ℕ) : ℕ × List ℕ :=
  shortDigitPrimes.getD (shortDigitIndex k i) (0,[])

private theorem shortDigitIndex_primrec : Primrec (fun z : ℕ × ℕ => shortDigitIndex z.1 z.2) := by
  unfold shortDigitIndex
  fun_prop

private theorem shortDigitRow_primrec : Primrec (fun z : ℕ × ℕ => shortDigitRow z.1 z.2) :=
  (Primrec.list_getD (0,[])).comp (Primrec.const _) shortDigitIndex_primrec

/-- The single-slot fallback list leaves room to start the Wang markers below
the general fallback-prime cutoff. -/
def separateMarkerThreshold (m : ℕ) : ℕ := if m=1 then 1024 else fallbackCap m

/-- The largest selected marker in the generic width-one layout. -/
def lastTernaryMarker (k : ℕ) : ℕ := slotPrimeAt 1024 (6*k) (6*k-1)

def separateLowThreshold (k m : ℕ) : ℕ :=
  if m=1 ∧ 11≤k then 251*lastTernaryMarker k
  else (if m=1 then 811 else fallbackCap m)*separateMarkerCap k m

@[fun_prop] private theorem lastTernaryMarker_primrec : Primrec lastTernaryMarker :=
  slotPrimeAt_primrec.comp
    (by fun_prop : Primrec (fun k : ℕ => ((1024,6*k),6*k-1)))

def rankedLowAt (k m i : ℕ) : ℕ :=
  if k = 1 ∧ m = 1 then [5557,5647].getD i 0 else
  if k = 2 ∧ m = 1 then twoDigitLows.getD i 0 else
  if m = 1 ∧ 3 ≤ k ∧ k ≤ 10 then (shortDigitRow k i).1 else
  if 24 ≤ m then matchedPrimeAt k m i 3 else
    slotPrimeAt (separateLowThreshold k m) (2*k*m) i

def rankedMarkerAt (k m i j : ℕ) : ℕ :=
  if k = 1 ∧ m = 1 then [691,751,787,677,823,857].getD (j+3*i) 0 else
  if k = 2 ∧ m = 1 then twoDigitMarkers.getD (j+3*i) 0 else
  if m = 1 ∧ 3 ≤ k ∧ k ≤ 10 then (shortDigitRow k i).2.getD j 0 else
  if 24 ≤ m then matchedPrimeAt k m i j else
    slotPrimeAt (separateMarkerThreshold m) (6*k*m) (j+3*i)

@[fun_prop] theorem rankedLowAt_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => rankedLowAt z.1 z.2.1 z.2.2) := by
  have hf : Primrec (fun z : ℕ × ℕ × ℕ =>
      ((separateLowThreshold z.1 z.2.1,2*z.1*z.2.1),z.2.2)) := by
    unfold separateLowThreshold separateMarkerCap fallbackCap
    fun_prop
  have hs : Primrec (fun z : ℕ × ℕ × ℕ => (z.1,z.2.2)) := by fun_prop
  have hm : Primrec (fun z : ℕ × ℕ × ℕ => (z.1,z.2.1,z.2.2,(3 : ℕ))) := by fun_prop
  exact Primrec.ite (by fun_prop) ((Primrec.list_getD 0).comp (Primrec.const _) (by fun_prop))
    (Primrec.ite (by fun_prop) ((Primrec.list_getD 0).comp (Primrec.const _) (by fun_prop))
      (Primrec.ite (by fun_prop) (Primrec.fst.comp (shortDigitRow_primrec.comp hs))
        (Primrec.ite (by fun_prop) (matchedPrimeAt_primrec.comp hm) (slotPrimeAt_primrec.comp hf))))

@[fun_prop] theorem rankedMarkerAt_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ => rankedMarkerAt z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hf : Primrec (fun z : ℕ × ℕ × ℕ × ℕ =>
      ((separateMarkerThreshold z.2.1,6*z.1*z.2.1),z.2.2.2+3*z.2.2.1)) := by unfold separateMarkerThreshold fallbackCap; fun_prop
  have hs : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => (z.1,z.2.2.1)) := by fun_prop
  exact Primrec.ite (by fun_prop) ((Primrec.list_getD 0).comp (Primrec.const _) (by fun_prop))
    (Primrec.ite (by fun_prop) ((Primrec.list_getD 0).comp (Primrec.const _) (by fun_prop))
      (Primrec.ite (by fun_prop) ((Primrec.list_getD 0).comp
          (Primrec.snd.comp (shortDigitRow_primrec.comp hs)) (by fun_prop))
        (Primrec.ite (by fun_prop) matchedPrimeAt_primrec (slotPrimeAt_primrec.comp hf))))

/-- The slot moduli are specified by their numerical ranks. -/
def ternaryFallback (i : ℕ) : ℕ := [53, 251, 227, 257].getD i 0

def rankedFallbackAt (k m i : ℕ) : ℕ :=
  if k = 2 ∧ m = 1 then [53, 311, 227, 257].getD i 0 else
  if m = 1 ∧ 3 ≤ k then ternaryFallback i else slotFallbackAt m i

@[fun_prop] theorem rankedFallbackAt_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => rankedFallbackAt z.1 z.2.1 z.2.2) := by
  unfold rankedFallbackAt
  exact Primrec.ite (by fun_prop) ((Primrec.list_getD 0).comp (Primrec.const _) (by fun_prop))
    (Primrec.ite (by fun_prop)
      ((Primrec.list_getD 0).comp (Primrec.const _) (by fun_prop))
      (slotFallbackAt_primrec.comp (by fun_prop)))

def rankedSlotPrime (k m : ℕ) : SlotPrime k m → ℕ
  | .inl (i,none) => rankedLowAt k m (slotRank k m i)
  | .inl (i,some j) => rankedMarkerAt k m (slotRank k m i) j
  | .inr i => rankedFallbackAt k m (fallbackRank m i)

private theorem firstFallbackIndex_eq {k m : ℕ} (i : WangSlot k m) :
    slotFirstFallbackIndex k m (slotRank k m i) = fallbackRank m (i.1,i.2.2,false) := by
  rcases i with ⟨g,d,i⟩
  have hdi : i.val + m*d.val < k*m := by
    calc
      _ < m+m*d.val := Nat.add_lt_add_right i.isLt _
      _ = (d.val+1)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ d.isLt
  cases g
  · change 2*((i.val+m*d.val) % m) + (if i.val+m*d.val < k*m then 0 else m*2) =
      0+2*i.val+(m*2)*0
    simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt,hdi]
  · change 2*((i.val+m*d.val+(k*m)*1) % m) +
      (if i.val+m*d.val+(k*m)*1 < k*m then 0 else m*2) = 0+2*i.val+(m*2)*1
    simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt,show ¬ i.val+m*d.val+k*m < k*m by omega]

private theorem exists_ranked_separate (k m : ℕ) (hm : ¬ 24 ≤ m)
    (hsmall : ¬ (k = 1 ∧ m = 1)) (hsmall₂ : ¬ (k = 2 ∧ m = 1))
    (hshort : ¬ (m = 1 ∧ 3 ≤ k ∧ k ≤ 10)) :
    ∃ s : SlotParameters k m, s.prime = rankedSlotPrime k m ∧
      (∀ i, s.fallback i ≤ fallbackCap m) ∧
      (∀ i j, s.marker i j ≤ separateMarkerCap k m) ∧
      (∀ i, s.low i ≤ separateLowCap k m) := by
  let N := slotBasePrimeCap
  let A := fallbackCap m
  let B₀ := separateMarkerCap k m
  let narrow := m=1 ∧ 11≤k
  let B := if narrow then lastTernaryMarker k else B₀
  let T := separateMarkerThreshold m
  let U := separateLowThreshold k m
  let F := if narrow then 251 else if m=1 then 811 else A
  have hU : U=F*B := by
    change (if narrow then 251*lastTernaryMarker k else (if m=1 then 811 else A)*B₀) = _
    by_cases h : narrow <;> simp [F,B,h]
  let C := slotSearchCap (A*B₀) (2*k*m)
  have hnarrow (h : narrow) : m=1 := h.1
  have hwide : (m=1 ∧ 3≤k) ↔ narrow := by unfold narrow; omega
  have ha_eq (i : ℕ) : rankedFallbackAt k m i =
      if narrow then ternaryFallback i else slotFallbackAt m i := by
    simp only [rankedFallbackAt,ite_eq_right hsmall₂,hwide]
  have hN : 0 < N := by decide
  have hA : N ≤ A := threshold_le_slotSearchCap ..
  have hAB : A ≤ B₀ := threshold_le_slotSearchCap ..
  have hAP : 0 < A := hN.trans_le hA
  have hNT : 1024≤T := by
    by_cases h : m=1
    · simp [T,separateMarkerThreshold,h]
    · simp only [T,separateMarkerThreshold,if_neg h]
      exact (by decide : 1024≤N).trans hA
  have hTA : T≤A := by
    by_cases h : m=1
    · simp only [T,separateMarkerThreshold,if_pos h]
      exact (by decide : 1024≤N).trans hA
    · simp [T,separateMarkerThreshold,h,A]
  have hFT : F≤T := by
    by_cases h : narrow
    · simp [F,h,T,separateMarkerThreshold,hnarrow h]
    · by_cases hm₁ : m=1 <;> simp [F,h,hm₁,T,separateMarkerThreshold,A]
  have hF : 0<F := by
    by_cases h : narrow
    · simp [F,h]
    · by_cases hm₁ : m=1 <;> simp [F,h,hm₁,hAP]
  have hlast (h : narrow) : 6*k-1 < 6*k := by have := h.2; omega
  have hTB : T≤B := by
    by_cases h : narrow
    · simpa only [B,if_pos h,T,separateMarkerThreshold,if_pos (hnarrow h),lastTernaryMarker]
        using (slotPrimeAt_spec (threshold:=1024) (hlast h)).2.1.le
    · simpa only [B,if_neg h] using hTA.trans hAB
  have hB₀ : B≤B₀ := by
    by_cases h : narrow
    · have hA' : 1024≤A := by simpa [T,separateMarkerThreshold,hnarrow h] using hTA
      have hc := (slotPrimeAt_threshold_mono hA' (hlast h)).trans
        (slotPrimeAt_spec (threshold:=A) (hlast h)).2.2
      simpa only [B,ite_eq_left h,lastTernaryMarker,B₀,separateMarkerCap,A,hnarrow h,Nat.mul_one]
        using hc
    · simp [B,h]
  have hBB : B≤U := by
    rw [hU]
    simpa using Nat.mul_le_mul_right B hF
  have hUA : U≤A*B₀ := by rw [hU]; exact Nat.mul_le_mul (hFT.trans hTA) hB₀
  let a (i : SlotFallback m) := rankedFallbackAt k m (fallbackRank m i)
  let b := rankedPrime T (markerRank k m)
  let r := rankedPrime U (slotRank k m)
  have hia : Function.Injective a := by
    intro i j h
    apply (fallbackRank m).injective
    simp only [a,ha_eq] at h
    by_cases hh : narrow
    · have hm₁ := hnarrow hh
      subst m
      simp only [if_pos hh] at h
      exact (by decide +kernel : ∀ i j : Fin 4,
        ternaryFallback i = ternaryFallback j → i = j) _ _ h
    · simp only [if_neg hh] at h
      by_cases hm₁ : m=1
      · subst m
        exact (by decide +kernel : ∀ i j : Fin 4,
          slotFallbackAt 1 i = slotFallbackAt 1 j → i = j) _ _ h
      · simp only [slotFallbackAt,ite_eq_right hm₁] at h
        exact slotPrimeAt_injective _ _ h
  have hib := rankedPrime_injective T (markerRank k m)
  have hir := rankedPrime_injective U (slotRank k m)
  have hb := rankedPrime_spec T (markerRank k m)
  have hr := rankedPrime_spec U (slotRank k m)
  have haT (i : SlotFallback m) : a i ≤ T := by
    change rankedFallbackAt k m _ ≤ T
    rw [ha_eq]
    by_cases hm₁ : m=1
    · subst m
      by_cases h : narrow
      · simpa only [if_pos h,T,separateMarkerThreshold,if_pos rfl,ite_true] using
          (by decide +kernel : ∀ j : Fin 4, ternaryFallback j ≤ 1024) (fallbackRank 1 i)
      · simpa only [if_neg h,T,separateMarkerThreshold,if_pos rfl,ite_true] using
          (by decide +kernel : ∀ j : Fin 4, slotFallbackAt 1 j ≤ 1024) (fallbackRank 1 i)
    · rw [ite_eq_right (fun h => hm₁ (hnarrow h))]
      rw [show T=A by simp [T,separateMarkerThreshold,hm₁,A]]
      exact (slotFallbackAt_le (fallbackRank m i).isLt).2
  have haF (i : WangSlot k m) : a (i.1,i.2.2,false) ≤ F := by
    change rankedFallbackAt k m _ ≤ F
    rw [ha_eq]
    by_cases hm₁ : m=1
    · subst m
      by_cases h : narrow
      · simp only [F,if_pos h]
        have ht : i.2.2=0 := Subsingleton.elim ..
        rw [ht]
        exact (by decide +kernel : ∀ g : Bool,
          ternaryFallback (fallbackRank 1 (g,0,false))≤251) i.1
      · simpa only [F,if_neg h,if_pos rfl,ite_true] using
          (by decide +kernel : ∀ j : Fin 4, slotFallbackAt 1 j ≤ 811)
            (fallbackRank 1 (i.1,i.2.2,false))
    · have h : ¬narrow := fun h => hm₁ (hnarrow h)
      rw [ite_eq_right h,show F=A by simp [F,h,hm₁]]
      exact (slotFallbackAt_le (fallbackRank m (i.1,i.2.2,false)).isLt).2
  have hb' (i) : b i ≤ B := by
    by_cases h : narrow
    · simp only [b,rankedPrime,T,separateMarkerThreshold,if_pos (hnarrow h),
        B,if_pos h,lastTernaryMarker]
      have hi : (markerRank k m i).val < 6*k := by
        simpa only [hnarrow h,Nat.mul_one] using (markerRank k m i).isLt
      simpa only [hnarrow h,Nat.mul_one] using
        (slotPrimeAt_index_mono (t:=1024) hi (hlast h) (by omega))
    · simp only [B,if_neg h]
      exact (slotPrimeAt_threshold_mono hTA (markerRank k m i).isLt).trans
        (rankedPrime_spec A (markerRank k m) i).2.2
  have hr' (i) : r i ≤ C :=
    (slotPrimeAt_threshold_mono hUA (slotRank k m i).isLt).trans
      (rankedPrime_spec (A*B₀) (slotRank k m) i).2.2
  let p : SlotPrime k m → ℕ
    | .inl (i,none) => r i
    | .inl (i,some j) => b (i,j)
    | .inr i => a i
  have he : p = rankedSlotPrime k m := by
    funext i
    rcases i with ⟨i,_ | j⟩ | i
    · simp [p,r,rankedPrime,rankedSlotPrime,rankedLowAt,hsmall,hsmall₂,hshort,hm,U]
    · rcases i with ⟨g,d,i⟩
      cases g <;> simp only [p,b,rankedPrime,rankedSlotPrime,rankedMarkerAt,ite_eq_right hsmall,ite_eq_right hsmall₂,ite_eq_right hshort,ite_eq_right hm,T] <;> rfl
    · rfl
  have primeCoprime (v : ℕ) (hp : v.Prime) (h : 1024 < v) :
      v.Prime ∧ v.Coprime (order ArithmeticMarkers.CommonEight.layout) :=
    ⟨hp,(coprime_of_primeBound (ArithmeticMarkers.CommonEight.positive_order) ArithmeticMarkers.CommonEight.prime_bound_1024 hp h).symm⟩
  have hp (i) : (p i).Prime ∧ (p i).Coprime (order ArithmeticMarkers.CommonEight.layout) := by
    rcases i with ⟨i,_ | j⟩ | i
    · exact primeCoprime _ (hr i).1 ((hNT.trans hTB).trans hBB |>.trans_lt (hr i).2.1)
    · exact primeCoprime _ (hb _).1 (hNT.trans_lt (hb _).2.1)
    · by_cases hm₁ : m = 1
      · subst m
        rw [ArithmeticMarkers.CommonEight.order_eq]
        change (rankedFallbackAt k 1 _).Prime ∧ (rankedFallbackAt k 1 _).Coprime baseOrder
        rw [ha_eq]
        by_cases h : narrow
        · simp only [if_pos h]
          have hh := (by decide +kernel : ∀ i : Fin 4,
            (2 ≤ ternaryFallback i ∧ (ternaryFallback i).minFac = ternaryFallback i) ∧
              (ternaryFallback i).Coprime baseOrder) (fallbackRank 1 i)
          exact ⟨Nat.prime_def_minFac.mpr hh.1,hh.2⟩
        · simp only [if_neg h]
          have hh := (by decide +kernel : ∀ i : Fin 4,
            (2 ≤ slotFallbackAt 1 i ∧ (slotFallbackAt 1 i).minFac = slotFallbackAt 1 i) ∧
              (slotFallbackAt 1 i).Coprime baseOrder) (fallbackRank 1 i)
          exact ⟨Nat.prime_def_minFac.mpr hh.1,hh.2⟩
      · have h := rankedPrime_spec N (fallbackRank m) i
        change (rankedFallbackAt k m _).Prime ∧ (rankedFallbackAt k m _).Coprime _
        rw [ha_eq,if_neg (fun h => hm₁ (hnarrow h))]
        simpa only [slotFallbackAt,ite_eq_right hm₁,rankedPrime,N,slotBasePrimeCap,
          Packed.SlotParameters.slotBasePrimeCap] using
          primeCoprime _ h.1 ((by decide : 1024≤N).trans_lt h.2.1)
  have hinj : Function.Injective p := by
    intro i j he
    rcases i with ⟨i,_ | i'⟩ | i <;> rcases j with ⟨j,_ | j'⟩ | j
    · exact congrArg (fun w => Sum.inl (w,none)) (hir he)
    · change r i = b (j,j') at he
      exact ((hb' (j,j')).trans hBB |>.not_gt (he ▸ (hr i).2.1)).elim
    · change r i = a j at he
      exact (((haT j).trans hTB).trans hBB |>.not_gt (he ▸ (hr i).2.1)).elim
    · change b (i,i') = r j at he
      exact ((hb' (i,i')).trans hBB |>.not_gt (he.symm ▸ (hr j).2.1)).elim
    · have h := hib he
      cases h
      rfl
    · change b (i,i') = a j at he
      exact ((haT j).not_gt (he ▸ (hb (i,i')).2.1)).elim
    · change a i = r j at he
      exact (((haT i).trans hTB).trans hBB |>.not_gt (he.symm ▸ (hr j).2.1)).elim
    · change a i = b (j,j') at he
      exact ((haT i).not_gt (he.symm ▸ (hb (j,j')).2.1)).elim
    · exact congrArg Sum.inr (hia he)
  refine ⟨⟨p,fun i => (hp i).1,hinj,fun i => (hp i).2,?_⟩,he,?_,?_,?_⟩
  · intro i j
    apply Or.inl
    change a (i.1,i.2.2,false) *
      (match j with | none => a (i.1,i.2.2,true) | some j => b (i,j)) < r i
    apply lt_of_le_of_lt _ (hr i).2.1
    rw [hU]
    refine Nat.mul_le_mul (haF i) ?_
    cases j with
    | none => exact (haT _).trans hTB
    | some j => exact hb' _
  · intro i
    exact (haT i).trans hTA
  · intro i j
    exact (hb' (i,j)).trans hB₀
  · intro i
    exact hr' i

private def smallBlockCounts (g : Bool) (j : Option (Fin 3)) : ℕ × ℕ :=
  let i := j.elim 0 (fun j => j.val+1)
  (if g then [(22,1),(4,7),(14,3),(6,5)] else [(4,9),(6,1),(5,2),(2,5)]).getD i (0,0)

private theorem rankedSmall_prime (i : SlotPrime 1 1) :
    (rankedSlotPrime 1 1 i).Prime ∧ (rankedSlotPrime 1 1 i).Coprime baseOrder := by
  have h := (by decide +kernel : ∀ i : SlotPrime 1 1,
    let p := rankedSlotPrime 1 1 i
    (2 ≤ p ∧ p.minFac = p) ∧ p.Coprime baseOrder) i
  exact ⟨Nat.prime_def_minFac.mpr h.1,h.2⟩

private theorem rankedSmall_injective :
    Function.Injective (rankedSlotPrime 1 1) := by
  intro i j
  exact (by decide +kernel : ∀ i j : SlotPrime 1 1,
    rankedSlotPrime 1 1 i = rankedSlotPrime 1 1 j → i = j) i j

private theorem rankedSmall_blocks :
    ∀ (i : WangSlot 1 1) (j : Option (Fin 3)),
      let p := rankedSlotPrime 1 1
      let (u,v) := smallBlockCounts i.1 j
      let a := p (.inr (i.1,i.2.2,false))
      let b := j.elim (p (.inr (i.1,i.2.2,true))) (fun j => p (.inl (i,some j)))
      0 < u ∧ 0 < v ∧ p (.inl (i,none)) = u*a+v*b := by decide +kernel

private theorem baseSquare_le_lowCap (k : ℕ) : slotBasePrimeCap^2 ≤ lowCap k 1 := by
  have ha : slotBasePrimeCap ≤ fallbackCap 1 := threshold_le_slotSearchCap ..
  rw [lowCap,ite_eq_right (by decide : ¬24 ≤ (1:ℕ)),separateLowCap,pow_two]
  exact (Nat.mul_le_mul ha (ha.trans (threshold_le_slotSearchCap ..))).trans
    (threshold_le_slotSearchCap ..)

private def smallParameters : SlotParameters 1 1 := {
    prime := rankedSlotPrime 1 1
    prime_isPrime := fun i => (rankedSmall_prime i).1
    prime_injective := rankedSmall_injective
    coprime_arithmetic := fun i => by
      rw [ArithmeticMarkers.CommonEight.order_eq]
      exact (rankedSmall_prime i).2
    block_budget := fun i j => by
      right
      right
      refine ⟨(smallBlockCounts i.1 j).1,(smallBlockCounts i.1 j).2,?_⟩
      cases j with
      | none => exact rankedSmall_blocks i none
      | some j => exact rankedSmall_blocks i (some j)
  }

private theorem smallFallback_le : ∀ i : SlotFallback 1,
    rankedSlotPrime 1 1 (.inr i) ≤ slotBasePrimeCap := by decide +kernel

private theorem smallMarker_le : ∀ (i : WangSlot 1 1) (j : Fin 3),
    rankedSlotPrime 1 1 (.inl (i,some j)) ≤ slotBasePrimeCap := by decide +kernel

private theorem smallLow_le : ∀ i : WangSlot 1 1,
    rankedSlotPrime 1 1 (.inl (i,none)) ≤ slotBasePrimeCap^2 := by decide +kernel

private theorem exists_of_small_primes {k : ℕ} (s : SlotParameters k 1)
    (he : s.prime = rankedSlotPrime k 1)
    (hf : ∀ i, rankedSlotPrime k 1 (.inr i) ≤ slotBasePrimeCap)
    (hm : ∀ i j, rankedSlotPrime k 1 (.inl (i,some j)) ≤ slotBasePrimeCap)
    (hl : ∀ i, rankedSlotPrime k 1 (.inl (i,none)) ≤ slotBasePrimeCap^2) :
    ∃ t : SlotParameters k 1, t.prime = rankedSlotPrime k 1 ∧
      (∀ i, t.fallback i ≤ fallbackCap 1) ∧
      (∀ i j, t.marker i j ≤ markerCap k 1) ∧
      (∀ i, t.low i ≤ lowCap k 1) := by
  have ha : slotBasePrimeCap ≤ fallbackCap 1 := threshold_le_slotSearchCap ..
  rw [← he] at hf hm hl
  exact ⟨s,he,fun i => (hf i).trans ha,
    fun i j => (hm i j).trans (ha.trans (fallbackCap_le_markerCap k 1)),
    fun i => (hl i).trans (baseSquare_le_lowCap k)⟩

private theorem exists_ranked_small :
    ∃ s : SlotParameters 1 1, s.prime = rankedSlotPrime 1 1 ∧
      (∀ i, s.fallback i ≤ fallbackCap 1) ∧
      (∀ i j, s.marker i j ≤ markerCap 1 1) ∧
      (∀ i, s.low i ≤ lowCap 1 1) :=
  exists_of_small_primes smallParameters rfl smallFallback_le smallMarker_le smallLow_le

private def twoDigitBlockCounts (i : WangSlot 2 1) (j : Option (Fin 3)) : ℕ × ℕ :=
  let rows := ![![(2,3), (9,2), (10,1), (4,1)],
    ![(1,4), (2,3), (16,1), (3,2)],
    ![(5,8), (3,10), (10,3), (12,1)],
    ![(6,13), (1,12), (2,7), (18,1)]]
  rows (slotRank 2 1 i) (j.elim 0 Fin.succ)

private def twoDigitPrimes : List ℕ :=
  [1039, 281, 509, 827, 1297, 397, 449, 569, 3191, 251, 307, 467, 4703, 373, 607, 617, 53, 311, 227, 257]

private def twoDigitPrimeIndex : SlotPrime 2 1 → ℕ
  | .inl (i,j) => 4*(slotRank 2 1 i).val+j.elim 0 (fun x => x.val+1)
  | .inr i => 16+(fallbackRank 1 i).val

private theorem twoDigitPrimeIndex_lt (i : SlotPrime 2 1) :
    twoDigitPrimeIndex i < twoDigitPrimes.length := by
  rcases i with ⟨i,_ | j⟩ | i
  · have h := (slotRank 2 1 i).isLt
    change 4*(slotRank 2 1 i).val < 20
    omega
  · have h := (slotRank 2 1 i).isLt
    have hj := j.isLt
    change 4*(slotRank 2 1 i).val + (j.val+1) < 20
    omega
  · have h := (fallbackRank 1 i).isLt
    change 16+(fallbackRank 1 i).val < 20
    omega

private theorem twoDigitPrimeIndex_injective : Function.Injective twoDigitPrimeIndex := by
  rintro (⟨i,_ | j⟩ | i) (⟨i',_ | j'⟩ | i') h
  all_goals
    simp only [twoDigitPrimeIndex,Option.elim] at h
    try have hr : (slotRank 2 1 i).val<4 := (slotRank 2 1 i).isLt
    try have hr' : (slotRank 2 1 i').val<4 := (slotRank 2 1 i').isLt
    try have hj := j.isLt
    try have hj' := j'.isLt
  · have hi := (slotRank 2 1).injective (Fin.ext (by omega) : slotRank 2 1 i = slotRank 2 1 i')
    subst i'; rfl
  · omega
  · omega
  · omega
  · have hi := (slotRank 2 1).injective (Fin.ext (by omega) : slotRank 2 1 i = slotRank 2 1 i')
    have he : j=j' := Fin.ext (by omega)
    subst i'; subst j'; rfl
  · omega
  · omega
  · omega
  · have hi := (fallbackRank 1).injective (Fin.ext (by omega) : fallbackRank 1 i = fallbackRank 1 i')
    subst i'; rfl

private theorem twoDigitPrime_eq (i : SlotPrime 2 1) :
    rankedSlotPrime 2 1 i = twoDigitPrimes.getD (twoDigitPrimeIndex i) 0 := by
  rcases i with ⟨i,_ | j⟩ | i
  · simp only [rankedSlotPrime,rankedLowAt,twoDigitPrimeIndex,Option.elim]
    have h : (slotRank 2 1 i).val<4 := (slotRank 2 1 i).isLt
    generalize (slotRank 2 1 i).val = r at *
    interval_cases r <;> decide
  · simp only [rankedSlotPrime,rankedMarkerAt,twoDigitPrimeIndex,Option.elim]
    have h : (slotRank 2 1 i).val<4 := (slotRank 2 1 i).isLt
    have hj := j.isLt
    generalize (slotRank 2 1 i).val = r at *
    generalize j.val = t at *
    interval_cases r <;> interval_cases t <;> decide
  · simp only [rankedSlotPrime,rankedFallbackAt,twoDigitPrimeIndex]
    have h : (fallbackRank 1 i).val<4 := (fallbackRank 1 i).isLt
    generalize (fallbackRank 1 i).val = r at *
    interval_cases r <;> decide

private theorem rankedTwo_prime (i : SlotPrime 2 1) :
    (rankedSlotPrime 2 1 i).Prime ∧ (rankedSlotPrime 2 1 i).Coprime baseOrder := by
  have hp : ∀ p ∈ twoDigitPrimes, p.Prime := by
    unfold twoDigitPrimes
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    norm_num
  have hco : twoDigitPrimes.prod.Coprime baseOrder := by decide +kernel
  rw [twoDigitPrime_eq, List.getD_eq_getElem _ _ (twoDigitPrimeIndex_lt i)]
  have h := List.getElem_mem (l := twoDigitPrimes) (twoDigitPrimeIndex_lt i)
  exact ⟨hp _ h,hco.coprime_dvd_left (List.dvd_prod h)⟩

private theorem rankedTwo_injective :
    Function.Injective (rankedSlotPrime 2 1) := by
  intro i j h
  rw [twoDigitPrime_eq i, twoDigitPrime_eq j, List.getD_eq_getElem _ _ (twoDigitPrimeIndex_lt i),
    List.getD_eq_getElem _ _ (twoDigitPrimeIndex_lt j)] at h
  exact twoDigitPrimeIndex_injective ((List.Nodup.getElem_inj_iff (by decide)).mp h)

private theorem rankedTwo_blocks (i : WangSlot 2 1) (j : Option (Fin 3)) :
    let p := rankedSlotPrime 2 1
    let counts := twoDigitBlockCounts i j
    let a := p (.inr (i.1,i.2.2,false))
    let b := match j with
      | none => p (.inr (i.1,i.2.2,true))
      | some j => p (.inl (i,some j))
    0 < counts.1 ∧ 0 < counts.2 ∧ p (.inl (i,none)) = counts.1*a+counts.2*b := by
  rcases i with ⟨g,i,t⟩
  have ht : t=0 := Subsingleton.elim ..
  subst t
  cases g <;> fin_cases i <;> rcases j with _ | j
  all_goals first | decide +kernel | (fin_cases j <;> decide +kernel)

private def twoDigitParameters : SlotParameters 2 1 where
  prime := rankedSlotPrime 2 1
  prime_isPrime := fun i => (rankedTwo_prime i).1
  prime_injective := rankedTwo_injective
  coprime_arithmetic := fun i => by
    rw [ArithmeticMarkers.CommonEight.order_eq]
    exact (rankedTwo_prime i).2
  block_budget := fun i j => Or.inr (Or.inr
    ⟨(twoDigitBlockCounts i j).1,(twoDigitBlockCounts i j).2,rankedTwo_blocks i j⟩)

private theorem getD_zero_le {L : List ℕ} {c : ℕ}
    (h : ∀ x ∈ L, x ≤ c) (i : ℕ) : L.getD i 0 ≤ c := by
  by_cases hi : i<L.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega : L.length ≤ i)]
    exact Nat.zero_le _

private theorem twoDigitFallback_le (i : SlotFallback 1) : twoDigitParameters.fallback i ≤ fallbackCap 1 := by
  have hbase : 2048 ≤ fallbackCap 1 := threshold_le_slotSearchCap ..
  exact ((by decide +kernel : ∀ j : Fin 4, rankedFallbackAt 2 1 j ≤ 2048)
    (fallbackRank 1 i)).trans hbase

private theorem twoDigitMarker_le (i : WangSlot 2 1) (j : Fin 3) :
    twoDigitParameters.marker i j ≤ markerCap 2 1 := by
  have hA : fallbackCap 1 = 2208 := slotSearchCap_2048_4
  have hB : markerCap 2 1 = 2624 := by
    rw [markerCap,ite_eq_right (by decide : ¬24≤(1:ℕ)),separateMarkerCap,hA]
    exact slotSearchCap_2208_12
  rw [hB]
  change twoDigitMarkers.getD (j.val+3*(slotRank 2 1 i).val) 0 ≤ 2624
  apply getD_zero_le
  unfold twoDigitMarkers
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  decide +kernel

private theorem twoDigitLow_le (i : WangSlot 2 1) :
    twoDigitParameters.low i ≤ lowCap 2 1 := by
  have hA : fallbackCap 1 = 2208 := slotSearchCap_2048_4
  have hB : separateMarkerCap 2 1 = 2624 := by
    rw [separateMarkerCap,hA]
    exact slotSearchCap_2208_12
  have hc : lowCap 2 1 = 5793952 := by
    rw [lowCap,ite_eq_right (by decide : ¬24≤(1:ℕ)),separateLowCap,hA,hB]
    exact slotSearchCap_5793792_4
  rw [hc]
  change twoDigitLows.getD (slotRank 2 1 i).val 0 ≤ 5793952
  apply getD_zero_le
  unfold twoDigitLows
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  decide +kernel

private theorem exists_ranked_two :
    ∃ s : SlotParameters 2 1, s.prime = rankedSlotPrime 2 1 ∧
      (∀ i, s.fallback i ≤ fallbackCap 1) ∧
      (∀ i j, s.marker i j ≤ markerCap 2 1) ∧
      (∀ i, s.low i ≤ lowCap 2 1) :=
  ⟨twoDigitParameters,rfl,twoDigitFallback_le,twoDigitMarker_le,twoDigitLow_le⟩

private def shortDigitCounts (i j : ℕ) : ℕ × ℕ :=
  let rows : List (List (ℕ × ℕ)) :=
    [[(3,4), (14,1), (5,2), (8,1)],
     [(10,3), (3,4), (5,2), (14,1)],
     [(15,2), (2,3), (3,2), (12,1)],
     [(2,5), (3,2), (14,1), (8,1)],
     [(33,2), (14,3), (3,4), (9,2)],
     [(10,7), (20,3), (21,2), (1,2)],
     [(6,13), (51,2), (40,3), (34,3)],
     [(6,11), (46,1), (20,3), (7,4)],
     [(26,3), (9,2), (24,1), (1,2)],
     [(8,9), (3,4), (34,1), (13,2)],
     [(5,8), (10,3), (12,1), (4,3)],
     [(6,13), (1,12), (2,7), (18,1)],
     [(5,14), (14,5), (16,3), (18,1)],
     [(4,25), (7,16), (12,11), (15,8)],
     [(16,1), (3,8), (8,3), (10,1)],
     [(13,10), (2,9), (4,7), (7,4)],
     [(2,29), (19,6), (32,1), (9,8)],
     [(3,28), (2,13), (32,1), (13,6)],
     [(8,21), (2,9), (25,2), (28,1)],
     [(23,6), (2,9), (13,4), (4,5)]]
  rows.getD i [] |>.getD j (0,0)

private def shortPrimeList : List ℕ :=
  shortDigitPrimes.flatMap (fun row => row.1 :: row.2) ++ [53, 251, 227, 257]

private theorem shortDigitIndex_lt {k i : ℕ} (hk : k≤10) (hi : i<2*k*1) :
    shortDigitIndex k i < 20 := by
  unfold shortDigitIndex
  split <;> omega

private def shortPrimeIndex (k : ℕ) : SlotPrime k 1 → ℕ
  | .inl (i,j) => 4*shortDigitIndex k (slotRank k 1 i).val+j.elim 0 (fun j => j.val+1)
  | .inr i => 4*20+(fallbackRank 1 i).val

private theorem shortPrimeIndex_lt {k : ℕ} (hk : k ≤ 10) (i : SlotPrime k 1) :
    shortPrimeIndex k i < shortPrimeList.length := by
  rw [show shortPrimeList.length=84 by decide +kernel]
  rcases i with ⟨i,j⟩ | i
  · have hr := (slotRank k 1 i).isLt
    have hs := shortDigitIndex_lt hk hr
    cases j
    · simp only [shortPrimeIndex,Option.elim]
      omega
    · rename_i j
      have hj := j.isLt
      simp only [shortPrimeIndex,Option.elim]
      omega
  · have hi := (fallbackRank 1 i).isLt
    simp only [shortPrimeIndex]
    omega

private theorem shortPrimeIndex_injective {k : ℕ} (hk : k ≤ 10) :
    Function.Injective (shortPrimeIndex k) := by
  have hr (i : WangSlot k 1) : (slotRank k 1 i).val < 2*k*1 := (slotRank k 1 i).isLt
  have hd (i : WangSlot k 1) := shortDigitIndex_lt hk (hr i)
  have hi {i j : WangSlot k 1}
      (h : shortDigitIndex k (slotRank k 1 i).val = shortDigitIndex k (slotRank k 1 j).val) : i = j := by
    apply (slotRank k 1).injective
    apply Fin.ext
    have h₁ := hr i
    have h₂ := hr j
    unfold shortDigitIndex at h
    split at h <;> split at h <;> omega
  rintro (⟨i,_ | a⟩ | i) (⟨j,_ | b⟩ | j) h
  all_goals simp only [shortPrimeIndex,Option.elim] at h
  · exact congrArg (fun s => Sum.inl (s,none)) (hi (by omega))
  · have hb := b.isLt
    omega
  · have hd' := hd i
    omega
  · have ha := a.isLt
    omega
  · have ha := a.isLt
    have hb := b.isLt
    have he : i = j := hi (by omega)
    have hab : a = b := Fin.ext (by omega)
    subst j
    subst b
    rfl
  · have ha := a.isLt
    have hd' := hd i
    omega
  · have hd' := hd j
    omega
  · have hb := b.isLt
    have hd' := hd j
    omega
  · exact congrArg Sum.inr ((fallbackRank 1).injective (Fin.ext (by omega)))

set_option Elab.async false

private theorem shortPrime_spec (i : ℕ) (hi : i < shortPrimeList.length) :
    (shortPrimeList.getD i 0).Prime ∧ (shortPrimeList.getD i 0).Coprime baseOrder := by
  have hp : ∀ j : Fin 84, let p := shortPrimeList.getD j.val 0
                          2 ≤ p ∧ p.minFac = p := by decide +kernel
  have hco : shortPrimeList.prod.Coprime baseOrder := by decide +kernel
  refine ⟨Nat.prime_def_minFac.mpr (hp ⟨i,hi⟩),hco.coprime_dvd_left (List.dvd_prod ?_)⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private def ShortDigitCertificate (k : ℕ) : Prop :=
  (∀ i : SlotPrime k 1, rankedSlotPrime k 1 i = shortPrimeList.getD (shortPrimeIndex k i) 0) ∧
  (∀ i : WangSlot k 1, rankedSlotPrime k 1 (.inl (i,none)) ≤ slotBasePrimeCap^2) ∧
  (∀ (i : WangSlot k 1) (j : Fin 3), rankedSlotPrime k 1 (.inl (i,some j)) ≤ slotBasePrimeCap) ∧
  ∀ (i : WangSlot k 1) (j : Option (Fin 3)),
    let p := rankedSlotPrime k 1
    let uv := shortDigitCounts (shortDigitIndex k (slotRank k 1 i).val)
      (j.elim 0 (fun j => j.val+1))
    let a := p (.inr (i.1,i.2.2,false))
    let b := j.elim (p (.inr (i.1,i.2.2,true))) (fun j => p (.inl (i,some j)))
    0 < uv.1 ∧ 0 < uv.2 ∧ p (.inl (i,none)) = uv.1*a+uv.2*b

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate3 : ShortDigitCertificate 3 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate4 : ShortDigitCertificate 4 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate5 : ShortDigitCertificate 5 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate6 : ShortDigitCertificate 6 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate7 : ShortDigitCertificate 7 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate8 : ShortDigitCertificate 8 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate9 : ShortDigitCertificate 9 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem shortDigitCertificate10 : ShortDigitCertificate 10 := by
  unfold ShortDigitCertificate
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

private theorem shortDigitCertificate {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 10) :
    ShortDigitCertificate k := by
  interval_cases k
  · exact shortDigitCertificate3
  · exact shortDigitCertificate4
  · exact shortDigitCertificate5
  · exact shortDigitCertificate6
  · exact shortDigitCertificate7
  · exact shortDigitCertificate8
  · exact shortDigitCertificate9
  · exact shortDigitCertificate10

private theorem exists_ranked_short {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 10) :
    ∃ s : SlotParameters k 1, s.prime = rankedSlotPrime k 1 ∧
      (∀ i, s.fallback i ≤ fallbackCap 1) ∧
      (∀ i j, s.marker i j ≤ markerCap k 1) ∧
      (∀ i, s.low i ≤ lowCap k 1) := by
  obtain ⟨heq,hl,hm,hb⟩ := shortDigitCertificate hk hk'
  have hp (i : SlotPrime k 1) :
      (rankedSlotPrime k 1 i).Prime ∧ (rankedSlotPrime k 1 i).Coprime baseOrder := by
    rw [heq]
    exact shortPrime_spec _ (shortPrimeIndex_lt hk' i)
  let s : SlotParameters k 1 := {
    prime := rankedSlotPrime k 1
    prime_isPrime := fun i => (hp i).1
    prime_injective := by
      intro i j h
      rw [heq i,heq j,List.getD_eq_getElem _ _ (shortPrimeIndex_lt hk' i),
        List.getD_eq_getElem _ _ (shortPrimeIndex_lt hk' j)] at h
      exact shortPrimeIndex_injective hk' ((List.Nodup.getElem_inj_iff (by decide +kernel : shortPrimeList.Nodup)).mp h)
    coprime_arithmetic := fun i => by rw [ArithmeticMarkers.CommonEight.order_eq]; exact (hp i).2
    block_budget := fun i j => by
      let uv := shortDigitCounts (shortDigitIndex k (slotRank k 1 i).val)
        (j.elim 0 (fun j => j.val+1))
      refine Or.inr (Or.inr ⟨uv.1,uv.2,?_⟩)
      cases j <;> exact hb i _
  }
  have ha : slotBasePrimeCap ≤ fallbackCap 1 := threshold_le_slotSearchCap ..
  have hc := baseSquare_le_lowCap k
  have hf (i : SlotFallback 1) : s.fallback i ≤ fallbackCap 1 := by
    change rankedFallbackAt k 1 (fallbackRank 1 i) ≤ _
    rw [rankedFallbackAt,if_neg (by omega : ¬ (k=2 ∧ (1:ℕ)=1))]
    rw [if_pos (show (1:ℕ)=1 ∧ 3≤k from ⟨rfl,hk⟩)]
    exact ((by decide +kernel : ∀ j : Fin 4, ternaryFallback j ≤ 2048)
      (fallbackRank 1 i)).trans ha
  exact ⟨s,rfl,hf,
    fun i j => (hm i j).trans (ha.trans (fallbackCap_le_markerCap k 1)),
    fun i => (hl i).trans hc⟩

theorem exists_ranked_parameters (k m : ℕ) :
    ∃ s : SlotParameters k m, s.prime = rankedSlotPrime k m ∧
      (∀ i, s.fallback i ≤ fallbackCap m) ∧
      (∀ i j, s.marker i j ≤ markerCap k m) ∧
      (∀ i, s.low i ≤ lowCap k m) := by
  by_cases hsmall : k = 1 ∧ m = 1
  · obtain ⟨rfl,rfl⟩ := hsmall
    exact exists_ranked_small
  by_cases hsmall₂ : k = 2 ∧ m = 1
  · obtain ⟨rfl,rfl⟩ := hsmall₂
    exact exists_ranked_two
  by_cases hshort : m = 1 ∧ 3 ≤ k ∧ k ≤ 10
  · obtain ⟨rfl,hk,hk'⟩ := hshort
    exact exists_ranked_short hk hk'
  by_cases hm : 24 ≤ m
  · have hm₁ : m ≠ 1 := by omega
    let a := rankedPrime slotBasePrimeCap (fallbackRank m)
    let q (i : WangSlot k m) (j : ℕ) := matchedPrimeAt k m (slotRank k m i) j
    let p : SlotPrime k m → ℕ
      | .inl (i,none) => q i 3
      | .inl (i,some j) => q i j
      | .inr i => a i
    have he : p = rankedSlotPrime k m := by
      funext i
      rcases i with ⟨i,_ | j⟩ | i
      · simp only [p,q,rankedSlotPrime,rankedLowAt,ite_eq_right hsmall,ite_eq_right hsmall₂,ite_eq_right hshort,ite_eq_left hm]
      · simp only [p,q,rankedSlotPrime,rankedMarkerAt,ite_eq_right hsmall,ite_eq_right hsmall₂,ite_eq_right hshort,ite_eq_left hm]
      · simp only [p,rankedSlotPrime,rankedFallbackAt,ite_eq_right hsmall₂,hm₁,and_false,false_and,ite_false,slotFallbackAt,ite_eq_right hm₁,a,rankedPrime,slotBasePrimeCap,Packed.SlotParameters.slotBasePrimeCap]
    have ha := rankedPrime_spec slotBasePrimeCap (fallbackRank m)
    have hia := rankedPrime_injective slotBasePrimeCap (fallbackRank m)
    have hA : slotBasePrimeCap ≤ fallbackCap m := threshold_le_slotSearchCap ..
    have hAA : fallbackCap m ≤ (fallbackCap m)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (fallbackCap_pos m)
    have hq (i : WangSlot k m) {j : ℕ} (hj : j < 4) :=
      matchedPrimeAt_spec (slotRank k m i).isLt hj
    have hp (i : SlotPrime k m) : (p i).Prime ∧ slotBasePrimeCap < p i := by
      rcases i with ⟨i,_ | j⟩ | i
      · exact ⟨(hq i (by decide : 3 < 4)).1,(hA.trans hAA).trans_lt (hq i (by decide : 3 < 4)).2.1⟩
      · exact ⟨(hq i (j.isLt.trans (by decide : 3 < 4))).1,(hA.trans hAA).trans_lt
          (hq i (j.isLt.trans (by decide : 3 < 4))).2.1⟩
      · exact ⟨(ha i).1,(ha i).2.1⟩
    have hinjQ {i i' : WangSlot k m} {j j' : ℕ} (hj : j < 4) (hj' : j' < 4)
        (h : q i j = q i' j') : i = i' ∧ j = j' := by
      obtain ⟨hi,hj⟩ := matchedPrimeAt_injective (slotRank k m i).isLt
        (slotRank k m i').isLt hj hj' h
      exact ⟨(slotRank k m).injective (Fin.ext hi),hj⟩
    have hsep (a' : SlotFallback m) (i : WangSlot k m) {j : ℕ} (hj : j < 4) :
        a a' < q i j := ((ha a').2.2.trans hAA).trans_lt (hq i hj).2.1
    have hinj : Function.Injective p := by
      intro i j h
      rcases i with ⟨i,_ | i'⟩ | i <;> rcases j with ⟨j,_ | j'⟩ | j
      · have := (hinjQ (by decide : 3 < 4) (by decide : 3 < 4) h).1
        subst j; rfl
      · have hh := (hinjQ (by decide : 3 < 4) (j'.isLt.trans (by decide : 3 < 4)) h).2
        have := j'.isLt
        omega
      · exact (hsep j i (by decide : 3 < 4)).ne h.symm |>.elim
      · have hh := (hinjQ (i'.isLt.trans (by decide : 3 < 4)) (by decide : 3 < 4) h).2
        have := i'.isLt
        omega
      · obtain ⟨rfl,hj⟩ := hinjQ (i'.isLt.trans (by decide : 3 < 4)) (j'.isLt.trans (by decide : 3 < 4)) h
        have : i' = j' := Fin.ext hj
        subst j'; rfl
      · exact (hsep j i (i'.isLt.trans (by decide : 3 < 4))).ne h.symm |>.elim
      · exact (hsep i j (by decide : 3 < 4)).ne h |>.elim
      · exact (hsep i j (j'.isLt.trans (by decide : 3 < 4))).ne h |>.elim
      · exact congrArg Sum.inr (hia h)
    refine ⟨⟨p,fun i => (hp i).1,hinj,fun i => ?_,?_⟩,he,?_,?_,?_⟩
    · exact (coprime_of_primeBound (ArithmeticMarkers.CommonEight.positive_order) slotMarkerPrimeBound
        (hp i).1 (hp i).2).symm
    · intro i j
      cases j with
      | none =>
        apply Or.inl
        have h : a (i.1,i.2.2,false)*a (i.1,i.2.2,true) ≤ (fallbackCap m)^2 := by
          rw [pow_two]
          exact Nat.mul_le_mul (ha _).2.2 (ha _).2.2
        exact h.trans_lt (hq i (by decide : 3 < 4)).2.1
      | some j =>
        right
        left
        have hh := matchedPrimeAt_congruent (slotRank k m i).isLt j.isLt
        rw [firstFallbackIndex_eq i,slotFallbackAt,ite_eq_right hm₁] at hh
        exact hh
    · exact fun i => (ha i).2.2
    · intro i j
      rw [markerCap,ite_eq_left hm]
      exact (hq i (j.isLt.trans (by decide : 3 < 4))).2.2
    · intro i
      rw [lowCap,ite_eq_left hm]
      exact (hq i (by decide : 3 < 4)).2.2
  · simpa [markerCap,lowCap,hm] using exists_ranked_separate k m hm hsmall hsmall₂ hshort

private theorem indexedProduct_eq {I : Type*} [Fintype I] {count : ℕ}
    (f : ℕ → ℕ) (rank : I ≃ Fin count) :
    ((List.range count).map f).prod = ∏ i, f (rank i).val := by
  have he : (List.range count).map f = List.ofFn (fun i : Fin count => f i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  rw [he,Fin.prod_ofFn]
  exact (Fintype.prod_equiv rank _ _ (fun _ => rfl)).symm

/-- Full cyclic order and low period of the numbered layout. -/
def rankedSlotOrders (k m : ℕ) : ℕ × ℕ :=
  let L := ((List.range (2*k*m)).map (rankedLowAt k m)).prod
  let M := ((List.range (2*k*m)).map (fun i =>
    rankedMarkerAt k m i 0 * rankedMarkerAt k m i 1 * rankedMarkerAt k m i 2)).prod
  let F := ((List.range (4*m)).map (rankedFallbackAt k m)).prod
  (baseOrder * (L^2*M*F), ArithmeticMarkers.CommonEight.period * L)

theorem rankedSlotOrders_zero :
    rankedSlotOrders 0 0 = (ArithmeticMarkers.CommonEight.fullOrder, ArithmeticMarkers.CommonEight.period) := by
  simp only [rankedSlotOrders,baseOrder,Nat.mul_zero,List.range_zero,
    List.map_nil,List.prod_nil,one_pow,mul_one]

attribute [local fun_prop] product_primrec in
theorem rankedSlotOrders_primrec : Primrec (fun z : ℕ × ℕ => rankedSlotOrders z.1 z.2) := by
  unfold rankedSlotOrders
  have : Primrec (fun _ : ℕ × ℕ => slotBasePrimeCap) := Primrec.const _
  have : Primrec (fun _ : ℕ × ℕ => baseOrder) := Primrec.const _
  have : Primrec (fun _ : ℕ × ℕ => ArithmeticMarkers.CommonEight.period) := Primrec.const _
  fun_prop

open scoped BigOperators in
theorem rankedSlotOrders_eq {k m : ℕ} (s : SlotParameters k m)
    (hs : s.prime = rankedSlotPrime k m) :
    rankedSlotOrders k m = (order s.layout,s.period) := by
  have hlo (i : WangSlot k m) : rankedLowAt k m (slotRank k m i) = s.low i := by
    change rankedSlotPrime k m (.inl (i,none)) = s.prime (.inl (i,none))
    rw [hs]
  have hmark (i : WangSlot k m) (j : Fin 3) : rankedMarkerAt k m (slotRank k m i) j = s.marker i j := by
    change rankedSlotPrime k m (.inl (i,some j)) = s.prime (.inl (i,some j))
    rw [hs]
  have hfall (i : SlotFallback m) : rankedFallbackAt k m (fallbackRank m i) = s.fallback i := by
    change rankedSlotPrime k m (.inr i) = s.prime (.inr i)
    rw [hs]
  have hm : (∏ i : WangSlot k m,
      rankedMarkerAt k m (slotRank k m i) 0 * rankedMarkerAt k m (slotRank k m i) 1 *
        rankedMarkerAt k m (slotRank k m i) 2) = ∏ i : WangSlot k m, ∏ j : Fin 3, s.marker i j := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_three,← hmark,← hmark,← hmark]
    rfl
  simp only [rankedSlotOrders,indexedProduct_eq _ (slotRank k m),
    indexedProduct_eq _ (fallbackRank m),hlo,hm,hfall]
  apply Prod.ext
  · rw [show baseOrder = order ArithmeticMarkers.CommonEight.layout from ArithmeticMarkers.CommonEight.order_eq.symm]
    rw [s.order_split, Fintype.prod_sum_type]
    simp only [rowModulus,layout,mul_one,one_pow,one_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_pow]
  · rw [← ArithmeticMarkers.CommonEight.period_eq]
    simp only [period,Fintype.prod_sum_type,layout,Finset.prod_const,one_pow,mul_one]

end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
