import TranslationTiling.FiniteCompiler.Effective.RankedAxisLayout

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler.Size Compiler.Effective Effective PairSmall SlotParameters
open AxisParameters
open scoped BigOperators
attribute [local irreducible] slotSearchCap slotPrimeAt
noncomputable section

def primeCap (m count : ℕ) :=
  let J := 7*count+7*(axisFallbackCap m)^2+16
  let h := Nat.log 2 J+1
  let j := Nat.log 2 h+1
  J*(h+2*j+4)

theorem primeCap_square_le (m count : ℕ) : (axisFallbackCap m)^2 ≤ primeCap m count := by
  unfold primeCap
  dsimp only
  apply le_trans (by omega : (axisFallbackCap m)^2 ≤ 7*count+7*(axisFallbackCap m)^2+16)
  exact Nat.le_mul_of_pos_right _ (by omega)

@[fun_prop] theorem primeCap_primrec :
    Primrec (fun v : ℕ × ℕ => primeCap v.1 v.2) := by
  have hl := FiniteCompiler.Effective.natLog_primrec 2 (by decide)
  unfold primeCap axisFallbackCap
  dsimp only
  fun_prop

private theorem primeCap_le_pow (J : ℕ) :
    let h := Nat.log 2 J+1
    let j := Nat.log 2 h+1
    let L := h+2*j+4
    J*L ≤ 2^L := by
  let h := Nat.log 2 J+1
  let j := Nat.log 2 h+1
  let L := h+2*j+4
  have hh : h ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide) h).le
  have hj_aux (v : ℕ) : v ≤ (2:ℕ)^v := by
    induction v with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      have hpos : (0:ℕ) < 2^n := by positivity
      omega
  have hj := hj_aux j
  have hx : L ≤ 2^(j+4) := by
    rw [pow_add]
    have hpos : (0:ℕ) < 2^j := by positivity
    dsimp only [L]
    norm_num
    omega
  show J*L ≤ 2^L
  rw [show (2:ℕ)^L = 2^h*2^(j+4)*2^j by
      rw [show L = (h+(j+4))+j by dsimp [L]; omega,pow_add,pow_add]]
  have hJ' : J ≤ 2^h := (Nat.lt_pow_succ_log_self (by decide) J).le
  calc
    J * L ≤ 2^h * 2^(j+4) := Nat.mul_le_mul hJ' hx
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

private theorem primeCounting_of_pow {J L : ℕ} (hJ : 16 ≤ J) (hL : 0 < L)
    (hpow : J*L ≤ 2^L) : J ≤ Nat.primeCounting (J*L)+2 := by
  let P := J*L
  have hP : P = J*L := rfl
  have hP0 : 16 ≤ P := hJ.trans (Nat.le_mul_of_pos_right _ hL)
  have hp' : (16:ℝ) ≤ P := by exact_mod_cast hP0
  have hlog := lg_mono (show 0 < (P:ℝ) by linarith)
    (show (P:ℝ) ≤ (2:ℝ)^L by exact_mod_cast hpow)
  rw [lg_two_pow] at hlog
  have hp1 := lg_mono (show 0 < (P:ℝ)+1 by positivity)
    (show (P:ℝ)+1 ≤ (P:ℝ)^2 by nlinarith)
  rw [Real.logb_pow] at hp1
  norm_num only [Nat.cast_ofNat] at hp1
  have hp2 := (div_le_iff₀ (Real.log_pos (show 1 < (P:ℝ) by linarith))).mp (Chebyshev.pi_ge P)
  have hcount : (P:ℝ) ≤ ((Nat.primeCounting P:ℝ)+2)*Real.logb 2 P := by
    have hl : (P:ℝ) ≤ (Nat.primeCounting P:ℝ)*Real.logb 2 P + Real.logb 2 ((P:ℝ)+1) := by
      simp only [Real.logb, ← mul_div_assoc, ← add_div]
      exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith only [hp2])
    nlinarith only [hl,hp1]
  have hJR : (J:ℝ) ≤ (Nat.primeCounting P:ℝ)+2 := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (Nat.primeCounting P:ℝ)+2 by positivity)
    have he : (P:ℝ) = (J:ℝ)*L := by exact_mod_cast hP
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<L by exact_mod_cast hL)
    linarith only [h,hcount,he]
  exact_mod_cast hJR

private theorem primeCap_count (m count : ℕ) :
    7*count+6*(axisFallbackCap m)^2+Nat.primeCounting ((axisFallbackCap m)^2) ≤
      Nat.primeCounting (primeCap m count) := by
  let A := (axisFallbackCap m)^2
  let J := 7*count+7*A+16
  let h := Nat.log 2 J+1
  let j := Nat.log 2 h+1
  let L := h+2*j+4
  have hJ : 16 ≤ J := by dsimp only [J]; omega
  have hh : 0 < L := by dsimp only [L]; omega
  have h := primeCounting_of_pow hJ hh (primeCap_le_pow J)
  change 7*count+6*A+Nat.primeCounting A ≤ Nat.primeCounting (J*L)
  have hA : Nat.primeCounting A ≤ A+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_range]
    simpa using (Finset.card_filter_le (s := Finset.range (A+1)) Nat.Prime)
  change 7*count+7*A+16 ≤ Nat.primeCounting (J*L)+2 at h
  omega

def primePool (m count : ℕ) :=
  slotPrimeInterval ((axisFallbackCap m)^2) (primeCap m count)

def primeTable (m : ℕ) (moduli : List ℕ) :=
  (allocatePrimeGroups 6 moduli (primePool m moduli.length)).2

set_option maxHeartbeats 1000000 in
theorem primeTable_primrec :
    Primrec (fun z : ℕ × List ℕ => primeTable z.1 z.2) := by
  have hp : Primrec (fun z : ℕ × List ℕ => primePool z.1 z.2.length) := by
    unfold primePool
    have h : Primrec axisFallbackCap := by unfold axisFallbackCap; fun_prop
    fun_prop
  exact Primrec.snd.comp ((allocatePrimeGroups_primrec 6).comp (Primrec.snd.pair hp))

theorem primeTable_spec (m : ℕ) (moduli : List ℕ)
    (hmod : ∀ a ∈ moduli, 0<a ∧ a ≤ (axisFallbackCap m)^2) :
    let L := primeTable m moduli
    L.length = 7*moduli.length ∧ L.Nodup ∧
      (∀ p ∈ L, p.Prime ∧ (axisFallbackCap m)^2<p ∧ p≤primeCap m moduli.length) ∧
      ∀ i < moduli.length, ∀ j j' : ℕ, j<j' → j'<7 →
        L.getD (7*i+j) 0 < L.getD (7*i+j') 0 ∧
        L.getD (7*i+j') 0 % moduli.getD i 0 = L.getD (7*i+j) 0 % moduli.getD i 0 := by
  let P := primePool m moduli.length
  have hsort : P.Pairwise (· < ·) := by
    unfold P primePool slotPrimeInterval
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (List.sortedLT_range _).pairwise.imp (fun h => by omega)
  have hplen : 7*moduli.length+6*(axisFallbackCap m)^2 ≤ P.length := by
    unfold P primePool
    rw [slotPrimeInterval_length]
    have h := primeCap_count m moduli.length
    omega
  obtain ⟨hp,_,hlen,h⟩ := allocatePrimeGroups_spec 6 moduli P _ hmod hsort hplen
  refine ⟨hlen,(List.nodup_append'.mp (hp.nodup_iff.mpr (hsort.imp fun h => Nat.ne_of_lt h))).2.1,
    fun p hx => ?_,h⟩
  have hm : p ∈ P := hp.mem_iff.mp (List.mem_append_right _ hx)
  exact mem_slotPrimeInterval.mp hm

private theorem axisFallbackPrime_spec {m : ℕ} (i : AxisFallback m) :
    (axisFallbackPrime i).Prime ∧ slotBasePrimeCap < axisFallbackPrime i ∧
      axisFallbackPrime i ≤ axisFallbackCap m :=
  slotPrimeAt_spec (axisFallbackRank m i).isLt

private theorem axisFallbackPrime_injective (m : ℕ) :
    Function.Injective (axisFallbackPrime (m := m)) :=
  (slotPrimeAt_injective _ _).comp (axisFallbackRank m).injective

private theorem axisFallbackModuli_length (k m : ℕ) :
    (axisFallbackModuli k m).length = 2*k*m := by simp [axisFallbackModuli]

private theorem axisFallbackModuli_getD {k m : ℕ} (i : WangSlot k m) :
    (axisFallbackModuli k m).getD (axisSlotRank k m i) 0 =
      axisFallbackPrime (i.1,i.2.2,false,false) * axisFallbackPrime (i.1,i.2.2,true,false) := by
  unfold axisFallbackModuli
  have h : (axisSlotRank k m i).val <
      ((List.finRange (2*k*m)).map fun j =>
        let i := (axisSlotRank k m).symm j
        axisFallbackPrime (i.1,i.2.2,false,false)*axisFallbackPrime (i.1,i.2.2,true,false)).length :=
    by simp
  rw [List.getD_eq_getElem _ _ h,List.getElem_map,List.getElem_finRange]
  simp

private theorem axisFallbackModuli_bounded (k m : ℕ) :
    ∀ a ∈ axisFallbackModuli k m, 0 < a ∧ a ≤ (axisFallbackCap m)^2 := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  dsimp only
  exact ⟨Nat.mul_pos (axisFallbackPrime_spec _).1.pos (axisFallbackPrime_spec _).1.pos,
    (Nat.mul_le_mul (axisFallbackPrime_spec _).2.2 (axisFallbackPrime_spec _).2.2).trans_eq
      (pow_two _).symm⟩

def groupPrime {k m : ℕ} (i : WangSlot k m) (j : ℕ) : ℕ :=
  (primeTable m (axisFallbackModuli k m)).getD (7*(axisSlotRank k m i).val+j) 0

private theorem groupPrime_index_lt {k m : ℕ} (i : WangSlot k m) {j : ℕ} (hj : j<7) :
    7*(axisSlotRank k m i).val+j < (primeTable m (axisFallbackModuli k m)).length := by
  rw [(primeTable_spec m _ (axisFallbackModuli_bounded k m)).1,axisFallbackModuli_length]
  have := (axisSlotRank k m i).isLt
  omega

theorem groupPrime_spec {k m : ℕ} (i : WangSlot k m) {j : ℕ} (hj : j<7) :
    (groupPrime i j).Prime ∧ (axisFallbackCap m)^2 < groupPrime i j ∧
      groupPrime i j ≤ primeCap m (2*k*m) := by
  have h := (primeTable_spec m _ (axisFallbackModuli_bounded k m)).2.2.1
  rw [axisFallbackModuli_length] at h
  apply h
  unfold groupPrime
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (groupPrime_index_lt i hj)]
  exact List.getElem_mem _

private theorem groupPrime_index_eq {k m : ℕ} (i i' : WangSlot k m) {j j' : ℕ}
    (hj : j<7) (hj' : j'<7) (h : groupPrime i j = groupPrime i' j') :
    i = i' ∧ j = j' := by
  have hN := (primeTable_spec m _ (axisFallbackModuli_bounded k m)).2.1
  unfold groupPrime at h
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (groupPrime_index_lt i hj),
    List.getElem?_eq_getElem (groupPrime_index_lt i' hj')] at h
  have e := List.Nodup.getElem_inj_iff hN |>.mp h
  have er : (axisSlotRank k m i).val = (axisSlotRank k m i').val := by omega
  exact ⟨(axisSlotRank k m).injective (Fin.ext er),by omega⟩

private theorem groupPrime_compare {k m : ℕ} (i : WangSlot k m) {j j' : ℕ}
    (hj : j<j') (hj' : j'<7) :
    groupPrime i j < groupPrime i j' ∧
      groupPrime i j' % (axisFallbackPrime (i.1,i.2.2,false,false) *
        axisFallbackPrime (i.1,i.2.2,true,false)) =
      groupPrime i j % (axisFallbackPrime (i.1,i.2.2,false,false) *
        axisFallbackPrime (i.1,i.2.2,true,false)) := by
  have hlt : (axisSlotRank k m i).val < (axisFallbackModuli k m).length := by
    rw [axisFallbackModuli_length]
    exact (axisSlotRank k m i).isLt
  have h := (primeTable_spec m _ (axisFallbackModuli_bounded k m)).2.2.2 _ hlt _ _ hj hj'
  rwa [axisFallbackModuli_getD] at h

def labelIndex : Bool ⊕ RankedAxis.Marker → ℕ
  | .inl false => 5
  | .inl true => 6
  | .inr j => j

theorem labelIndex_lt (a : Bool ⊕ RankedAxis.Marker) : labelIndex a < 7 := by
  rcases a with (_ | _) | j
  · decide
  · decide
  · exact j.isLt.trans (by decide)

private theorem labelIndex_injective : Function.Injective labelIndex := by
  rintro (a | j) (a' | j') h
  · cases a <;> cases a' <;> simp_all [labelIndex]
  · have hj := j'.isLt
    cases a <;> simp [labelIndex] at h <;> omega
  · have hj := j.isLt
    cases a' <;> simp [labelIndex] at h <;> omega
  · exact congrArg Sum.inr (Fin.ext h)

def rankedPrime (k m : ℕ) : RankedPrime k m → ℕ
  | .inl (i,j) => groupPrime i (labelIndex j)
  | .inr i => axisFallbackPrime i

private theorem axisFallbackCap_ge (m : ℕ) : slotBasePrimeCap ≤ axisFallbackCap m :=
  threshold_le_slotSearchCap ..

private theorem axisFallbackCap_le_sq (m : ℕ) : axisFallbackCap m ≤ (axisFallbackCap m)^2 := by
  have hp := axisFallbackCap_ge m
  have h : 1 ≤ axisFallbackCap m := (by decide : 1 ≤ slotBasePrimeCap).trans hp
  simpa only [one_mul,pow_two] using Nat.mul_le_mul_right (axisFallbackCap m) h

private theorem rankedPrime_data {k m : ℕ} (i : RankedPrime k m) :
    (rankedPrime k m i).Prime ∧ slotBasePrimeCap < rankedPrime k m i := by
  rcases i with ⟨i,j⟩ | i
  · have h := groupPrime_spec i (labelIndex_lt j)
    exact ⟨h.1,((axisFallbackCap_ge m).trans (axisFallbackCap_le_sq m)).trans_lt h.2.1⟩
  · exact ⟨(axisFallbackPrime_spec i).1,(axisFallbackPrime_spec i).2.1⟩

private theorem rankedPrime_injective (k m : ℕ) : Function.Injective (rankedPrime k m) := by
  have hneq (i : WangSlot k m) (j : Bool ⊕ RankedAxis.Marker) (i' : AxisFallback m) :
      groupPrime i (labelIndex j) ≠ axisFallbackPrime i' := by
    exact ne_of_gt (((axisFallbackPrime_spec i').2.2.trans (axisFallbackCap_le_sq m)).trans_lt
      (groupPrime_spec i (labelIndex_lt j)).2.1)
  intro i i' h
  rcases i with ⟨i,j⟩ | i <;> rcases i' with ⟨i',j'⟩ | i'
  · obtain ⟨hi,hj⟩ := groupPrime_index_eq i i' (labelIndex_lt j) (labelIndex_lt j') h
    exact congrArg Sum.inl (Prod.ext hi (labelIndex_injective hj))
  · exact (hneq i j i' h).elim
  · exact (hneq i' j' i h.symm).elim
  · exact congrArg Sum.inr (axisFallbackPrime_injective _ h)

private theorem positive_block_counts {a b r : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hab : a ≠ b) (hr : a*b < r) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ r = u*a+v*b := by
  have hadd := Nat.add_le_mul ha.one_lt hb.one_lt
  have hmem : r-a-b ∈ AddSubmonoid.closure ({a,b} : Set ℕ) := by
    by_contra hnot
    have hF := (frobeniusNumber_pair ((Nat.coprime_primes ha hb).mpr hab)
      ha.one_lt hb.one_lt).2 hnot
    omega
  obtain ⟨u,v,huv⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp hmem
  simp only [smul_eq_mul] at huv
  refine ⟨u+1,v+1,by omega,by omega,?_⟩
  calc
    r = (r-a-b)+a+b := by omega
    _ = (u*a+v*b)+a+b := by rw [huv]
    _ = (u+1)*a+(v+1)*b := by ring

private theorem low_marker_budget {k m : ℕ} (i : WangSlot k m) (a : Bool) (j : RankedAxis.Marker) :
    let r := groupPrime i (labelIndex (.inl a))
    let b := groupPrime i j
    let p := axisFallbackPrime (i.1,i.2.2,a,false)
    b < r ∧ r % p = b % p := by
  have hlt : j.val < labelIndex (.inl a) := by
    have := j.isLt
    cases a <;> simp [labelIndex] <;> omega
  have h := groupPrime_compare i hlt (labelIndex_lt (.inl a))
  have hd : axisFallbackPrime (i.1,i.2.2,a,false) ∣
      axisFallbackPrime (i.1,i.2.2,false,false)*axisFallbackPrime (i.1,i.2.2,true,false) := by
    cases a
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left _ _
  exact ⟨h.1,(Nat.mod_mod_of_dvd _ hd).symm.trans
    ((congrArg (fun v : ℕ => v % axisFallbackPrime (i.1,i.2.2,a,false)) h.2).trans
      (Nat.mod_mod_of_dvd _ hd))⟩

noncomputable def parameters (k m : ℕ) : RankedAxisParameters k m where
  prime := rankedPrime k m
  prime_isPrime i := (rankedPrime_data i).1
  prime_injective := rankedPrime_injective k m
  coprime_arithmetic i := (FiniteCompiler.Effective.coprime_of_primeBound (fourValueOrder_pos 0)
    slotBasePrimeBound (rankedPrime_data i).1 (rankedPrime_data i).2).symm
  block_counts i a j := by
    let p := axisFallbackPrime (i.1,i.2.2,a,false)
    let r := groupPrime i (labelIndex (.inl a))
    cases j with
    | none =>
      let q := axisFallbackPrime (i.1,i.2.2,a,true)
      change ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ r = u*p+v*q
      refine positive_block_counts (axisFallbackPrime_spec _).1 (axisFallbackPrime_spec _).1 ?_ ?_
      · intro h
        have he := axisFallbackPrime_injective m h
        have hb := congrArg (fun x : AxisFallback m => x.2.2.2) he
        cases hb
      · have hp := Nat.mul_le_mul (axisFallbackPrime_spec (i.1,i.2.2,a,false)).2.2
          (axisFallbackPrime_spec (i.1,i.2.2,a,true)).2.2
        exact (hp.trans_eq (pow_two _).symm).trans_lt (groupPrime_spec i (labelIndex_lt (.inl a))).2.1
    | some j =>
      let b := groupPrime i j
      change ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ r = u*p+v*b
      obtain ⟨hlt,hmod⟩ := low_marker_budget i a j
      change b < r at hlt
      change r % p = b % p at hmod
      have h₁ := Nat.mod_add_div b p
      have h₂ := Nat.mod_add_div r p
      rw [hmod,mul_comm p (r/p)] at h₂
      rw [mul_comm p (b/p)] at h₁
      have hd : b/p < r/p := by
        by_contra! he
        have := Nat.mul_le_mul_right p he
        omega
      refine ⟨r/p-b/p,1,by omega,by decide,?_⟩
      rw [Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right p hd.le
      omega


theorem parameters_fallback_le (k m : ℕ) (i : AxisFallback m) :
    (parameters k m).fallback i ≤ axisFallbackCap m :=
  (axisFallbackPrime_spec i).2.2

theorem parameters_prime_le (k m : ℕ) (i : RankedPrime k m) :
    (parameters k m).prime i ≤ primeCap m (2*k*m) := by
  rcases i with ⟨i,j⟩ | i
  · exact (groupPrime_spec i (labelIndex_lt j)).2.2
  · exact ((axisFallbackPrime_spec i).2.2.trans (axisFallbackCap_le_sq m)).trans (primeCap_square_le ..)

theorem parameters_base_le (m count : ℕ) : slotBasePrimeCap ≤ primeCap m count :=
  ((axisFallbackCap_ge m).trans (axisFallbackCap_le_sq m)).trans (primeCap_square_le ..)


def primeAt (k m i j : ℕ) : ℕ :=
  (primeTable m (axisFallbackModuli k m)).getD (7*i+j) 0

@[fun_prop] theorem primeAt_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => primeAt p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : Primrec (fun p : ℕ × ℕ => primeTable p.2 (axisFallbackModuli p.1 p.2)) :=
    primeTable_primrec.comp (Primrec.snd.pair axisFallbackModuli_primrec)
  exact (Primrec.list_getD 0).comp (h.comp
    (show Primrec (fun p : ℕ × ℕ × ℕ × ℕ => (p.1,p.2.1)) by fun_prop)) (by fun_prop)

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
