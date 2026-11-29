import TranslationTiling.Compiler.AxisSlotLogBound
import TranslationTiling.FiniteCompiler.Effective.RankedAxisPrimes
import TranslationTiling.FiniteCompiler.Effective.RankedAxisWords

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed AxisParameters
open FiniteCompiler.SharedCoordinates FiniteCompiler.Effective FiniteCompiler
set_option maxRecDepth 20000
attribute [local irreducible] axisFallbackCap slotSearchCap

def rankedRadius (P m : ℕ) := max (fourValueRadius 0) (P^(11*m))

theorem rankedPrimeCap_scale (m S : ℕ) {u g l : ℝ} (hg : 48 ≤ g)
    (hU : 100000 ≤ u) (hu : Real.logb 2 u = g) (hl : Real.logb 2 g = l) (hl8 : l ≤ g/8)
    (hS : (S:ℝ) ≤ 0.521*u) (hA : 144*(axisFallbackCap m : ℝ)^2 ≤ u) :
    (RankedAxisParameters.primeCap m S : ℝ) ≤ 5.4*u*g := by
  let J := 7*S+7*(axisFallbackCap m)^2+16
  let h := Nat.log 2 J+1
  let j := Nat.log 2 h+1
  have hJ0 : 0 < J := by dsimp [J]; omega
  have hh0 : 0 < h := by dsimp [h]; omega
  have hJ : (J:ℝ) ≤ 3.696*u := by
    dsimp only [J]
    push_cast
    linarith only [hS,hA,hU]
  have hh : (h:ℝ) ≤ g+3 := by
    have ha := (lg_natLog_le hJ0).trans (lg_mono (by exact_mod_cast hJ0)
      (hJ.trans (by linarith : 3.696*u ≤ 4*u)))
    rw [Real.logb_mul (by norm_num) (by linarith : u ≠ 0),hu,
      show Real.logb 2 4 = 2 by rw [← show (2:ℝ)^2=4 by norm_num,lg_two_pow]; norm_num] at ha
    dsimp only [h]
    push_cast
    linarith only [ha]
  have hj : (j:ℝ) ≤ l+1.1 := by
    have ht := lg_tangent (a := g) (by linarith : 0 < g) (show 0 < (h:ℝ) by exact_mod_cast hh0)
    rw [hl] at ht
    have hf : (h:ℝ)/g-1 ≤ 1/16 := by
      have hq : (h:ℝ)/g ≤ 17/16 := (div_le_iff₀ (by linarith : 0<g)).mpr (by linarith)
      linarith only [hq]
    have hq : ((h:ℝ)/g-1)/Real.log 2 ≤ 0.1 :=
      (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith [Real.log_two_gt_d9])
    dsimp only [j]
    push_cast
    linarith only [ht,hq,lg_natLog_le hh0]
  have hF : (h:ℝ)+2*j+4 ≤ (5.4/3.696)*g := by linarith only [hh,hj,hl8,hg]
  unfold RankedAxisParameters.primeCap
  change (↑(J*(h+2*j+4)):ℝ) ≤ _
  push_cast
  have hh := mul_le_mul hJ hF (by positivity : 0 ≤ (h:ℝ)+2*j+4) (by linarith : 0 ≤ 3.696*u)
  nlinarith only [hh]

theorem rankedRadius_log_bound (P m : ℕ) {u g : ℝ} (hg : 48 ≤ g)
    (hm : (m:ℝ)+1 ≤ g^2) (hP0 : 0 < P)
    (hP : Real.logb 2 (P:ℝ) ≤ 1.18*g)
    (hu : 1000*g^3 ≤ u) :
    2*Real.logb 2 ((rankedRadius P m : ℝ)+1) ≤ 0.026*u := by
  let H := rankedRadius P m
  have hc : fourValueRadius 0 ≤ 2^68 := by decide
  have hp : (P:ℝ)^ (11*m) ≤ (P:ℝ)^(11*(m+1)) :=
    pow_le_pow_right₀ (by exact_mod_cast hP0) (Nat.mul_le_mul_left _ (Nat.le_succ m))
  have hh : (H:ℝ) ≤ max ((2:ℝ)^68) ((P:ℝ)^(11*(m+1))) := by
    unfold H rankedRadius
    push_cast
    exact max_le_max (by exact_mod_cast hc) hp
  have hpos : 1 ≤ H := (by decide : 1 ≤ fourValueRadius 0).trans (le_max_left ..)
  have h1 : Real.logb 2 (H:ℝ) ≤ 12.98*g^3 := by
    rcases max_cases ((2:ℝ)^68) ((P:ℝ)^(11*(m+1))) with ⟨ha,-⟩ | ⟨ha,-⟩
    · have h := lg_mono (by exact_mod_cast hpos) (hh.trans_eq ha)
      rw [lg_two_pow] at h
      have hg' : (48:ℝ)^3 ≤ g^3 := pow_le_pow_left₀ (by norm_num) hg _
      exact h.trans (by norm_num at hg' ⊢; linarith only [hg'])
    · have h := lg_mono (by exact_mod_cast hpos) (hh.trans_eq ha)
      rw [Real.logb_pow] at h
      push_cast at h
      have ha' := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ 11*((m:ℝ)+1) by positivity)
      have hb' := mul_le_mul_of_nonneg_right hm (show 0 ≤ 12.98*g by linarith)
      nlinarith only [h,ha',hb']
  have hz : (0:ℝ) < H := by exact_mod_cast hpos
  have h2 := lg_mono (by positivity : 0 < (H:ℝ)+1) (show (H:ℝ)+1 ≤ 2*H by exact_mod_cast
    (show H+1 ≤ 2*H by omega))
  rw [Real.logb_mul (by norm_num) hz.ne', Real.logb_self_eq_one (by norm_num)] at h2
  have hg' : (48:ℝ)^3 ≤ g^3 := pow_le_pow_left₀ (by norm_num) hg _
  exact by linarith only [h1,h2,hu,hg']


open FiniteCompiler in
theorem rankedStack_log_bound {P X : ℕ} {u g : ℝ} (hX : 1 ≤ X) (hP : P ≤ X)
    (hg : 48 ≤ g) (hu : Real.logb 2 u = g) (hbig : 1000*g^3 ≤ u)
    (hx : Real.logb 2 (X:ℝ) ≤ 2.522*u) :
    Real.logb 2 (reservedCap X P:ℝ) ≤ 5.045*u := by
  have hXp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hg2 : (48:ℝ)^2 ≤ g^2 := pow_le_pow_left₀ (by norm_num) hg _
  have hg3 : (48:ℝ)*g^2 ≤ g^3 := by nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg g)]
  have hgg : g ≤ g^2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ g) (by linarith : 0 ≤ g-1)]
  have hu0 : 0 < u := by linarith only [hbig,hg3,hg2]
  have hD : (Stacking.differenceLog X:ℝ) ≤ 3*u := by
    unfold Stacking.differenceLog
    have h := lg_natLog_le (show 0 < 2*X by omega)
    push_cast at h ⊢
    rw [Real.logb_mul (by norm_num) hXp.ne',Real.logb_self_eq_one (by norm_num)] at h
    linarith only [h,hx,hbig,hg3,hg2]
  have hQ : (reservedCap X P:ℝ) ≤ (2:ℝ)^8*(X:ℝ)^2*u := by
    have hp : (P:ℝ) ≤ X := by exact_mod_cast hP
    have ht := mul_le_mul_of_nonneg_left hD (show (0:ℝ)≤40*(X:ℝ)^2 by positivity)
    have hx2 : (X:ℝ) ≤ (X:ℝ)^2 := by nlinarith only [mul_nonneg hXp.le (sub_nonneg.mpr hX1)]
    have hr := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ u by linarith only [hbig,hg3,hg2]) (sq_nonneg (X:ℝ))
    unfold reservedCap reservedThreshold
    push_cast
    norm_num
    nlinarith only [hp,ht,hx2,hr,hX1]
  have h := lg_mono (show 0 < (reservedCap X P:ℝ) by unfold reservedCap reservedThreshold; positivity) hQ
  rw [Real.logb_mul (by positivity) hu0.ne',Real.logb_mul (by positivity) (by positivity),
    lg_two_pow,Real.logb_pow,hu] at h
  norm_num at h
  linarith only [h,hx,hbig,hg2,hg3,hgg]

/-- The decimal rounds up the leading term for the fifteen-state alphabet. -/
theorem ranked_coefficient_le_decimal : 18 / Real.logb 2 15 ≤ (4.607245 : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1/16) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  have hlow := (abs_le.mp h).1
  have h15 : Real.log 15 = 4 * Real.log 2 + Real.log (15/16) := by
    rw [show (15:ℝ) = 2^4*(15/16) by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [Real.logb,div_div_eq_mul_div,mul_comm,div_le_iff₀ (Real.log_pos (by norm_num)),h15]
  linarith [Real.log_two_gt_d9]

def rankedDigits (n m : ℕ) :=
  max 1 (Nat.clog (RankedAxis.radix m (RankedAxis.peakWeight m)) n)

theorem ranked_radix_one_lt {m : ℕ} (hm : 0 < m) :
    1 < RankedAxis.radix m (RankedAxis.peakWeight m) := by
  have he : 3*m+1 < 15^m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    clear hm
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  by_contra! hf
  have he' := Nat.mul_le_mul_left (3*m+1) hf
  exact he.not_ge ((RankedAxis.pow_le_peak m).trans (he'.trans_eq (Nat.mul_one _)))

theorem ranked_digit_log_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (((rankedDigits n m)-1 : ℕ) : ℝ) *
      (m * Real.logb 2 15 - Real.logb 2 (3*(m:ℝ)+1)) ≤ Real.logb 2 (n : ℝ) := by
  let D := RankedAxis.radix m (RankedAxis.peakWeight m)
  let d := rankedDigits n m-1
  have hD : 1 < D := ranked_radix_one_lt hm
  have hd : d = Nat.clog D n-1 := by unfold d rankedDigits D; omega
  have hp : D^d ≤ n := by
    by_cases h : 1 < n
    · rw [hd]
      exact (Nat.pow_pred_clog_lt_self hD h).le
    · have he : n = 1 := by omega
      simp [hd,he]
  have hpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hl := lg_mono (pow_pos hpos d) (show (D : ℝ)^d ≤ n by exact_mod_cast hp)
  rw [Real.logb_pow] at hl
  have hradix : m * Real.logb 2 15 - Real.logb 2 (3*(m:ℝ)+1) ≤ Real.logb 2 (D : ℝ) := by
    have he : (15:ℝ)^m ≤ (3*(m:ℝ)+1)*(D:ℝ) := by exact_mod_cast RankedAxis.pow_le_peak m
    have h := lg_mono (by positivity : 0 < (15:ℝ)^m) he
    rw [Real.logb_pow,Real.logb_mul (by positivity) hpos.ne'] at h
    linarith only [h]
  exact (mul_le_mul_of_nonneg_left hradix (Nat.cast_nonneg d)).trans hl

theorem ranked_factor_count {n m : ℕ} (hn : 0 < n) (hmnat : 0 < m)
    {G U L : ℝ} (hg : 48 ≤ G) (hL : 5.5 ≤ L) (hu : 0 ≤ U)
    (hmlo : (2/3:ℝ)*G*L ≤ (m:ℝ))
    (hmhi : (m:ℝ) ≤ G*L) (hLg : L ≤ G/8) (hLdef : Real.logb 2 G = L)
    (hU : Real.logb 2 (n:ℝ) ≤ U) (hUbig : 1000*G^3 ≤ U) :
    let S := 2*(rankedDigits n m : ℝ)*(m:ℝ)
    let c := 18/Real.logb 2 15
    S ≤ 0.521*U ∧ 9*S ≤ c*U+(3.28/G)*U+18*(m:ℝ) := by
  let M : ℝ := m
  let k := (rankedDigits n m : ℝ)
  let j : ℝ := ((rankedDigits n m-1 : ℕ) : ℝ)
  let rate := Real.logb 2 15
  let f := (Real.logb 2 (3*M+1))/M
  let c := 18/rate
  have hm : 0 < M := Nat.cast_pos.mpr hmnat
  have hg0 : 0 < G := by linarith
  have hrate : 3.9 ≤ rate := by
    have hpow : (2:ℕ)^39 ≤ (15:ℕ)^10 := by decide +kernel
    have h := lg_lower (a:=39) (b:=10) (x:=15) (by decide) (by exact_mod_cast hpow) (by norm_num)
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hm1 : 1 ≤ M := Nat.one_le_cast.mpr hmnat
  have hf0 : 0 ≤ f := div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) hm.le
  have hm2 : M+1 ≤ G^2 := by
    have h := mul_le_mul_of_nonneg_left hLg hg0.le
    change M ≤ G*L at hmhi
    nlinarith only [h,hmhi,show G^2 ≥ 48^2 from pow_le_pow_left₀ (by norm_num) hg 2]
  have hlogL : Real.logb 2 L ≤ 0.45*L := by
    have hh := lg_tangent (a := 5.5) (by norm_num) (show 0 < L by linarith)
    have ha : Real.logb 2 5.5 ≤ 99/40 := by
      have hb := lg_mono (by positivity : (0:ℝ) < (5.5:ℝ)^40)
        (show (5.5:ℝ)^40 ≤ (2:ℝ)^(99:ℕ) by norm_num)
      rw [Real.logb_pow,lg_two_pow] at hb
      norm_num at hb
      linarith only [hb]
    have hs : (L/5.5-1)/Real.log 2 ≤ 0.45*(L-5.5) := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      have h := mul_le_mul_of_nonneg_left (show (1:ℝ)/5.5 ≤ 0.45*Real.log 2 by
        linarith [Real.log_two_gt_d9]) (show 0 ≤ L-5.5 by linarith)
      calc
        L/5.5-1 = (L-5.5)*(1/5.5) := by ring
        _ ≤ _ := h.trans_eq (by ring)
    linarith only [hh,ha,hs]
  have hlog := lg_mono hm hmhi
  rw [Real.logb_mul hg0.ne' (by linarith : L ≠ 0),hLdef] at hlog
  have hlogs : Real.logb 2 (3*M+1) ≤ 2+L+Real.logb 2 L := by
    have hh := lg_mono (by linarith : 0 < 3*M+1) (show 3*M+1 ≤ 4*M by linarith)
    rw [Real.logb_mul (by norm_num) hm.ne',show Real.logb 2 4 = 2 by
      rw [← show (2:ℝ)^2 = 4 by norm_num,lg_two_pow]; norm_num] at hh
    linarith only [hh,hlog]
  have hf : f ≤ 2.73/G := by
    have h := mul_le_mul_of_nonneg_right (show Real.logb 2 (3*M+1) ≤
      2.73*((2/3:ℝ)*L) by linarith only [hlogs,hlogL,hL]) hg0.le
    have hh := mul_le_mul_of_nonneg_left hmlo (show (0:ℝ) ≤ 2.73 by norm_num)
    exact (div_le_div_iff₀ hm hg0).mpr (by linarith only [h,hh])
  have hfe : f ≤ 0.057 := hf.trans ((div_le_iff₀ hg0).mpr (by linarith))
  have hratef : 3.843 ≤ rate-f := by linarith
  have hratef0 : 0 < rate-f := by linarith
  have hcap := ranked_digit_log_bound hn hmnat
  change j*(M*rate-(Real.logb 2 (3*M+1))) ≤ _ at hcap
  have hfrac : M*f = Real.logb 2 (3*M+1) := by
    change M*((Real.logb 2 (3*M+1))/M) = _
    field_simp
  have hmain : j*M*(rate-f) ≤ U := by
    have h : j*M*(rate-f) = j*(M*rate-(Real.logb 2 (3*M+1))) := by
      rw [← hfrac]
      ring
    rw [h]
    exact hcap.trans hU
  have hposj : 0 ≤ j := by dsimp [j]; positivity
  have hsub : j*M ≤ U/(rate-f) := (le_div_iff₀ hratef0).mpr hmain
  have hk : k = j+1 := by
    have h : rankedDigits n m = (rankedDigits n m-1)+1 := by
      have h₁ : 1 ≤ rankedDigits n m := le_max_left ..
      omega
    simpa only [k,j,Nat.cast_add,Nat.cast_one] using congrArg (fun p : ℕ => (p:ℝ)) h
  have hmU : 2*M ≤ U/24000 := by
    have hg' : 48*G^2 ≤ G^3 := by nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg G)]
    nlinarith only [hm2, hg',hUbig, show (0:ℝ) ≤ G^2 by positivity]
  have hfrac' : U/(rate-f) ≤ U/3.843 := by
    apply (div_le_div_iff₀ hratef0 (by norm_num)).mpr
    exact mul_le_mul_of_nonneg_left hratef hu
  have hc : c ≤ 4.608 := ranked_coefficient_le_decimal.trans (by norm_num)
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) (by linarith)
  have herror : c*f/(rate-f) ≤ 3.28/G := by
    apply (div_le_div_iff₀ hratef0 hg0).mpr
    have h1 : f*G ≤ 2.73 := (le_div_iff₀ hg0).mp hf
    have h2 : c*(f*G) ≤ 4.608*2.73 := mul_le_mul hc h1 (mul_nonneg hf0 hg0.le) (by norm_num)
    nlinarith only [h2,hratef]
  have hident : 18*U/(rate-f) = c*U+(c*f/(rate-f))*U := by
    dsimp only [c]
    field_simp [show rate ≠ 0 by linarith,hratef0.ne']
    ring
  change 2*k*M ≤ 0.521*U ∧ 9*(2*k*M) ≤ c*U+(3.28/G)*U+18*M
  rw [hk]
  constructor
  · have hv : U/3.843 = (1/3.843)*U := by ring
    rw [hv] at hfrac'
    nlinarith only [hsub.trans hfrac',hmU,hu]
  · calc
      _ ≤ 18*(U/(rate-f))+18*M := by linarith only [hsub]
      _ = c*U+(c*f/(rate-f))*U+18*M := by rw [← hident]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right herror hu]

end TranslationTiling.Compiler.Size
