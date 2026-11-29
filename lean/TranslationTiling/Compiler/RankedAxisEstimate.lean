import TranslationTiling.Compiler.RankedAxisLogEstimates

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed AxisParameters
open FiniteCompiler.SharedCoordinates FiniteCompiler.Effective FiniteCompiler
open scoped BigOperators
set_option maxRecDepth 20000
attribute [local irreducible] axisFallbackCap slotSearchCap

def rankedDeckCap (k m d : ℕ) :=
  let S := 2*k*m
  3000+20*(2*S+8*m)+2*S+(5*S+4*m)*(21+2*S+8*m+k)+2*k*5^m+72*d^2*2^S

def rankedEstimate (k m : ℕ) :=
  let S := 2*k*m
  let P := RankedAxisParameters.primeCap m S
  let d := RankedAxis.radix m (RankedAxis.peakWeight m)^k
  let X := SlotParameters.stackTestCap P (rankedDeckCap k m d)
  10^32*order (fourValueLayout 0)*(P^(9*S)*(axisFallbackCap m)^(8*m))*
    reservedCap X P*(rankedRadius P m+1)^2

theorem rankedFallbackCap_pos (m : ℕ) : 0 < axisFallbackCap m := by
  rw [axisFallbackCap]
  exact (by decide : 0 < SlotParameters.slotBasePrimeCap).trans_le (threshold_le_slotSearchCap ..)

theorem rankedPrimeCap_pos (m S : ℕ) : 0 < RankedAxisParameters.primeCap m S :=
  (Nat.pow_pos (rankedFallbackCap_pos m)).trans_le (RankedAxisParameters.primeCap_square_le m S)

private theorem ranked_capacity_upper {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (RankedAxis.radix m (RankedAxis.peakWeight m))^rankedDigits n m ≤ n*15^m := by
  let D := RankedAxis.radix m (RankedAxis.peakWeight m)
  let k := rankedDigits n m
  have hD := ranked_radix_one_lt hm
  have h₁ : D^(k-1) ≤ n := by
    have hk : k-1 = Nat.clog D n-1 := by unfold k rankedDigits D; omega
    by_cases h : 1 < n
    · rw [hk]
      exact (Nat.pow_pred_clog_lt_self hD h).le
    · have hn₁ : n = 1 := by omega
      simp [hk,hn₁]
  have h := RankedAxis.radix_le m (RankedAxis.peakWeight m)
  have hk : 0 < k := (by decide : 0 < 1).trans_le (le_max_left ..)
  change D^k ≤ _
  calc
    _ = D^(k-1)*D := by rw [← pow_succ]; congr 1; omega
    _ ≤ _ := Nat.mul_le_mul h₁ h


theorem rankedDeck_log_bound {n m P : ℕ} (hn : 4 ≤ n) (hm0 : 0 < m)
    {u g : ℝ} (hg : 48 ≤ g) (hU : u = Real.logb 2 ((n:ℝ)+4)) (hu : Real.logb 2 u = g)
    (hbig : 1000*g^3 ≤ u)
    (hS : (↑(2*rankedDigits n m*m) : ℝ) ≤ 0.521*u)
    (hm : (m:ℝ)+1 ≤ g^2) (hP0 : 0 < P) (hP : Real.logb 2 (P:ℝ) ≤ 1.18*g) :
    let k := rankedDigits n m
    let X := SlotParameters.stackTestCap P
      (rankedDeckCap k m ((RankedAxis.radix m (RankedAxis.peakWeight m))^k))
    Real.logb 2 (X:ℝ) ≤ 2.522*u := by
  let k := rankedDigits n m
  let S := 2*k*m
  let D := (RankedAxis.radix m (RankedAxis.peakWeight m))^k
  let x : ℝ := (n:ℝ)+4
  have hx : 0 < x := by dsimp [x]; positivity
  have hx2 : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hg2 : (48:ℝ)^2 ≤ g^2 := pow_le_pow_left₀ (by norm_num) hg _
  have hg3 : 48*g^2 ≤ g^3 := by nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg g)]
  have hgg : g ≤ g^2 := by nlinarith only [mul_nonneg (by linarith : 0 ≤ g) (by linarith : 0 ≤ g-1)]
  have hu64 : 64 ≤ u := by linarith only [hbig,hg3,hg2]
  have hu0 : 0 < u := by linarith
  have hk : 1 ≤ k := le_max_left ..
  have hks : (2:ℝ)*k ≤ S := by
    exact_mod_cast Nat.le_mul_of_pos_right (2*k) hm0
  have hms : (m:ℝ) ≤ S := by
    exact_mod_cast Nat.le_mul_of_pos_left m (Nat.mul_pos (by decide) (by omega : 0<k))
  have hSu : (S:ℝ) ≤ u := hS.trans (by linarith)
  have hku : (k:ℝ) ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmu : (m:ℝ) ≤ u := hms.trans hSu
  change u = Real.logb 2 x at hU
  have hlog {y : ℝ} (hy : 0 < y) (hh : Real.logb 2 y ≤ u) : y ≤ x :=
    (Real.logb_le_logb (by norm_num) hy hx).mp (hh.trans_eq hU)
  have hpoly : (↑(3000+20*(2*S+8*m)+2*S+(5*S+4*m)*(21+2*S+8*m+k)) : ℝ) ≤ 2048*u^2 := by
    push_cast
    have h₁ : 20*(2*(S:ℝ)+8*m)+2*S ≤ 202*u := by linarith
    have h₂ : (5*(S:ℝ)+4*m)*(21+2*S+8*m+k) ≤ 108*u^2 := by
      have hl : 5*(S:ℝ)+4*m ≤ 9*u := by linarith
      have hr : 21+2*(S:ℝ)+8*m+k ≤ 12*u := by linarith
      convert mul_le_mul hl hr (by positivity) (by linarith : 0 ≤ 9*u) using 1
      ring
    have hh : u ≤ u^2 := by nlinarith only [mul_nonneg hu0.le (show 0 ≤ u-1 by linarith)]
    have hh' : (64:ℝ)^2 ≤ u^2 := pow_le_pow_left₀ (by norm_num) hu64 _
    nlinarith only [h₁,h₂,hh,hh']
  have hpolyx : 2048*u^2 ≤ x := by
    apply hlog (by positivity)
    rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_pow,hu,
      show Real.logb 2 2048=11 by rw [← show (2:ℝ)^11=2048 by norm_num,lg_two_pow]; norm_num]
    norm_num
    linarith only [hbig,hg3,hg2,hgg]
  have hax : (2*(k:ℝ))*(5:ℝ)^m ≤ x := by
    refine (mul_le_mul_of_nonneg_right (hks.trans hSu) (by positivity)).trans (hlog (by positivity) ?_)
    rw [Real.logb_mul hu0.ne' (by positivity),Real.logb_pow,hu]
    have h5 : Real.logb 2 5 ≤ 3 := by
      have hh := lg_mono (by norm_num : (0:ℝ)<5) (show (5:ℝ) ≤ 2^(3:ℕ) by norm_num)
      rwa [lg_two_pow] at hh
    linarith only [hbig,hg3,hg2,hgg,hm,mul_le_mul_of_nonneg_left h5
      (Nat.cast_nonneg (α := ℝ) m)]
  have hD : (D:ℝ) ≤ (n:ℝ)*(15:ℝ)^m := by
    exact_mod_cast ranked_capacity_upper (by omega : 0 < n) hm0
  let Z := x^2*(2:ℝ)^(8*m+S+8)
  have hguard : 72*(D:ℝ)^2*(2:ℝ)^S ≤ Z/2 := by
    have hd : (D:ℝ) ≤ x*(2:ℝ)^(4*m) := by
      refine hD.trans (mul_le_mul ?_ ?_ (by positivity) hx.le)
      · dsimp [x]; linarith
      · rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (D:ℝ)) hd 2)
        (by norm_num : (0:ℝ) ≤ 72)) (by positivity : (0:ℝ) ≤ 2^S)
    have he : (x*(2:ℝ)^(4*m))^2 = x^2*(2:ℝ)^(8*m) := by
      rw [mul_pow,← pow_mul,show 4*m*2 = 8*m by omega]
    rw [he] at h
    have hz : Z = 256*x^2*(2:ℝ)^(8*m)*(2:ℝ)^S := by
      unfold Z
      rw [pow_add,pow_add]
      norm_num
      ring
    rw [hz]
    nlinarith only [h,show (0:ℝ) ≤ x^2*(2:ℝ)^(8*m)*(2:ℝ)^S by positivity]
  have hxZ : 2*x ≤ Z/2 := by
    have hz : (2:ℝ) ≤ 2^(8*m+S+8) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤8*m+S+8 by omega)
    have h := mul_le_mul_of_nonneg_left hz (sq_nonneg x)
    dsimp [Z]
    nlinarith only [h,mul_nonneg hx.le (sub_nonneg.mpr hx2)]
  have hdc : (rankedDeckCap k m D : ℝ) ≤ Z := by
    unfold rankedDeckCap
    dsimp only
    push_cast
    have hp := hpoly.trans hpolyx
    push_cast at hp
    have he : (S:ℝ) = 2*(k:ℝ)*(m:ℝ) := by unfold S; push_cast; rfl
    rw [he] at hp
    exact (add_le_add (add_le_add hp hax) hguard).trans (by linarith only [hxZ])
  have hp : (P:ℝ) ≤ x := by
    apply hlog (by exact_mod_cast hP0)
    linarith only [hP,hbig,hg3,hg2,hgg]
  have hw : (2313:ℝ) ≤ x := by
    refine (by norm_num : (2313:ℝ) ≤ 2^(12:ℕ)).trans (hlog (by positivity) ?_)
    rw [lg_two_pow]
    norm_num
    linarith only [hu64]
  have hxz : x ≤ Z := by linarith only [hxZ,hx]
  have hX : (SlotParameters.stackTestCap P (rankedDeckCap k m D) : ℝ) ≤ Z := by
    unfold SlotParameters.stackTestCap
    rw [Nat.cast_max,Nat.cast_max]
    exact max_le (hw.trans hxz) (max_le (hp.trans hxz) hdc)
  have hb := lg_mono (show 0 < (SlotParameters.stackTestCap P (rankedDeckCap k m D) : ℝ) by
    exact_mod_cast ((by decide : 0 < 2313).trans_le (le_max_left ..))) hX
  unfold Z at hb
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,lg_two_pow,← hU] at hb
  push_cast at hb
  change (↑S : ℝ) ≤ 0.521*u at hS
  linarith only [hb,hS,hm,hbig,hg3,hg2]

theorem rankedEstimate_log {n : ℕ} (hn : 4 ≤ n) (hb : 48 ≤ axisInputLog n) :
    let t := axisLengthParameter n
    let u := Real.logb 2 ((n:ℝ)+4)
    let g := Real.logb 2 u
    let l := Real.logb 2 g
    Real.logb 2 (rankedEstimate (rankedDigits n (7*t)) (7*t) : ℝ) ≤
      u*(4.607245*(g+l)+21) := by
  let t := axisLengthParameter n
  let k := rankedDigits n (7*t)
  let m := 7*t
  let S := 2*k*m
  let A := axisFallbackCap m
  let P := RankedAxisParameters.primeCap m S
  let H := rankedRadius P m
  let X := SlotParameters.stackTestCap P (rankedDeckCap k m ((RankedAxis.radix m (RankedAxis.peakWeight m))^k))
  let Q := reservedCap X P
  let u := Real.logb 2 ((n:ℝ)+4)
  let g := Real.logb 2 u
  let l := Real.logb 2 g
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left ..)
  obtain ⟨hg,_,hmlo,hmhi⟩ := axis_width_bounds n hn hb
  change 48 ≤ g at hg
  have hg' : (48:ℝ)^3 ≤ g^3 := pow_le_pow_left₀ (by norm_num) hg _
  obtain ⟨hfb,hug⟩ := axis_fallback_room n hn hb
  change 144*(A:ℝ)^2 ≤ u at hfb
  change 1000*g^3 ≤ u at hug
  have hu : 100000 ≤ u := by linarith only [hug,hg']
  have hpos : 0 ≤ u := by linarith
  obtain ⟨hl,hL⟩ := axis_log_remainders (g := g) (l := l) rfl hg
  have hₙ : Real.logb 2 (n:ℝ) ≤ u := lg_mono (by exact_mod_cast (show 0 < n by omega)) (by linarith)
  obtain ⟨hS,hcount⟩ := ranked_factor_count (by omega : 0 < n) (show 0 < m by dsimp [m]; omega) hg hl hpos
    (by simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using hmlo)
    (by simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using hmhi) hL
    (show Real.logb 2 g=l from rfl) hₙ hug
  have hSu : (S:ℝ) ≤ 0.521*u := by simpa only [S,m,k,Nat.cast_mul,Nat.cast_ofNat] using hS
  have hP0 := rankedPrimeCap_pos m S
  have hA0 := rankedFallbackCap_pos m
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA0
  have hpr : (P:ℝ) ≤ 5.4*u*g := rankedPrimeCap_scale m S hg hu rfl rfl hL hSu hfb
  have hcst : Real.logb 2 5.4 ≤ 2.5 := by
    have he := lg_mono (by positivity : 0 < (5.4:ℝ)^2)
      (show (5.4:ℝ)^2 ≤ (2:ℝ)^5 by norm_num)
    rw [Real.logb_pow,lg_two_pow] at he
    norm_num at he
    linarith only [he]
  have hlgP := lg_mono (by exact_mod_cast hP0) hpr
  rw [Real.logb_mul (by positivity) (by linarith : g ≠ 0),
    Real.logb_mul (by norm_num) (by linarith : u ≠ 0)] at hlgP
  change Real.logb 2 (P:ℝ) ≤ Real.logb 2 5.4+g+l at hlgP
  have hplog : Real.logb 2 (P:ℝ) ≤ g+l+2.5 := by linarith only [hlgP,hcst]
  have hplog' : Real.logb 2 (P:ℝ) ≤ 1.18*g := by linarith only [hplog,hg,hL]
  have hlogA : Real.logb 2 (A:ℝ) ≤ g := by
    have hAr : (A:ℝ) ≤ u := by
      have h := mul_nonneg (show (0:ℝ) ≤ A by positivity) (sub_nonneg.mpr ha)
      nlinarith only [h,hfb,show (0:ℝ) ≤ (A:ℝ)^2 by positivity]
    exact lg_mono (by linarith) hAr
  have hmreal : (m:ℝ) ≤ g*l := by simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using hmhi
  have hm2 : (m:ℝ)+1 ≤ g^2 := by
    have hh := mul_le_mul_of_nonneg_left hL (show 0 ≤ g by linarith)
    have hgg : (48:ℝ)^2 ≤ g^2 := pow_le_pow_left₀ (by norm_num) hg _
    nlinarith only [hmreal,hh,hgg]
  have hmg : (m:ℝ)*g ≤ g^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm2 (show 0 ≤ g by linarith),show 0 ≤ g by linarith]
  have hAlog : 8*(m:ℝ)*Real.logb 2 (A:ℝ) ≤ 0.008*u := by
    nlinarith only [mul_le_mul_of_nonneg_left hlogA (show 0 ≤ 8*(m:ℝ) by positivity), hmg,hug]
  have hH : 2*Real.logb 2 ((H:ℝ)+1) ≤ 0.026*u :=
    rankedRadius_log_bound P m hg hm2 hP0 hplog' hug
  have hX : Real.logb 2 (X:ℝ) ≤ 2.522*u :=
    rankedDeck_log_bound hn (show 0 < m by dsimp [m]; omega) hg rfl rfl hug hSu hm2 hP0 hplog'
  have hX1 : 1 ≤ X := (by decide : 1 ≤ 2313).trans (le_max_left ..)
  have hPX : P ≤ X := (le_max_left ..).trans (le_max_right ..)
  have hQ : Real.logb 2 (Q:ℝ) ≤ 5.045*u := rankedStack_log_bound hX1 hPX hg rfl hug hX
  let c := 18/Real.logb 2 15
  have hc : c ≤ (4.607245:ℝ) := ranked_coefficient_le_decimal
  have hc5 : c ≤ 4.608 := hc.trans (by norm_num)
  have hs' : 9*(S:ℝ) ≤ c*u+(3.28/g)*u+18*(m:ℝ) := by
    simpa only [S,m,k,Nat.cast_mul,Nat.cast_ofNat,c] using hcount
  have hf : (3.28/g)*Real.logb 2 (P:ℝ) ≤ 3.28*1.18 := by
    have hh := mul_le_mul_of_nonneg_left hplog' (show 0 ≤ 3.28/g by positivity)
    have he : 3.28/g*(1.18*g)=3.28*1.18 := by field_simp [show g ≠ 0 by linarith]
    exact hh.trans_eq he
  have hr : 18*(m:ℝ)*Real.logb 2 (P:ℝ) ≤ 0.022*u := by
    have hh := mul_le_mul_of_nonneg_left hplog' (show 0 ≤ 18*(m:ℝ) by positivity)
    nlinarith only [hh,hmg,hug,show (0:ℝ) ≤ g^3 by positivity]
  have hp0 : 0 ≤ Real.logb 2 (P:ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hP0)
  have hbig := mul_le_mul_of_nonneg_right hs' hp0
  have hf' := mul_le_mul_of_nonneg_right hf hpos
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ u*(g+l) by positivity)
  have hc'' := mul_le_mul_of_nonneg_right hc5 hpos
  have hc0 : 0 ≤ c := div_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
  have hclead := mul_le_mul_of_nonneg_left hplog (mul_nonneg hc0 hpos)
  have hsum : 9*(S:ℝ)*Real.logb 2 (P:ℝ) ≤ u*(4.607245*(g+l)+15.41664) := by
    let v := Real.logb 2 (P:ℝ)
    calc
      _ ≤ (c*u+3.28/g*u+18*(m:ℝ))*v := hbig
      _ = c*u*v + (3.28/g*v)*u + 18*(m:ℝ)*v := by ring
      _ ≤ c*u*(g+l+2.5)+(3.28*1.18)*u+0.022*u :=
        add_le_add (add_le_add hclead hf') hr
      _ = u*(g+l)*c+2.5*(c*u)+(3.28*1.18)*u+0.022*u := by ring
      _ ≤ u*(g+l)*4.607245+2.5*(4.608*u)+(3.28*1.18)*u+0.022*u :=
        by linarith only [hc',mul_le_mul_of_nonneg_left hc'' (by norm_num : (0:ℝ) ≤ 2.5)]
      _ ≤ _ := by linarith only [hpos]
  let N := order (fourValueLayout 0)
  have hN : 0 < (N:ℝ) := by exact_mod_cast fourValueOrder_pos 0
  have hNc : (10:ℝ)^32*N ≤ (2:ℝ)^2000 := by
    have hb : N ≤ 2^1893 := by
      dsimp only [N]
      rw [fourValueLayout_order]
      simpa only [Nat.mul_zero,pow_zero,Nat.mul_one] using fourValueRows_order_bound 0
    have h : 10^32*N ≤ (2:ℕ)^107*2^1893 := Nat.mul_le_mul (by decide) hb
    rw [← pow_add] at h
    exact_mod_cast h
  have hz := lg_mono (show 0 < (10:ℝ)^32*N by positivity) hNc
  rw [lg_two_pow] at hz
  norm_num only [Nat.cast_ofNat] at hz
  have hQ0 : 0 < (Q:ℝ) := by unfold Q reservedCap reservedThreshold; positivity
  have hprod : Real.logb 2 ((10:ℝ)^32*N*((P:ℝ)^(9*S)*(A:ℝ)^(8*m))*Q*((H:ℝ)+1)^2) =
      Real.logb 2 ((10:ℝ)^32*N)+9*(S:ℝ)*Real.logb 2 (P:ℝ)+8*(m:ℝ)*Real.logb 2 (A:ℝ)+
        Real.logb 2 (Q:ℝ)+2*Real.logb 2 ((H:ℝ)+1) := by
    have hp : (0:ℝ) < P := by exact_mod_cast hP0
    have ha : (0:ℝ) < A := by exact_mod_cast hA0
    repeat rw [Real.logb_mul (by positivity) (by positivity)]
    repeat rw [Real.logb_pow]
    push_cast
    ring
  change Real.logb 2 (rankedEstimate k m:ℝ) ≤ _
  have he : (rankedEstimate k m:ℝ) =
      (10:ℝ)^32*N*((P:ℝ)^(9*S)*(A:ℝ)^(8*m))*Q*((H:ℝ)+1)^2 := by
    simp only [rankedEstimate,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rfl
  rw [he,hprod]
  linarith only [hz,hug,hg',hsum,hAlog,hQ,hH]

end TranslationTiling.Compiler.Size
