import TranslationTiling.Compiler.GuardedLogBound

namespace TranslationTiling.Compiler.Size

noncomputable section

def eightGrowth (n : ℕ) : ℝ :=
  let u := Real.logb 2 ((n:ℝ)+2)
  let g := Real.logb 2 u
  (2.303623*(g+Real.logb 2 g)+101)*u+710

private theorem lower_two_log {n : ℕ} (hn : 2≤n) :
    2≤Real.logb 2 ((n:ℝ)+2) := by
  have h := lg_mono (show (0:ℝ)<(2:ℝ)^2 by norm_num)
    (show (2:ℝ)^2≤(n:ℝ)+2 by
      have h' : (2:ℝ)≤n := by exact_mod_cast hn
      linarith)
  simpa only [lg_two_pow,Nat.cast_ofNat] using h

theorem eightGrowth_mono {m n : ℕ} (hm : 2≤m) (h : m≤n) : eightGrowth m≤eightGrowth n := by
  let u := Real.logb 2 ((m:ℝ)+2)
  let v := Real.logb 2 ((n:ℝ)+2)
  let g := Real.logb 2 u
  let f := Real.logb 2 v
  have hu : 2≤u := lower_two_log hm
  have huv : u≤v := lg_mono (by positivity)
    (show (m:ℝ)+2≤(n:ℝ)+2 by exact_mod_cast Nat.add_le_add_right h 2)
  have hg : 1≤g := by
    have h' := lg_mono (show (0:ℝ)<2 by norm_num) hu
    rwa [Real.logb_self_eq_one (by norm_num)] at h'
  have hgf : g≤f := lg_mono (by linarith) huv
  have hl := lg_mono (show 0<g by linarith) hgf
  have hnonneg : 0≤Real.logb 2 g := Real.logb_nonneg (by norm_num) hg
  have hc : 0≤2.303623*(g+Real.logb 2 g)+101 := by linarith
  have hcoef : 2.303623*(g+Real.logb 2 g)+101 ≤ 2.303623*(f+Real.logb 2 f)+101 := by
    linarith
  change (2.303623*(g+Real.logb 2 g)+101)*u+710 ≤ (2.303623*(f+Real.logb 2 f)+101)*v+710
  exact add_le_add_left (mul_le_mul hcoef huv (by linarith) (hc.trans hcoef)) _

/-- Dyadic lower bounds for three nested logarithms certify a cube exponent. -/
theorem eightGrowth_ge_of_scaled_dyadic {n e d b u g l : ℕ} (hn : 2≤n) (hd : 0<d)
    (hu : (2:ℕ)^u≤(n+2)^(2^b)) (hg : (2:ℕ)^(g+b*2^b)≤u^(2^b))
    (hl : (2:ℕ)^(l+b*2^b)≤g^(2^b)) (hu0 : 0<u) (hg0 : 0<g)
    (he : 1000000*(2^b)^2*e≤d*(1000000*(2^b)^2*710+u*(101000000*2^b+2303623*(g+l)))) :
    (e:ℝ)/d≤eightGrowth n := by
  let s : ℝ := 2^b
  let U := Real.logb 2 ((n:ℝ)+2)
  let G := Real.logb 2 U
  let L := Real.logb 2 G
  have hs : 0<s := by dsimp [s]; positivity
  have hu' : (u:ℝ)/s≤U := by
    have h := lg_lower (show 0<2^b by positivity)
      (show (2:ℝ)^u≤((n:ℝ)+2)^(2^b : ℕ) by exact_mod_cast hu) (by positivity)
    simpa [s] using h
  have hscale {x : ℕ} (hx : 0<x) : Real.logb 2 ((x:ℝ)/s)=Real.logb 2 (x:ℝ)-b := by
    rw [Real.logb_div (by exact_mod_cast hx.ne') hs.ne',show s=(2:ℝ)^b from rfl,lg_two_pow]
  have hg₁ : ((g+b*2^b:ℕ):ℝ)/s≤Real.logb 2 (u:ℝ) := by
    have h := lg_lower (show 0<2^b by positivity)
      (show (2:ℝ)^(g+b*2^b)≤(u:ℝ)^(2^b : ℕ) by exact_mod_cast hg) (by positivity)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,s] using h
  have hg₂ := lg_mono (show 0<(u:ℝ)/s by positivity) hu'
  rw [hscale hu0] at hg₂
  have hg' : (g:ℝ)/s≤G := by
    have heq : ((g+b*2^b:ℕ):ℝ)/s = (g:ℝ)/s+b := by
      push_cast
      change ((g:ℝ)+b*s)/s = _
      rw [add_div,mul_div_cancel_right₀ _ hs.ne']
    rw [heq] at hg₁
    linarith
  have hl₁ : ((l+b*2^b:ℕ):ℝ)/s≤Real.logb 2 (g:ℝ) := by
    have h := lg_lower (show 0<2^b by positivity)
      (show (2:ℝ)^(l+b*2^b)≤(g:ℝ)^(2^b : ℕ) by exact_mod_cast hl) (by positivity)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,s] using h
  have hl₂ := lg_mono (show 0<(g:ℝ)/s by positivity) hg'
  rw [hscale hg0] at hl₂
  have hl' : (l:ℝ)/s≤L := by
    have heq : ((l+b*2^b:ℕ):ℝ)/s = (l:ℝ)/s+b := by
      push_cast
      change ((l:ℝ)+b*s)/s = _
      rw [add_div,mul_div_cancel_right₀ _ hs.ne']
    rw [heq] at hl₁
    linarith
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hcast : 1000000*s^2*(e:ℝ)≤(d:ℝ)*(1000000*s^2*710+(u:ℝ)*(101000000*s+2303623*((g:ℝ)+l))) := by
    dsimp only [s]
    exact_mod_cast he
  have hnum : (e:ℝ)/d≤(2.303623*((g:ℝ)/s+l/s)+101)*(u/s)+710 := by
    clear_value s
    apply (mul_le_mul_iff_left₀ (show 0<(d:ℝ)*(1000000*s^2) by positivity)).mp
    convert hcast using 1 <;> field_simp [hs.ne',hd'.ne'] <;> ring
  have hC : 2.303623*((g:ℝ)/s+l/s)+101 ≤ 2.303623*(G+L)+101 := by linarith
  have hC0 : 0≤2.303623*((g:ℝ)/s+l/s)+101 := by positivity
  have hprod := mul_le_mul hC hu' (show 0≤(u:ℝ)/s by positivity) (hC0.trans hC)
  exact hnum.trans (add_le_add_left hprod _)

theorem eightGrowth_ge_of_dyadic {n e u g l : ℕ} (hn : 2≤n)
    (hu : (2:ℕ)^u≤(n+2)^64) (hg : (2:ℕ)^(g+384)≤u^64)
    (hl : (2:ℕ)^(l+384)≤g^64) (hu0 : 0<u) (hg0 : 0<g)
    (he : 4096000000*e≤4096000000*710+u*(6464000000+2303623*(g+l))) :
    (e:ℝ)≤eightGrowth n := by
  simpa using eightGrowth_ge_of_scaled_dyadic (b:=6) (d:=1) hn (by decide) hu hg hl hu0 hg0
    (by simpa using he)

end
end TranslationTiling.Compiler.Size
