import TranslationTiling.Compiler.GuardedLogBound

namespace TranslationTiling.Compiler.Size

noncomputable section

def eightGrowth (n : ℕ) : ℝ :=
  let u := Real.logb 2 ((n:ℝ)+2)
  let g := Real.logb 2 u
  (2.303623*(g+Real.logb 2 g)+110)*u+815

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
  have hc : 0≤2.303623*(g+Real.logb 2 g)+110 := by linarith
  have hcoef : 2.303623*(g+Real.logb 2 g)+110 ≤ 2.303623*(f+Real.logb 2 f)+110 := by
    linarith
  change (2.303623*(g+Real.logb 2 g)+110)*u+815 ≤ (2.303623*(f+Real.logb 2 f)+110)*v+815
  exact add_le_add_left (mul_le_mul hcoef huv (by linarith) (hc.trans hcoef)) _

/-- Dyadic lower bounds for three nested logarithms certify a cube exponent. -/
theorem eightGrowth_ge_of_dyadic {n e u g l : ℕ} (hn : 2≤n)
    (hu : (2:ℕ)^u≤(n+2)^64) (hg : (2:ℕ)^(g+384)≤u^64)
    (hl : (2:ℕ)^(l+384)≤g^64) (hu0 : 0<u) (hg0 : 0<g)
    (he : 4096000000*e≤4096000000*815+u*(7040000000+2303623*(g+l))) :
    (e:ℝ)≤eightGrowth n := by
  let U := Real.logb 2 ((n:ℝ)+2)
  let G := Real.logb 2 U
  let L := Real.logb 2 G
  have hu' : (u:ℝ)/64≤U := lg_lower (by decide)
    (show (2:ℝ)^u≤((n:ℝ)+2)^64 by exact_mod_cast hu) (by positivity)
  have hlog64 : Real.logb 2 64=6 := by
    rw [show (64:ℝ)=2^(6:ℕ) by norm_num,lg_two_pow]
    norm_num
  have hscale {x : ℕ} (hx : 0<x) : Real.logb 2 ((x:ℝ)/64)=Real.logb 2 (x:ℝ)-6 := by
    rw [Real.logb_div (by exact_mod_cast hx.ne') (by norm_num),hlog64]
  have hg₁ : ((g+384:ℕ):ℝ)/64≤Real.logb 2 (u:ℝ) :=
    lg_lower (by decide) (show (2:ℝ)^(g+384)≤(u:ℝ)^64 by exact_mod_cast hg) (by positivity)
  have hg₂ := lg_mono (show 0<(u:ℝ)/64 by positivity) hu'
  rw [hscale hu0] at hg₂
  have hg' : (g:ℝ)/64≤G := by push_cast at hg₁; linarith
  have hl₁ : ((l+384:ℕ):ℝ)/64≤Real.logb 2 (g:ℝ) :=
    lg_lower (by decide) (show (2:ℝ)^(l+384)≤(g:ℝ)^64 by exact_mod_cast hl) (by positivity)
  have hl₂ := lg_mono (show 0<(g:ℝ)/64 by positivity) hg'
  rw [hscale hg0] at hl₂
  have hl' : (l:ℝ)/64≤L := by push_cast at hl₁; linarith
  have hcast : (4096000000:ℝ)*e≤4096000000*815+(u:ℝ)*(7040000000+2303623*((g:ℝ)+l)) :=
    by exact_mod_cast he
  have hC : 2.303623*((g:ℝ)/64+l/64)+110 ≤ 2.303623*(G+L)+110 := by
    linarith
  have hC0 : 0≤2.303623*((g:ℝ)/64+l/64)+110 := by positivity
  have hprod := mul_le_mul hC hu' (show 0≤(u:ℝ)/64 by positivity) (hC0.trans hC)
  change (e:ℝ)≤(2.303623*(G+L)+110)*U+815
  nlinarith only [hcast,hprod]

end
end TranslationTiling.Compiler.Size
