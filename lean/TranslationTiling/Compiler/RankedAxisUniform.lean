import TranslationTiling.Compiler.AxisSlotExplicitBound
import TranslationTiling.Compiler.RankedAxisEstimate

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed FiniteCompiler.Effective Compiler.Effective
noncomputable section

def rankedPublicBound (n : ℕ) : ℝ :=
  if n ≤ 1 then 2^1985 else
    (n + 2) ^ (4.607245 * (Real.logb 2 (Real.logb 2 (n + 2)) +
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n + 2)))) + 169) * (2 : ℝ) ^ 1838

theorem rankedPublicBound_of_log (T : LeanWang.TileSet) (hn : 2≤T.length)
    {U : Tile 3} (hU : U ≠ [])
    (hlog : let u := Real.logb 2 ((T.length:ℝ)+2)
      let g := Real.logb 2 u
      Real.logb 2 (scaledCubeCount U:ℝ) ≤ 1852+u*(4.607245*(g+Real.logb 2 g)+169)) :
    (U.length:ℝ) ≤ rankedPublicBound T.length := by
  let x := (T.length:ℝ)+2
  let u := Real.logb 2 x
  let g := Real.logb 2 u
  have hp : 0 < (U.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hU
  have hx : 0 < x := by dsimp [x]; positivity
  rw [rankedPublicBound,ite_eq_right (by omega)]
  change _ ≤ x^(4.607245*(g+Real.logb 2 g)+169)*(2:ℝ)^1838
  have hq : 0 < x^(4.607245*(g+Real.logb 2 g)+169)*(2:ℝ)^1838 :=
    mul_pos (Real.rpow_pos_of_pos hx _) (by positivity)
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp hq).mp
  rw [Real.logb_mul (Real.rpow_pos_of_pos hx _).ne' (by norm_num), lg_two_pow,
    Real.logb_rpow_eq_mul_logb_of_pos hx]
  have h := log_cubeCount_le_of_scaled hU hlog
  convert h using 1
  ring


theorem ranked_small_public (T : LeanWang.TileSet) (hb : axisInputLog T.length < 48)
    (hr : ¬ (65536≤T.length ∧ T.length<(2:ℕ)^64)) :
    ((compileCompactSlot T).length:ℝ) ≤ rankedPublicBound T.length := by
  by_cases hn : T.length ≤ 1
  · have h := (compileSlotTotal_facts T).2.2.2
    simpa only [compileCompactSlot,ite_eq_right (by omega : ¬ (10 ≤ T.length ∧ T.length ≤ 729)),
      rankedPublicBound,slotExplicitBound,ite_eq_left hn] using h
  have hp := (compileCompactSlot_correct T).1
  apply rankedPublicBound_of_log T (by omega) hp
  by_cases hlo : T.length<65536
  · exact compileCompactSlot_ranked_small_log (by omega) hlo
  have hn64 : (2:ℕ)^64≤T.length := by omega
  have hsame : compileCompactSlot T = compileSlot T := by
    simp [compileCompactSlot,compileSlotTotal,nonemptyInput,
      show ¬ (10 ≤ T.length ∧ T.length ≤ 729) by omega,
      show T.length ≠ 0 by omega]
  rw [hsame]
  have hpos : 0 < (scaledCubeCount (compileSlot T):ℝ) := by
    exact_mod_cast scaledCubeCount_pos (hsame ▸ hp)
  exact (lg_mono hpos (Nat.cast_le.mpr (compileSlot_large_sharp T (by omega)))).trans
    (slotSharpEstimate_ranked_log hn64 hb)

theorem ranked_large_public (T : LeanWang.TileSet) (hn : 4 ≤ T.length)
    (U : Tile 3) (hU : U ≠ [])
    (h : (scaledCubeCount U:ℝ) ≤
      (T.length+4)^(4.607245*(Real.logb 2 (Real.logb 2 (T.length+4)) +
        Real.logb 2 (Real.logb 2 (Real.logb 2 (T.length+4))))+21)) :
    (U.length:ℝ) ≤ rankedPublicBound T.length := by
  let x := (T.length:ℝ)+2
  let y := (T.length:ℝ)+4
  let u := Real.logb 2 x
  let v := Real.logb 2 y
  let g := Real.logb 2 u
  let f := Real.logb 2 v
  let s := g+Real.logb 2 g
  let r := f+Real.logb 2 f
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hu : (2:ℝ)≤u := by
    have hh : (2:ℝ)^2≤x := by
      have h : (2:ℝ)≤T.length := by exact_mod_cast (by omega : 2≤T.length)
      dsimp [x]
      linarith
    simpa only [lg_two_pow,Nat.cast_ofNat] using lg_mono (by positivity) hh
  have hvu : u≤v := lg_mono hx (by dsimp [x,y]; linarith)
  have hv : v≤u+1 := by
    have hm := lg_mono hy (show y≤2*x by dsimp [x,y]; linarith [Nat.cast_nonneg (α:=ℝ) T.length])
    rwa [Real.logb_mul (by norm_num) hx.ne',Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hm
  have hg : 1≤g := by
    have hh : (2:ℝ)^1≤u := by simpa only [pow_one] using hu
    simpa only [lg_two_pow,Nat.cast_one] using lg_mono (by positivity) hh
  have hfg : g≤f := lg_mono (by linarith) hvu
  have hgf : f≤g+1 := by
    have hm := lg_mono (by linarith : 0<v) (show v≤2*u by linarith)
    rwa [Real.logb_mul (by norm_num) (by linarith : u≠0),
      Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hm
  have hil : Real.logb 2 f≤Real.logb 2 g+1 := by
    have hm := lg_mono (by linarith : 0<f) (show f≤2*g by linarith)
    rwa [Real.logb_mul (by norm_num) (by linarith : g≠0),
      Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hm
  have hlog_le {z : ℝ} (hz : 1≤z) : Real.logb 2 z≤2*(z-1) := by
    have he := lg_tangent (a:=1) (by norm_num) (show 0<z by linarith)
    simp only [Real.logb_one, zero_add,div_one] at he
    refine he.trans ((div_le_iff₀ (Real.log_pos (by norm_num))).mpr ?_)
    have hab := mul_le_mul_of_nonneg_left (show (1:ℝ)≤2*Real.log 2 by
      linarith [Real.log_two_gt_d9]) (show 0≤z-1 by linarith)
    nlinarith only [hab]
  have hs : s≤6*u := by
    dsimp only [s]
    linarith only [hlog_le hg, hlog_le (by linarith : 1≤u)]
  have hr : r≤s+2 := by dsimp only [r,s]; linarith
  have hr₀ : 0≤r := by
    dsimp only [r]
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤f by linarith)]
  have hbound : v*(4.607245*r+21) ≤ 1852+u*(4.607245*s+169) := by
    have hh := mul_le_mul hv (show 4.607245*r+21≤4.607245*(s+2)+21 by linarith)
      (by linarith : 0≤4.607245*r+21) (by linarith : 0≤u+1)
    nlinarith only [hh,hs,hu]
  have hp : 0 < (scaledCubeCount U:ℝ) := by
    exact_mod_cast scaledCubeCount_pos hU
  apply rankedPublicBound_of_log T (by omega) hU
  have he := lg_mono hp h
  rw [Real.logb_rpow_eq_mul_logb_of_pos hy] at he
  exact (he.trans_eq (mul_comm ..)).trans hbound

end
end TranslationTiling.Compiler.Size
