import TranslationTiling.Compiler.SplitIdBound
import TranslationTiling.Compiler.RankedMidCertificates
import TranslationTiling.FiniteCompiler.Effective.CommonEightTernaryBound
import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindows

namespace TranslationTiling.Compiler.Size

open LeanWang FiniteCompiler FiniteCompiler.Packed FiniteCompiler.Packed.CommonEight
open Compiler.Effective FiniteCompiler.Effective

noncomputable section

/-- The Wang reduction uses ternary slots first, then splits the alphabet into
two parts with the projected slot encoder. -/
private def compileCommon (T : TileSet) : Tile 3 :=
  if 51≤axisInputLog T.length then compileSplitId T
  else if 10≤axisInputLog T.length then compileSplitIdMid T
  else compileTernary T

private theorem compileCommon_computable : Computable compileCommon := by
  have hl := natLog_primrec 2 (by decide)
  have ht (j : ℕ) : Primrec (fun T : TileSet => decide (j≤axisInputLog T.length)) := by
    unfold axisInputLog
    fun_prop
  exact (Computable.cond (ht 51).to_comp compileSplitId_computable
    (Computable.cond (ht 10).to_comp compileSplitIdMid_computable compileTernary_computable)).of_eq
      (by intro T; by_cases h : 51≤axisInputLog T.length <;>
        by_cases h' : 10≤axisInputLog T.length <;> simp [compileCommon,h,h'])

def compileCommonEight (T : TileSet) : Tile 3 := compileCommon (nonemptyInput T)

theorem compileCommonEight_computable : Computable compileCommonEight :=
  compileCommon_computable.comp nonemptyInput_primrec.to_comp

def commonEightPublicBound (n : ℕ) : ℝ :=
  if n≤1 then 2^765 else
    (n+2)^(2.303623*(Real.logb 2 (Real.logb 2 (n+2))+
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n+2))))+110)*(2:ℝ)^815

private theorem length_le_of_log {n : ℕ} (hn : 2≤n) {P : Tile 3} (hne : P≠[])
    (h : Real.logb 2 (P.length:ℝ)≤eightGrowth n) : (P.length:ℝ)≤commonEightPublicBound n := by
  have hx : 0<(n:ℝ)+2 := by positivity
  have hp : 0<(P.length:ℝ) := by exact_mod_cast List.length_pos_of_ne_nil hne
  rw [commonEightPublicBound,if_neg (by omega)]
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity)).mp
  rw [Real.logb_mul (Real.rpow_pos_of_pos hx _).ne' (by positivity),lg_two_pow,
    Real.logb_rpow_eq_mul_logb_of_pos hx]
  unfold eightGrowth at h
  convert h using 1

private theorem length_log_le_scaled {P : Tile 3} (hne : P≠[]) :
    Real.logb 2 (P.length:ℝ) ≤ Real.logb 2 (scaledCubeCount P:ℝ) :=
  lg_mono (by exact_mod_cast List.length_pos_of_ne_nil hne)
    (by exact_mod_cast length_le_scaledCubeCount P)

private theorem axisLog_lt_ten {n : ℕ} (h : axisInputLog n<10) : n≤3^647 := by
  change Nat.log 2 (Nat.log 2 n)<10 at h
  have h₀ : Nat.log 2 n<2^10 := by
    by_contra! h₁
    exact h.not_ge ((Nat.le_log_iff_pow_le (by decide : 1<2) (by omega)).mpr h₁)
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  exact h₁.le.trans ((Nat.pow_le_pow_right (by decide) (show Nat.log 2 n+1≤1024 by omega)).trans
    (by decide +kernel : 2^1024≤3^647))

private theorem compileCommon_correct (windows : WindowCertificate) (T : TileSet) (hT : 0<T.length) :
    compileCommon T≠[] ∧ FaceConnected (compileCommon T) ∧
      (TilesPlane T ↔ TranslationTiling.Tiles (compileCommon T)) ∧
      ((compileCommon T).length:ℝ)≤commonEightPublicBound T.length := by
  have hsmall (h : T.length≤1) : axisInputLog T.length=0 := by
    rw [show T.length=1 by omega]
    decide
  unfold compileCommon
  split
  · rename_i h
    obtain ⟨hne,hconn,hiff,_⟩ := compileSplitId_bound T h
    refine ⟨hne,hconn,hiff,length_le_of_log (by by_contra! he; rw [hsmall (by omega)] at h; omega) hne ?_⟩
    have hl := (length_log_le_scaled hne).trans (compileSplitId_large_log T h)
    unfold eightGrowth
    have hu : 0≤Real.logb 2 ((T.length:ℝ)+2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) T.length])
    linarith
  · rename_i hhi
    split
    · rename_i hlo
      obtain ⟨hne,hconn,hiff,_⟩ := compileSplitIdMid_facts T
      refine ⟨hne,hconn,hiff,length_le_of_log (by by_contra! he; rw [hsmall (by omega)] at hlo; omega) hne ?_⟩
      have h := compileSplitIdMid_log_le T hlo midExponent
        (fun _ _ h => rankedEstimate_widthEight_le h) (fun b i hb hc hi => by
          let j : Fin 41 := ⟨b-10,by omega⟩
          have he : j.val+10=b := by dsimp [j]; omega
          have hC := midCertificate j ⟨i,hi⟩
          rw [he] at hC
          exact hC) (by omega)
      have hl := (length_log_le_scaled hne).trans h
      exact hl.trans (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤815))
    · rename_i hlo
      obtain ⟨hne,hconn,hiff⟩ := compileTernary_correct T hT
      refine ⟨hne,hconn,hiff,?_⟩
      by_cases he : T.length≤1
      · rw [commonEightPublicBound,if_pos he]
        exact_mod_cast compileTernary_oneTile T (by omega)
      · exact length_le_of_log (by omega) hne (compileTernary_log windows T (by omega) (axisLog_lt_ten (by omega)))

theorem compileCommonEight_facts (T : TileSet) :
    compileCommonEight T≠[] ∧ FaceConnected (compileCommonEight T) ∧
      (TilesPlane T ↔ TranslationTiling.Tiles (compileCommonEight T)) ∧
      ((compileCommonEight T).length:ℝ)≤commonEightPublicBound T.length := by
  have hlen := nonemptyInput_length T
  obtain ⟨hne,hconn,hiff,hb⟩ := compileCommon_correct windowCertificate (nonemptyInput T) (by omega)
  refine ⟨hne,hconn,(nonemptyInput_tiles T).symm.trans hiff,?_⟩
  rw [hlen] at hb
  by_cases h : T.length≤1
  · rw [commonEightPublicBound,if_pos h]
    simpa only [compileCommonEight,commonEightPublicBound,max_eq_left h,ite_eq_left (le_refl (1:ℕ))] using hb
  · rwa [max_eq_right (by omega)] at hb

end
end TranslationTiling.Compiler.Size
