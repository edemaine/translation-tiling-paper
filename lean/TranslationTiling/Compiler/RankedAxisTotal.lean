import TranslationTiling.Compiler.RankedAxisCorrectness
import TranslationTiling.Compiler.RankedAxisComputability
import TranslationTiling.Compiler.RankedAxisUniform

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed FiniteCompiler.Effective Compiler.Effective
noncomputable section

private theorem input_large_of_axis {n : ℕ} (h : 48 ≤ axisInputLog n) : 4 ≤ n := by
  by_contra! hn
  have hh : axisInputLog n ≤ axisInputLog 3 := by
    unfold axisInputLog
    exact Nat.log_mono_right (Nat.log_mono_right (by omega))
  have ht : axisInputLog 3 = 0 := by decide
  omega


theorem ranked_large_bound (T : LeanWang.TileSet) (hn : 4 ≤ T.length)
    (hb : 48 ≤ axisInputLog T.length)
    (hne : compileRankedAxis T ≠ [])
    (hvol : scaledCubeCount (compileRankedAxis T) ≤
      rankedEstimate (rankedDigits T.length (7 * axisLengthParameter T.length))
        (7 * axisLengthParameter T.length)) :
    (scaledCubeCount (compileRankedAxis T) : ℝ) ≤
      (T.length+4)^(4.607245*(Real.logb 2 (Real.logb 2 (T.length+4)) +
        Real.logb 2 (Real.logb 2 (Real.logb 2 (T.length+4))))+21) := by
  let x := (T.length : ℝ)+4
  let g := Real.logb 2 (Real.logb 2 x)
  have hx : 0 < x := by dsimp [x]; positivity
  have hp : 0 < (scaledCubeCount (compileRankedAxis T) : ℝ) := by
    exact_mod_cast scaledCubeCount_pos hne
  change _ ≤ x^(4.607245*(g+Real.logb 2 g)+21)
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (Real.rpow_pos_of_pos hx _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hx]
  have h := (lg_mono hp (Nat.cast_le.mpr hvol)).trans (rankedEstimate_log hn hb)
  simpa only [x,g,mul_comm] using h

def compileRankedTotal (T : LeanWang.TileSet) : Tile 3 :=
  if 48 ≤ axisInputLog T.length then compileRankedAxis T
  else if 65536≤T.length ∧ T.length<(2:ℕ)^64 then
    compileSlotWith T (ternarySlotDigits T.length) 1 1
  else compileCompactSlot T

theorem compileRankedTotal_computable : Computable compileRankedTotal := by
  have hl := natLog_primrec 2 (by decide)
  have h : Primrec (fun T : LeanWang.TileSet => decide (48 ≤ axisInputLog T.length)) := by
    unfold axisInputLog
    fun_prop
  let hold (T : LeanWang.TileSet) := decide (65536≤T.length ∧ T.length<(2:ℕ)^64)
  have hguard : Primrec hold := by
    unfold hold
    have h64 : Primrec (fun _ : LeanWang.TileSet => (2:ℕ)^64) := Primrec.const _
    fun_prop
  have hd := ternarySlotDigits_primrec.comp (Primrec.list_length : Primrec (List.length : LeanWang.TileSet → ℕ))
  have hargs : Primrec (fun T : LeanWang.TileSet => (T,ternarySlotDigits T.length,(1:ℕ),(1:ℕ))) :=
    Primrec.id.pair (hd.pair (Primrec.const _))
  have ht := compileSlotWith_computable.comp hargs.to_comp
  exact (Computable.cond h.to_comp compileRankedAxis_computable
    (Computable.cond hguard.to_comp ht compileCompactSlot_computable)).of_eq (by
      intro T
      by_cases h₁ : 48≤axisInputLog T.length
      · simp [compileRankedTotal,h₁]
      · by_cases h₂ : 65536≤T.length ∧ T.length<(2:ℕ)^64 <;> simp [compileRankedTotal,hold,h₁,h₂])

theorem compileRankedTotal_facts (T : LeanWang.TileSet) :
    compileRankedTotal T ≠ [] ∧ FaceConnected (compileRankedTotal T) ∧
      (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles (compileRankedTotal T)) ∧
      ((compileRankedTotal T).length : ℝ) ≤ rankedPublicBound T.length := by
  unfold compileRankedTotal
  split
  · rename_i hb
    have hn := input_large_of_axis hb
    obtain ⟨hne,hconn,hiff,hvol⟩ := compileRankedAxis_correct T (by omega)
    exact ⟨hne,hconn,hiff,ranked_large_public T hn _ hne (ranked_large_bound T hn hb hne hvol)⟩
  · rename_i hb
    split
    · rename_i hr
      obtain ⟨hne,hconn,hiff,hsize⟩ := ternarySlot_ranked_log (T:=T) hr.1 hr.2
      exact ⟨hne,hconn,hiff,rankedPublicBound_of_log T (by omega) hne hsize⟩
    · rename_i hr
      obtain ⟨hne,hconn,hiff⟩ := compileCompactSlot_correct T
      exact ⟨hne,hconn,hiff,ranked_small_public T (by omega) hr⟩

theorem compileRankedTotal_public_bound (T : LeanWang.TileSet) :
    ((compileRankedTotal T).length : ℝ) ≤ rankedPublicBound T.length :=
  (compileRankedTotal_facts T).2.2.2

end
end TranslationTiling.Compiler.Size
