import TranslationTiling.FiniteCompiler.Effective.CommonEightSmallVolumes
import TranslationTiling.FiniteCompiler.Effective.CommonEightGrowth

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler.Size Compiler.Effective
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] compileSlotWith

def ternaryWidth (n : ℕ) : ℕ := if n≤1 then 0 else 1

def compileTernary (T : LeanWang.TileSet) : Tile 3 :=
  let w := ternaryWidth T.length
  compileSlotWith T (Nat.clog 3 T.length) w w

theorem compileTernary_computable : Computable compileTernary := by
  let n (T : LeanWang.TileSet) := T.length
  have hn : Primrec n := Primrec.list_length
  have hk : Primrec (fun T => Nat.clog 3 (n T)) := clog_primrec.comp ((Primrec.const 3).pair hn)
  have hw : Primrec (fun T => ternaryWidth (n T)) := by
    unfold ternaryWidth n
    fun_prop
  exact (compileSlotWith_computable.comp
    (Primrec.id.pair (hk.pair (hw.pair hw))).to_comp).of_eq (by intro T; rfl)

theorem compileTernary_correct (T : LeanWang.TileSet) (hT : 0<T.length) :
    compileTernary T≠[] ∧ FaceConnected (compileTernary T) ∧
      (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles (compileTernary T)) := by
  by_cases h : T.length≤1
  · have h₁ : T.length=1 := by omega
    obtain ⟨hne,hconn,hiff,_⟩ := compileSlotWith_emptyWord T h₁
    simpa only [compileTernary,ternaryWidth,h₁,ite_eq_left (show (1:ℕ)≤1 by decide),show Nat.clog 3 1=0 by decide] using
      And.intro hne (And.intro hconn hiff)
  · let k := Nat.clog 3 T.length
    have hcap : T.length≤(slotRadix 1 1)^k := by
      rw [show slotRadix 1 1=3 by decide]
      exact Nat.le_pow_clog (by decide) _
    obtain ⟨hne,hconn,hiff,_⟩ := compileSlotWith_narrowVolume T hT (by decide : 1≤1) hcap
    simpa only [compileTernary,ternaryWidth,if_neg h,k] using And.intro hne (And.intro hconn hiff)

theorem compileTernary_oneTile (T : LeanWang.TileSet) (hT : T.length=1) :
    (compileTernary T).length≤2^741 := by
  simpa only [compileTernary,ternaryWidth,hT,show Nat.clog 3 1=0 by decide,if_pos le_rfl] using
    (compileSlotWith_emptyWord T hT).2.2.2

private theorem growth2 : (7102:ℝ)/8≤eightGrowth 2 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=7102) (d:=8) (b:=10) (u:=2048) (g:=1024) (l:=0) <;> decide +kernel

private theorem growth4 : (7722:ℝ)/8≤eightGrowth 4 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=7722) (d:=8) (b:=10) (u:=2647) (g:=1403) (l:=465) <;> decide +kernel

private theorem growth5 : (7777:ℝ)/8≤eightGrowth 5 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=7777) (d:=8) (b:=10) (u:=2874) (g:=1524) (l:=587) <;> decide +kernel

private theorem growth10 : (8546:ℝ)/8≤eightGrowth 10 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=8546) (d:=8) (b:=10) (u:=3671) (g:=1886) (l:=902) <;> decide +kernel

private theorem growth11 : (8586:ℝ)/8≤eightGrowth 11 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=8586) (d:=8) (b:=10) (u:=3789) (g:=1932) (l:=937) <;> decide +kernel

private theorem growth28 : (9444:ℝ)/8≤eightGrowth 28 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=9444) (d:=8) (b:=10) (u:=5024) (g:=2349) (l:=1226) <;> decide +kernel

private theorem growth82 : (10360:ℝ)/8≤eightGrowth 82 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=10360) (d:=8) (b:=10) (u:=6545) (g:=2740) (l:=1454) <;> decide +kernel

private theorem growth244 : (11241:ℝ)/8≤eightGrowth 244 := by
  apply eightGrowth_ge_of_scaled_dyadic (e:=11241) (d:=8) (b:=10) (u:=8133) (g:=3061) (l:=1617) <;> decide +kernel

theorem compileTernary_small_log (T : LeanWang.TileSet) (hlo : 2≤T.length) (hhi : T.length≤729) :
    Real.logb 2 ((compileTernary T).length:ℝ) ≤ eightGrowth T.length := by
  let k := Nat.clog 3 T.length
  have hk₁ : 1≤k := Nat.clog_pos (by decide) (by omega : 1<T.length)
  have hk₆ : k≤6 := (Nat.clog_le_iff_le_pow (by decide)).mpr hhi
  have hl : 3^(k-1)<T.length := Nat.pow_pred_clog_lt_self (by decide : 1<(3:ℕ)) (by omega : 1<T.length)
  have hu : T.length≤3^k := Nat.le_pow_clog (by decide : 1<(3:ℕ)) T.length
  have hw : ternaryWidth T.length=1 := by unfold ternaryWidth; rw [if_neg (by omega)]
  have hne : compileTernary T≠[] := (compileTernary_correct T (by omega)).1
  have hpos : 0<((compileTernary T).length:ℝ) :=
    by exact_mod_cast List.length_pos_of_ne_nil hne
  have finish {e n : ℕ} (hn : 2≤n) (hT : n≤T.length) (hg : (e:ℝ)/8≤eightGrowth n)
      (hv : (compileSlotWith T k 1 1).length^8≤2^e) :
      Real.logb 2 ((compileTernary T).length:ℝ) ≤ eightGrowth T.length := by
    have hbound : ((compileTernary T).length:ℝ)^8≤(2:ℝ)^e := by
      unfold compileTernary
      rw [hw]
      exact_mod_cast hv
    have hr := lg_mono (pow_pos hpos 8) hbound
    rw [Real.logb_pow,lg_two_pow] at hr
    exact (show Real.logb 2 ((compileTernary T).length:ℝ)≤(e:ℝ)/8 by norm_num at hr; linarith).trans
      (hg.trans (eightGrowth_mono hn hT))
  interval_cases k
  · apply finish (n:=2) (e:=7102) (by decide) hlo growth2
    exact oneDigitCubeCount T hlo (by change T.length≤3^1 at hu; omega)
  · have hlo' : 4≤T.length := by
      change 3^(2-1)<T.length at hl
      omega
    by_cases he : T.length=4
    · exact finish (n:=4) (e:=7722) (by decide) hlo' growth4 (fourTileCubeCount T he)
    · have h₅ : 5≤T.length := by omega
      exact finish (n:=5) (e:=7777) (by decide) h₅ growth5 (twoDigitCubeCount T h₅ hu)
  · have hlo' : 10≤T.length := by
      change 3^(3-1)<T.length at hl
      omega
    by_cases he : T.length=10
    · exact finish (n:=10) (e:=8546) (by decide) hlo' growth10 (tenTileCubeCount T he)
    apply finish (n:=11) (e:=8586) (by decide) (by omega) growth11
    exact compileSlotWith_widthOne_eighthPower T (k:=3) (by decide) (by decide) (by omega)
      (show T.length≤3^3 from hu)
  · have hlo' : 28≤T.length := by
      change 3^(4-1)<T.length at hl
      omega
    apply finish (n:=28) (e:=9444) (by decide) hlo' growth28
    exact compileSlotWith_widthOne_eighthPower T (k:=4) (by decide) (by decide) (by omega)
      (show T.length≤3^4 from hu)
  · have hlo' : 82≤T.length := by
      change 3^(5-1)<T.length at hl
      omega
    apply finish (n:=82) (e:=10360) (by decide) hlo' growth82
    exact compileSlotWith_widthOne_eighthPower T (k:=5) (by decide) (by decide) (by omega)
      (show T.length≤3^5 from hu)
  · have hlo' : 244≤T.length := by
      change 3^(6-1)<T.length at hl
      omega
    apply finish (n:=244) (e:=11241) (by decide) hlo' growth244
    exact compileSlotWith_widthOne_eighthPower T (k:=6) (by decide) (by decide) (by omega)
      (show T.length≤3^6 from hu)

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
