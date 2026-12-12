import TranslationTiling.FiniteCompiler.Effective.CommonEightTernary
import TranslationTiling.FiniteCompiler.Effective.CommonEightTernaryVolume
import TranslationTiling.FiniteCompiler.Effective.CommonEightTernaryOrderProof

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

open Compiler.Size Compiler.Effective FiniteCompiler.Effective
open _root_.TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
open TranslationTiling.Studies.EightTernary

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] compileSlotWith

private theorem ternary_range_log (windows : WindowCertificate) (T : LeanWang.TileSet) (hT : 729<T.length) (hmax : T.length≤3^647) :
    Real.logb 2 ((compileTernary T).length:ℝ) ≤ eightGrowth T.length := by
  let k := Nat.clog 3 T.length
  have hk : 7≤k := by
    by_contra! h
    exact hT.not_ge ((Nat.clog_le_iff_le_pow (by decide : 1<3)).mp (show k≤6 by omega))
  have hK : k≤647 := (Nat.clog_le_iff_le_pow (by decide)).mpr hmax
  have hcap : T.length≤3^k := Nat.le_pow_clog (by decide) _
  have hlo : 3^(k-1)+1≤T.length :=
    Nat.pow_pred_clog_lt_self (by decide : 1<(3:ℕ)) (by omega : 1<T.length)
  obtain ⟨⟨e,u,g,l⟩,hr⟩ := ternaryNumberChecks hk hK
  obtain ⟨hR,hVol,hu,hg,hl,hu₀,hg₀,he⟩ := hr
  have hOrder := ternaryOrders_of_range windows hk hK
  have hRel : 4*(coarseCount k)^2+412≤(rankedSlotOrders k 1).2 :=
    (show 4*(coarseCount k)^2+412≤2^(147+22*k) from hR).trans hOrder.2
  have hbound := ternaryVolume_of_bounds T (by omega) hcap hOrder.1 hRel
  have hbound' : scaledCubeCount (compileSlotWith T k 1 1)≤volume k := by
    unfold volume
    calc
      _ ≤ 4680*(2^718*lowBound k^(4*k)*markerProduct k*fallbackProduct)*
          coarseStack k*(coarseCount k+5) := hbound
      _ = _ := by ac_rfl
  have hc : (compileSlotWith T k 1 1).length≤2^e :=
    Nat.le_of_mul_le_mul_left (hbound'.trans hVol) discardedOrder_pos
  have hpos : 0<((compileTernary T).length:ℝ) :=
    by exact_mod_cast List.length_pos_of_ne_nil (compileTernary_correct T (by omega)).1
  have hw : ternaryWidth T.length=1 := by unfold ternaryWidth; rw [if_neg (by omega)]
  have hcast : ((compileTernary T).length:ℝ)≤(2:ℝ)^e := by
    unfold compileTernary
    rw [hw]
    exact_mod_cast hc
  have hlog := lg_mono hpos hcast
  rw [lg_two_pow] at hlog
  have hn₀ : 2≤3^(k-1)+1 := by have := Nat.one_le_pow (k-1) 3 (by decide); omega
  have hB : (e:ℝ)≤eightGrowth (3^(k-1)+1) := by
    rcases he with he|⟨hk7,he⟩
    · exact eightGrowth_ge_of_dyadic hn₀
        (by simpa only [Nat.add_assoc,show (1:ℕ)+2=3 by decide] using hu) hg hl hu₀ hg₀ he
    · rw [hk7]
      apply (show (e:ℝ)≤(1952:ℝ) by exact_mod_cast he).trans
      apply eightGrowth_ge_of_scaled_dyadic (b:=7) (u:=1218) (g:=416) (l:=217) <;> decide +kernel
  exact hlog.trans (hB.trans (eightGrowth_mono hn₀ hlo))

theorem compileTernary_log (windows : WindowCertificate) (T : LeanWang.TileSet) (hlo : 2≤T.length) (hhi : T.length≤3^647) :
    Real.logb 2 ((compileTernary T).length:ℝ) ≤ eightGrowth T.length := by
  by_cases h : T.length≤729
  · exact compileTernary_small_log T hlo h
  · exact ternary_range_log windows T (by omega) hhi

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight
