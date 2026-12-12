import TranslationTiling.FiniteCompiler.Effective.GuardedNumericalCorrect
import TranslationTiling.FiniteCompiler.StripVolume
import TranslationTiling.FiniteCompiler.Effective.SlotAssembly

namespace TranslationTiling.Compiler.StripLift

open Rails.RectangularStrips FiniteCompiler.Effective
open Compiler.Effective

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem tightCount_mono (H : ℕ → ℕ) (h : ℕ) (hb : ∀ j<17, H j≤h) :
    tightCountCap H≤tightCountCap (fun _ => h) := by
  unfold tightCountCap
  apply Nat.add_le_add_left
  apply listSumMap_le
  intro j hj
  have hb' := hb j (List.mem_range.mp hj)
  gcongr

private theorem tightCount_const (h : ℕ) : tightCountCap (fun _ => h) = 1172*h+631 := by
  unfold tightCountCap
  rw [show List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] by decide]
  norm_num
  ring

theorem rectangularVolumeCap_linear (H : ℕ → ℕ) (h R N L : ℕ)
    (hb : ∀ j<17, H j≤h) (hr : 4*(1172*h+631)^2+412 ≤ R) :
    rectangularVolumeCap H R (N/R) L ≤ 4680*N*L*(1172*h+636) := by
  let a := tightCountCap H
  let A := 1172*h+631
  have ha : a≤A := (tightCount_mono H h hb).trans_eq (tightCount_const h)
  have he : 4*a*a+412≤R := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 4 ha) ha
    change 4*A^2+412≤R at hr
    exact (Nat.add_le_add_right h 412).trans (by simpa only [pow_two,Nat.mul_assoc] using hr)
  have hs : Rails.Thin.shellCap a (3*(4*R+1)+401)≤104*R*(A+5) := by
    unfold Rails.Thin.shellCap
    have h₁ : 4*a*a+(3*(4*R+1)+401)+8≤13*R := by omega
    calc
      _ ≤ 8*(13*R)*(A+5) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h₁) (Nat.add_le_add_right ha 5)
      _ = _ := by ring
  unfold rectangularVolumeCap
  calc
    _ ≤ 45*(N/R*L)*(104*R*(A+5)) :=
      Nat.mul_le_mul_left _ ((min_le_right ..).trans hs)
    _ = 4680*(N/R*R)*L*(A+5) := by ring
    _ ≤ _ := by
      change 4680*(N/R*R)*L*(A+5) ≤ 4680*N*L*(A+5)
      gcongr
      exact Nat.div_mul_le_self _ _

end TranslationTiling.Compiler.StripLift
