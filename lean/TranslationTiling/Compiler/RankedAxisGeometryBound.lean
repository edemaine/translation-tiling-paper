import TranslationTiling.Compiler.RankedAxisEstimate
import TranslationTiling.FiniteCompiler.Effective.RankedAxisCRT
import TranslationTiling.FiniteCompiler.Effective.RankedAxisActivation

namespace TranslationTiling.Compiler.Size

open FiniteCompiler.Packed AxisParameters RankedAxisParameters
open FiniteCompiler.SharedCoordinates FiniteCompiler.Effective FiniteCompiler Compiler.StripLift
open scoped BigOperators

theorem ranked_order_le {k m A P : ℕ} (s : RankedAxisParameters k m)
    (hA : ∀ i, s.fallback i ≤ A) (hP : ∀ i, s.prime i ≤ P) :
    order s.layout ≤ order (fourValueLayout 0) * (P^(9*(2*k*m))*A^(8*m)) := by
  rw [s.order_split,Fintype.prod_sum_type]
  have hw (i : WangSlot k m) : (∏ a : Bool, rowModulus s.layout (axisRow i a)) ≤ P^9 := by
    have ha (a : Bool) : s.low i a ^ 2 ≤ P^2 := Nat.pow_le_pow_left (hP _) _
    have hm : (∏ j, s.marker i j) ≤ P^5 := by
      have h := Finset.prod_le_prod (s := Finset.univ) (f := s.marker i)
        (g := fun _ : Fin 5 => P) (fun j _ => hP (.inl (i,.inr j)))
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h
    rw [Fintype.prod_bool,mul_comm]
    change s.low i false ^ 2 * 1 * (∏ j, s.marker i j) *
      (s.low i true ^ 2 * 1 * 1) ≤ _
    simp only [mul_one]
    simpa only [← pow_add] using Nat.mul_le_mul (Nat.mul_le_mul (ha false) hm) (ha true)
  have hfb (i : AxisFallback m) : rowModulus s.layout (fallbackRow i) ≤ A := by
    simpa [rowModulus,RankedAxisParameters.layout] using hA i
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul
  · rw [Fintype.prod_prod_type]
    have h := Finset.prod_le_prod (s := Finset.univ) (g := fun _ : WangSlot k m => P^9)
      (fun i _ => hw i)
    simpa only [← pow_mul,Finset.prod_const,Finset.card_univ,Fintype.card_congr (axisSlotRank k m),
      Fintype.card_fin] using h
  · have h := Finset.prod_le_prod (s := Finset.univ) (g := fun _ : AxisFallback m => A)
      (fun i _ => hfb i)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_congr (axisFallbackRank m),
      Fintype.card_fin] using h

theorem ranked_activation_order_le {k m P : ℕ} (s : RankedAxisParameters k m)
    (hP : ∀ i, s.prime i ≤ P) (g : Bool) (d : Fin k) : s.localOrder g d ≤ P^(11*m) := by
  unfold localOrder
  have h := Finset.prod_le_prod (s := Finset.univ) (f := s.localModulus g d)
    (g := fun _ : LocalPrime m => P) (fun j _ => hP _)
  have hcard : Fintype.card (LocalPrime m) = 11*m := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  simpa only [Finset.prod_const,Finset.card_univ,hcard] using h

private theorem rankedStack_mono {P X Y : ℕ} (h : X ≤ Y) :
    reservedCap X P ≤ reservedCap Y P := by
  have hlog : Stacking.differenceLog X ≤ Stacking.differenceLog Y :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ h)) _
  unfold reservedCap reservedThreshold
  gcongr

theorem ranked_size_from_volume {P X H R N k m : ℕ}
    (hR : 0 < R) (hNX : N/R*R ≤ N)
    (hP : P = RankedAxisParameters.primeCap m (2*k*m))
    (hX : X ≤ SlotParameters.stackTestCap P (rankedDeckCap k m ((RankedAxis.radix m (RankedAxis.peakWeight m))^k)))
    (hH : H = rankedRadius P m)
    (hN : N ≤ order (fourValueLayout 0) * (P^(9*(2*k*m))*(axisFallbackCap m)^(8*m))) :
    reservedVolumeCap 35 (fun _ => H) R (N/R) (reservedCap X P) ≤ rankedEstimate k m := by
  let Y := SlotParameters.stackTestCap P (rankedDeckCap k m ((RankedAxis.radix m (RankedAxis.peakWeight m))^k))
  change X ≤ Y at hX
  have hStack := rankedStack_mono (P:=P) hX
  let M := order (fourValueLayout 0) * (P^(9*(2*k*m))*(axisFallbackCap m)^(8*m))
  have hV := slotVolume_le H R (N/R) N (reservedCap X P) hR hNX
  refine hV.trans ?_
  calc
    _ ≤ (10^32*M*reservedCap Y P)*(H+1)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hStack)
    _ = _ := by subst H; subst P; unfold rankedEstimate M; ring


end TranslationTiling.Compiler.Size
