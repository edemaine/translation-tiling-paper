import TranslationTiling.FiniteCompiler.Effective.SlotPrimeSelection

namespace TranslationTiling.FiniteCompiler.Packed

open Compiler.Size Compiler.Effective

theorem primeSearchProduct_le_pow (J : ℕ) :
    let h := Nat.log 2 J+1
    let j := Nat.log 2 h+1
    let L := h+2*j+4
    J*L ≤ 2^L := by
  let h := Nat.log 2 J+1
  let j := Nat.log 2 h+1
  let L := h+2*j+4
  have hh : h ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide) h).le
  have hj_aux (v : ℕ) : v ≤ (2:ℕ)^v := by
    induction v with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      have hpos : (0:ℕ) < 2^n := by positivity
      omega
  have hj := hj_aux j
  have hx : L ≤ 2^(j+4) := by
    rw [pow_add]
    have hpos : (0:ℕ) < 2^j := by positivity
    dsimp only [L]
    norm_num
    omega
  show J*L ≤ 2^L
  rw [show (2:ℕ)^L = 2^h*2^(j+4)*2^j by
      rw [show L = (h+(j+4))+j by dsimp [L]; omega,pow_add,pow_add]]
  have hJ' : J ≤ 2^h := (Nat.lt_pow_succ_log_self (by decide) J).le
  calc
    J * L ≤ 2^h * 2^(j+4) := Nat.mul_le_mul hJ' hx
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

theorem primeCounting_product {J L : ℕ} (hJ : 16 ≤ J) (hL : 0 < L)
    (hpow : J*L ≤ 2^L) : J ≤ Nat.primeCounting (J*L)+2 := by
  let P := J*L
  have hP : P = J*L := rfl
  have hP0 : 16 ≤ P := hJ.trans (Nat.le_mul_of_pos_right _ hL)
  have hp' : (16:ℝ) ≤ P := by exact_mod_cast hP0
  have hlog := lg_mono (show 0 < (P:ℝ) by linarith)
    (show (P:ℝ) ≤ (2:ℝ)^L by exact_mod_cast hpow)
  rw [lg_two_pow] at hlog
  have hp1 := lg_mono (show 0 < (P:ℝ)+1 by positivity)
    (show (P:ℝ)+1 ≤ (P:ℝ)^2 by nlinarith)
  rw [Real.logb_pow] at hp1
  norm_num only [Nat.cast_ofNat] at hp1
  have hp2 := (div_le_iff₀ (Real.log_pos (show 1 < (P:ℝ) by linarith))).mp (Chebyshev.pi_ge P)
  have hcount : (P:ℝ) ≤ ((Nat.primeCounting P:ℝ)+2)*Real.logb 2 P := by
    have hl : (P:ℝ) ≤ (Nat.primeCounting P:ℝ)*Real.logb 2 P + Real.logb 2 ((P:ℝ)+1) := by
      simp only [Real.logb, ← mul_div_assoc, ← add_div]
      exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith only [hp2])
    nlinarith only [hl,hp1]
  have hJR : (J:ℝ) ≤ (Nat.primeCounting P:ℝ)+2 := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (Nat.primeCounting P:ℝ)+2 by positivity)
    have he : (P:ℝ) = (J:ℝ)*L := by exact_mod_cast hP
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<L by exact_mod_cast hL)
    linarith only [h,hcount,he]
  exact_mod_cast hJR

/-- Search the shorter of the interval and prime-counting windows. -/
def slotMatchedWindow (t c : ℕ) :=
  let J := t+c+16
  let h := Nat.log 2 J+1
  min (slotWindowCap t c) (J*(h+2*(Nat.log 2 h+1)+4))

theorem slotMatchedWindow_count (t c : ℕ) (ht : 512 ≤ t) :
    c + Nat.primeCounting t ≤ Nat.primeCounting (slotMatchedWindow t c) := by
  let J := t+c+16
  let h := Nat.log 2 J+1
  let L := h+2*(Nat.log 2 h+1)+4
  have hj : 16 ≤ J := by dsimp [J]; omega
  have h' : J ≤ Nat.primeCounting (J*L)+2 := primeCounting_product hj (by dsimp [L]; omega) (primeSearchProduct_le_pow J)
  have hpc : Nat.primeCounting t ≤ t+1 := by
    rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_range]
    simpa using (Finset.card_filter_le (s := Finset.range (t+1)) Nat.Prime)
  have hh : c+Nat.primeCounting t ≤ Nat.primeCounting (J*L) := by
    change t+c+16 ≤ Nat.primeCounting (J*L)+2 at h'
    omega
  have hOld := slotWindowCap_count (count:=c) ht
  change _ ≤ Nat.primeCounting (min (slotWindowCap t c) (J*L))
  rcases le_total (slotWindowCap t c) (J*L) with hp|hp
  · simpa only [min_eq_left hp] using hOld
  · simpa only [min_eq_right hp] using hh

theorem slotMatchedWindow_mono {t c t' c' : ℕ} (ht : t ≤ t') (hc : c ≤ c') :
    slotMatchedWindow t c ≤ slotMatchedWindow t' c' := by
  unfold slotMatchedWindow slotWindowCap guardedPrimeCap
  dsimp only
  gcongr

theorem threshold_le_slotMatchedWindow (t c : ℕ) : t ≤ slotMatchedWindow t c := by
  unfold slotMatchedWindow slotWindowCap
  dsimp only
  apply le_min
  · omega
  · exact (by omega : t ≤ t+c+16).trans (Nat.le_mul_of_pos_right _ (by omega))

@[fun_prop] theorem slotMatchedWindow_primrec : Primrec (fun z : ℕ × ℕ => slotMatchedWindow z.1 z.2) := by
  unfold slotMatchedWindow slotWindowCap guardedPrimeCap
  have hlog := FiniteCompiler.Effective.natLog_primrec 2 (by decide)
  dsimp only
  apply Primrec.nat_min.comp <;> fun_prop

end TranslationTiling.FiniteCompiler.Packed
