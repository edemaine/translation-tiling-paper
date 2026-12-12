import TranslationTiling.Compiler.RankedAxisEstimate

namespace TranslationTiling.Compiler.Size
open FiniteCompiler FiniteCompiler.SharedCoordinates FiniteCompiler.Packed FiniteCompiler.Effective Compiler.Effective


set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 10000
attribute [local irreducible] slotSearchCap AxisParameters.axisFallbackCap RankedAxisParameters.primeCap
  RankedAxis.radix RankedAxis.peakWeight reservedCap rankedDeckCap rankedEstimate

private abbrev axisCap := AxisParameters.axisFallbackCap

private def A : ℕ := slotWindowCap SlotParameters.slotBasePrimeCap (8*8)

private def primeEstimate (j : ℕ) : ℕ :=
  let h := Nat.log 2 j+1
  j*(h+2*(Nat.log 2 h+1)+4)

private def primeBound (K : ℕ) : ℕ := primeEstimate (7*(16*K)+7*A^2+16)

private theorem axisCapEight_eq : axisCap 8 = 4128 := by
  unfold axisCap AxisParameters.axisFallbackCap
  apply slotSearchCap_eq_short (by decide) (by decide)
  let primes : List ℕ := [2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549]
  have h : ∀ p ∈ primes, p ∈ slotPrimeInterval 2048 4128 := by
    simp only [primes,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
      mem_slotPrimeInterval]
    norm_num
  have hs : primes.toFinset ⊆ (slotPrimeInterval 2048 4128).toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (h p (List.mem_toFinset.mp hp))
  exact (show 64 ≤ primes.toFinset.card by decide).trans
    ((Finset.card_le_card hs).trans (List.toFinset_card_le _))

private theorem axisCapEight_le : axisCap 8 ≤ A := by
  rw [axisCapEight_eq]
  decide +kernel

private theorem primeEstimate_mono {a b : ℕ} (h : a≤b) : primeEstimate a≤primeEstimate b := by
  unfold primeEstimate
  apply Nat.mul_le_mul h
  have h₁ := Nat.add_le_add_right (Nat.log_mono_right (b := 2) h) 1
  have h₂ := Nat.add_le_add_right (Nat.log_mono_right (b := 2) h₁) 1
  exact Nat.add_le_add_right (Nat.add_le_add h₁ (Nat.mul_le_mul_left 2 h₂)) 4

private def deckRest (K : ℕ) : ℕ :=
  let S := 16*K
  3000+20*(2*S+64)+2*S+(5*S+32)*(85+2*S+K)+2*K*5^8

private def stackLog (K : ℕ) : ℕ :=
  max (Nat.clog 2 (primeBound K)) (max 12 (1+max (Nat.clog 2 (deckRest K)) (7+64*K+16*K)))

/-- A bound on the base-two logarithm of the finite width-eight assembly estimate. -/
def midExponent (K : ℕ) : ℕ :=
  let v := Nat.clog 2 (primeBound K)
  let z := stackLog K
  2000+9*(16*K)*v+64*Nat.clog 2 A+2*z+6+Nat.clog 2 (z+2)+2*(max 68 (88*v)+1)

private theorem pow_clog (n : ℕ) : n ≤ (2:ℕ)^Nat.clog 2 n :=
  (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mp le_rfl


private theorem midPrimeAbstract {k K a : ℕ} (hk : k≤K) (ha : axisCap 8≤a) :
    RankedAxisParameters.primeCap 8 (2*k*8) ≤ primeEstimate (7*(16*K)+7*a^2+16) := by
  have hk' : 2*k*8≤16*K := by
    rw [show 2*k*8=16*k by ring]
    exact Nat.mul_le_mul_left 16 hk
  have ha' : 4128≤a := axisCapEight_eq ▸ ha
  have hsum : 7*(2*k*8)+7*(4128:ℕ)^2+16 ≤ 7*(16*K)+7*a^2+16 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 7 hk')
      (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left ha' 2))) 16
  unfold RankedAxisParameters.primeCap primeEstimate
  dsimp only
  rw [show AxisParameters.axisFallbackCap 8 = 4128 from axisCapEight_eq]
  have h₁ := Nat.add_le_add_right (Nat.log_mono_right (b := 2) hsum) 1
  have h₂ := Nat.add_le_add_right (Nat.log_mono_right (b := 2) h₁) 1
  exact Nat.mul_le_mul hsum
    (Nat.add_le_add_right (Nat.add_le_add h₁ (Nat.mul_le_mul_left 2 h₂)) 4)

private theorem midPrime {k K : ℕ} (hk : k≤K) :
    RankedAxisParameters.primeCap 8 (2*k*8) ≤ primeBound K :=
  midPrimeAbstract hk axisCapEight_le


private theorem midDeck {k K : ℕ} (hk : k≤K) :
    rankedDeckCap k 8 (RankedAxis.radix 8 (RankedAxis.peakWeight 8)^k) ≤ 2^stackLog K := by
  let R := RankedAxis.radix 8 (RankedAxis.peakWeight 8)
  have hR : R ≤ 2^32 := (RankedAxis.radix_le 8 _).trans (by decide)
  have hd : R^k ≤ 2^(32*K) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hR k).trans
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)^32) hk)
  have hs : (2:ℕ)^((2*k*8)) ≤ 2^(16*K) := Nat.pow_le_pow_right (by decide) (by omega)
  have htail : 72*(R^k)^2*2^(2*k*8) ≤ 2^(7+64*K+16*K) := by
    calc
      _ ≤ (2:ℕ)^7*(2^(32*K))^2*2^(16*K) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hd 2)) hs
      _ = _ := by rw [← pow_mul,←pow_add,←pow_add]; congr 1; omega
  let e := max (Nat.clog 2 (deckRest K)) (7+64*K+16*K)
  have hrest : 3000+20*(2*(2*k*8)+64)+2*(2*k*8)+
      (5*(2*k*8)+32)*(85+2*(2*k*8)+k)+2*k*5^8 ≤ deckRest K := by
    have hi : 2*k*8 ≤ 16*K := by omega
    unfold deckRest
    dsimp only
    gcongr
  have h₁ : deckRest K ≤ 2^e :=
    (pow_clog _).trans (Nat.pow_le_pow_right (by decide) (le_max_left ..))
  have h₂ : (2:ℕ)^(7+64*K+16*K) ≤ 2^e :=
    Nat.pow_le_pow_right (by decide) (le_max_right ..)
  have hz : e+1≤stackLog K := by
    rw [Nat.add_comm e 1]
    change 1+e≤max (Nat.clog 2 (primeBound K)) (max 12 (1+e))
    exact (le_max_right 12 (1+e)).trans (le_max_right (Nat.clog 2 (primeBound K)) _)
  calc
    _ ≤ 2^e+2^e := by
      unfold rankedDeckCap
      dsimp only
      have he : 21+2*(2*k*8)+8*8+k=85+2*(2*k*8)+k := by omega
      rw [he]
      exact Nat.add_le_add (hrest.trans h₁) (htail.trans h₂)
    _ = 2^(e+1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hz


private theorem midStack {X P z : ℕ} (hX : X≤2^z) (hP : P≤2^z) :
    reservedCap X P ≤ 2^(2*z+6+Nat.clog 2 (z+2)) := by
  have hxlog : Stacking.differenceLog X ≤ z+2 := by
    unfold Stacking.differenceLog
    have hm := Nat.log_mono_right (b:=2) (Nat.mul_le_mul_left 2 hX)
    rw [show 2*(2:ℕ)^z=2^(z+1) by rw [pow_succ,mul_comm],Nat.log_pow (by decide)] at hm
    omega
  have hp := (by omega : z≤2*z)
  have hP' := hP.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hp)
  have hSq : X^2 ≤ (2:ℕ)^(2*z) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left hX 2
  have hpos : 1≤(2:ℕ)^(2*z) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2*(20*2^(2*z)*(z+2)+2^(2*z)+3) := by
      unfold reservedCap reservedThreshold
      gcongr
    _ ≤ 2^(2*z+6)*(z+2) := by rw [pow_add]; nlinarith
    _ ≤ _ := by rw [pow_add 2 (2*z+6)]; exact Nat.mul_le_mul_left _ (pow_clog _)


theorem rankedEstimate_widthEight_le {k K : ℕ} (hk : k≤K) :
    rankedEstimate k 8 ≤ 2^midExponent K := by
  let P := RankedAxisParameters.primeCap 8 (2*k*8)
  let X := SlotParameters.stackTestCap P
    (rankedDeckCap k 8 ((RankedAxis.radix 8 (RankedAxis.peakWeight 8))^k))
  let v := Nat.clog 2 (primeBound K)
  let z := stackLog K
  have hA : 4128 ≤ (2:ℕ)^Nat.clog 2 A :=
    (axisCapEight_eq ▸ axisCapEight_le).trans (pow_clog _)
  have hP : P≤(2:ℕ)^v := (midPrime hk).trans (pow_clog _)
  have hvz : v≤z := le_max_left ..
  have hP' := hP.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hvz)
  have hX : X≤(2:ℕ)^z := by
    unfold X SlotParameters.stackTestCap
    refine max_le ?_ (max_le hP' (midDeck hk))
    have : 12≤z := (le_max_left 12 _).trans (le_max_right _ _)
    exact (by decide : 2313 ≤ (2:ℕ)^12).trans (Nat.pow_le_pow_right (by decide) this)
  have hrad : rankedRadius P 8 ≤ (2:ℕ)^max 68 (88*v) := by
    unfold rankedRadius
    refine max_le ?_ ?_
    · exact ((by simp [fourValueRadius]) : fourValueRadius 0≤(2:ℕ)^68).trans
        (Nat.pow_le_pow_right (by decide) (le_max_left ..))
    · calc
        P^(11*8) ≤ ((2:ℕ)^v)^88 := Nat.pow_le_pow_left hP 88
        _ = 2^(88*v) := by rw [← pow_mul,mul_comm v]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (le_max_right ..)
  have hrad' : (rankedRadius P 8+1)^2 ≤ (2:ℕ)^(2*(max 68 (88*v)+1)) := by
    rw [mul_comm 2,pow_mul]
    apply Nat.pow_le_pow_left _ 2
    rw [pow_succ]
    have hp : 1≤(2:ℕ)^max 68 (88*v) := Nat.one_le_pow _ _ (by decide)
    omega
  have hbase : 10^32*order (fourValueLayout 0) ≤ (2:ℕ)^2000 := by
    have hb : order (fourValueLayout 0) ≤ (2:ℕ)^1893 := by
      rw [fourValueLayout_order]
      simpa only [Nat.mul_zero,pow_zero,Nat.mul_one] using fourValueRows_order_bound 0
    calc
      _ ≤ (2:ℕ)^107*2^1893 := Nat.mul_le_mul (by decide) hb
      _ = _ := by rw [←pow_add]
  have hmono : 9*(2*k*8) ≤ 9*(16*K) := by omega
  have hpow : P^(9*(2*k*8)) ≤ (2:ℕ)^(9*(16*K)*v) := by
    calc
      _ ≤ ((2:ℕ)^v)^(9*(16*K)) := (Nat.pow_le_pow_left hP _).trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hmono)
      _ = _ := by rw [←pow_mul,mul_comm v]
  have hF : (4128:ℕ)^(8*8) ≤ (2:ℕ)^(64*Nat.clog 2 A) := by
    rw [show (8:ℕ)*8=64 by decide,mul_comm 64,pow_mul]
    exact Nat.pow_le_pow_left hA 64
  unfold rankedEstimate
  dsimp only
  rw [show AxisParameters.axisFallbackCap 8 = 4128 from axisCapEight_eq]
  change 10^32*order (fourValueLayout 0)*(P^(9*(2*k*8))*4128^(8*8))*
    reservedCap X P*(rankedRadius P 8+1)^2 ≤ _
  calc
    _ ≤ 2^2000*(2^(9*(16*K)*v)*2^(64*Nat.clog 2 A))*
      2^(2*z+6+Nat.clog 2 (z+2))*2^(2*(max 68 (88*v)+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hbase (Nat.mul_le_mul hpow hF)) (midStack hX hP')) hrad'
    _ = _ := by
      simp only [← pow_add]
      apply congrArg (fun e : ℕ => (2:ℕ)^e)
      change 2000+(9*(16*K)*v+64*Nat.clog 2 A)+(2*z+6+Nat.clog 2 (z+2))+
        2*(max 68 (88*v)+1) = 2000+9*(16*K)*v+64*Nat.clog 2 A+2*z+6+
          Nat.clog 2 (z+2)+2*(max 68 (88*v)+1)
      ring

end TranslationTiling.Compiler.Size
