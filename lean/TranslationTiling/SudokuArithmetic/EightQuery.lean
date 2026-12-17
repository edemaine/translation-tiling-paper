import TranslationTiling.SudokuArithmetic.EightArithmetic
import TranslationTiling.SudokuArithmetic.ProjectedQueryGuards

namespace TranslationTiling.Sudoku.EightArithmetic
noncomputable section
set_option maxHeartbeats 4000000

open PairBoard (phase ProjectedMatch outgoing incoming)

def querySlope (j : Fin 3) : ℤ := ![0,-2,-3] j

def queryValue (j : Fin 3) (s : ℤ) := 1 + querySlope j * (s - 2)

def root (r : ℕ) (j : Fin 3) : Prop := queryValue j 0 = r

instance (r : ℕ) (j : Fin 3) : Decidable (root r j) := by unfold root; infer_instance

/-- At a root, the target column reads the digit of r itself. The column
r reads the digit of r times the successor of the slope. -/
def queryDigit (r : ℕ) (j : Fin 3) (s : ℕ) : ℤ :=
  if root r j ∧ s=0 then 1 else queryValue j s

/-- The repeated index in a root query keeps the sample type uniform.
The third distinct sample is supplied by the separate test at r. -/
def querySample (r : ℕ) (j i : Fin 3) : Column r :=
  atColumn r (if r = 5 then
    (![![0,2,3], ![2,2,0], ![2,3,5]] : Fin 3 → Fin 3 → ℕ) j i
  else
    (![![5,7,9], ![3,7,9], ![9,9,0]] : Fin 3 → Fin 3 → ℕ) j i)

def queriedColumn (r : ℕ) (j : Fin 3) (i : Column r) : Prop :=
  (∃ b, querySample r j b = i) ∨ (root r j ∧ i = atColumn r r)

instance (r : ℕ) (j : Fin 3) (i : Column r) : Decidable (queriedColumn r j i) := by
  unfold queriedColumn
  infer_instance

theorem mixed_query_disjoint : ∀ (j : Fin 3) (i k : Fin 6),
    queriedColumn 5 j i → queriedColumn 7 j k →
    position 5 i ≠ position 7 k := by decide +kernel

private theorem query_sample_units {r : ℕ} (hrs : r=5 ∨ r=7) :
    ∀ j i : Fin 3, ¬ (r:ℤ) ∣ queryDigit r j (position r (querySample r j i)) := by
  rcases hrs with rfl | rfl <;> decide +kernel

private theorem query_sample_check {r : ℕ} (hrs : r=5 ∨ r=7) :
    ∀ (j : Fin 3) (a b c : ZMod r), (a≠0 ∨ b≠0) → c≠0 →
      (∀ i : Fin 3, a * position r (querySample r j i) + b ≠ 0 →
        a * position r (querySample r j i) + b =
          c * (queryDigit r j (position r (querySample r j i)) : ZMod r)) →
      (root r j → b≠0 → b = c*((querySlope j+1 : ℤ) : ZMod r)) →
      a = c*(querySlope j : ZMod r) ∧ b = c*(queryValue j 0 : ZMod r) := by
  rcases hrs with rfl | rfl <;> decide +kernel

def Guard (r : ℕ) (j : Fin 3) (c : (ZMod r)ˣ) (V : Column r → (ZMod r)ˣ) : Prop :=
  (∀ i : Fin 3, (V (querySample r j i)).val =
    c.val * (queryDigit r j (position r (querySample r j i)) : ZMod r)) ∧
  (root r j → (V (atColumn r r)).val = c.val * ((querySlope j + 1 : ℤ) : ZMod r))

def Canonical (r : ℕ) (hp : r.Prime) (V : Column r → ℤ → (ZMod r)ˣ)
    (B : ZMod r) (K : ℕ) : Prop :=
  B ≠ 0 ∧ ∀ n m, m ≠ 0 → padicValInt r m ≤ K → (V n m).val = B*(lastDigit r hp m).val

private theorem root_position {r : ℕ} (hrs : r=5 ∨ r=7) : position r (atColumn r r)=r := by
  rcases hrs with rfl | rfl <;> rfl

private theorem root_value {r : ℕ} (j : Fin 3) (h : root r j) :
    queryValue j r = r*(querySlope j+1) := by
  unfold root at h
  unfold queryValue at h ⊢
  linear_combination h

private theorem root_units {r : ℕ} (hrs : r=5 ∨ r=7) :
    ∀ j : Fin 3, root r j → ¬ (r : ℤ) ∣ querySlope j + 1 := by
  rcases hrs with rfl | rfl <;> decide +kernel

theorem canonical_guard (r : ℕ) (hr : r.Prime) (hrs : r=5 ∨ r=7)
    {V : Column r → ℤ → (ZMod r)ˣ} {B : ZMod r} {K : ℕ}
    (hV : Canonical r hr V B K) (M : ℤ) (hM : M≠0)
    (j : Fin 3) (h0 : padicValInt r M≤K)
    (h1 : root r j → padicValInt r M+1≤K) :
    Guard r j (phase r hr B hV.1 M) (fun n => V n (M*queryValue j (position r n))) := by
  constructor
  · intro i
    dsimp only
    by_cases h : root r j ∧ position r (querySample r j i) = 0
    · rw [queryDigit,ite_eq_left h,h.2,Nat.cast_zero,show queryValue j 0 = r from h.1,mul_comm M]
      have hr0 : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr.ne_zero
      rw [hV.2 _ _ (mul_ne_zero hr0 hM) (by
        letI : Fact r.Prime := ⟨hr⟩
        rw [padicValInt.mul hr0 hM,padicValInt_self,add_comm]
        exact h1 h.1)]
      rw [show (r:ℤ)*M = (r:ℤ)^1*M by rw [pow_one],lastDigit_mul_prime_pow]
      simp [phase]
    have hu := query_sample_units hrs j i
    rw [queryDigit,ite_eq_right h] at hu ⊢
    obtain ⟨hz,hval,hdig⟩ := digit_mul_unit r hr hM hu
    rw [hV.2 _ _ hz (hval ▸ h0),hdig]
    simp only [phase,Units.val_mk0,mul_assoc]
  · intro hrel
    dsimp only
    rw [root_position hrs,root_value j hrel]
    let t := querySlope j+1
    have ht : ¬ (r : ℤ) ∣ t := root_units hrs j hrel
    obtain ⟨hnz,hval,hdig⟩ := digit_mul_unit r hr hM ht
    have hr0 : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr.ne_zero
    rw [show M*((r:ℤ)*(querySlope j+1)) = (r:ℤ)*(M*t) by dsimp [t]; ring]
    rw [hV.2 _ _ (mul_ne_zero hr0 hnz) (by
      letI : Fact r.Prime := ⟨hr⟩
      rw [padicValInt.mul hr0 hnz, padicValInt_self,hval]
      simpa [Nat.add_comm] using h1 hrel)]
    rw [show (r:ℤ)*(M*t) = (r:ℤ)^1*(M*t) by rw [pow_one],lastDigit_mul_prime_pow,hdig]
    simp only [phase,Units.val_mk0,mul_assoc,t]

def SelectedAgreement (r : ℕ) (S : Column r → Prop) (V : Column r → (ZMod r)ˣ)
    (a b : ℤ) : Prop :=
  ∀ n, S n → ∀ u, lowValuation r (a * position r n + b) = some u →
    u ≤ threshold r a → (V n).val = lowDigit r (a * position r n + b)

theorem guard_coefficients (r : ℕ) (hr : r.Prime) (hrs : r=5 ∨ r=7) (j : Fin 3)
    (c : (ZMod r)ˣ) (V : Column r → (ZMod r)ˣ) (hg : Guard r j c V)
    (a b : ℤ) (hab : ¬ (r:ℤ)∣a ∨ ¬ (r:ℤ)∣b) {S : Column r → Prop}
    (hs : ∀ i, S (querySample r j i)) (hx : root r j → S (atColumn r r))
    (ht : SelectedAgreement r S V a b) :
    (a:ZMod r)=c.val*(querySlope j:ZMod r) ∧ (b:ZMod r)=c.val*(queryValue j 0 : ZMod r) := by
  letI : Fact r.Prime := ⟨hr⟩
  apply query_sample_check hrs j _ _ c.val
    (by simpa only [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd] using hab) (Units.ne_zero _)
  · intro i hi
    let x := position r (querySample r j i)
    have hne : ((a*x+b:ℤ):ZMod r)≠0 := by push_cast; exact hi
    have hn : ¬ (r:ℤ)∣a*x+b := fun h => hne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr h)
    have hv := ht (querySample r j i) (hs i) 0 (lowValuation_zero_of_cast_ne _ _ hne) (Nat.zero_le _)
    rw [hg.1 i] at hv
    simpa only [x,lowDigit,ite_eq_right hn,Int.cast_add,Int.cast_mul,Int.cast_natCast] using hv.symm
  · intro hroot hb
    have hne : ((a*position r (atColumn r r)+b:ℤ):ZMod r)≠0 := by
      simpa [root_position hrs] using hb
    have hn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hne
    have hv := ht _ (hx hroot) 0 (lowValuation_zero_of_cast_ne _ _ hne) (Nat.zero_le _)
    rw [hg.2 hroot,lowDigit,ite_eq_right hn] at hv
    simpa [root_position hrs] using hv.symm

private theorem guard_root (r : ℕ) (hr : r.Prime) (hrs : r=5 ∨ r=7) (j : Fin 3)
    (c : (ZMod r)ˣ) (V : Column r → (ZMod r)ˣ) (hg : Guard r j c V)
    (hrel : root r j) (a b : ℤ)
    (ha : (a:ZMod r)=c.val*(querySlope j:ZMod r)) (hb : (b:ZMod r)=c.val*(queryValue j 0 : ZMod r))
    {S : Column r → Prop} (hx : S (atColumn r r))
    (ht : SelectedAgreement r S V a b) :
    lowValuation r b=some 1 := by
  letI : Fact r.Prime := ⟨hr⟩
  have hdv : ∀ k : Fin 3, root r k → ¬ (r : ℤ) ∣ querySlope k := by
    rcases hrs with rfl | rfl <;> decide +kernel
  have hds : (querySlope j : ZMod r) ≠ 0 :=
    fun hz => hdv j hrel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hz)
  have ha0 : (a:ZMod r)≠0 := by rw [ha]; exact mul_ne_zero (Units.ne_zero _) hds
  have hdiv : (r:ℤ)∣b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
    rw [hb,show queryValue j 0 = (r:ℤ) from hrel,Int.cast_natCast,ZMod.natCast_self,mul_zero]
  obtain ⟨z,hz⟩ := hdiv
  let n := atColumn r r
  have hn : position r n=r := root_position hrs
  have hr0 : (r:ℤ)≠0 := Int.natCast_ne_zero.mpr hr.ne_zero
  have he : a*position r n+b=(r:ℤ)*(z+a) := by
    rw [hn]; push_cast; linear_combination hz
  have hnot : ¬(r:ℤ)∣z := by
    intro hbad
    have hz0 : (z:ZMod r)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hbad
    have hzua : ¬(r:ℤ)∣z+a := by
      simpa only [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,hz0,zero_add] using ha0
    have hsq : ¬(r:ℤ)^2∣a*position r n+b := by
      rw [he,pow_two,Int.mul_dvd_mul_iff_left hr0]
      exact hzua
    have hdiv : (r:ℤ)∣a*position r n+b := ⟨_,he⟩
    have hv := ht n hx 1 (by simp [lowValuation,hdiv,hsq])
      (by simp [threshold,show ¬(r:ℤ)∣a by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using ha0])
    rw [lowDigit,if_pos hdiv,he,Int.mul_ediv_cancel_left _ hr0] at hv
    change (V (atColumn r r)).val=((z+a:ℤ):ZMod r) at hv
    rw [hg.2 hrel] at hv
    push_cast at hv
    rw [hz0,zero_add,ha] at hv
    apply Units.ne_zero c
    linear_combination hv
  have hsq : ¬(r:ℤ)^2∣b := by rw [hz,pow_two,Int.mul_dvd_mul_iff_left hr0]; exact hnot
  simp [lowValuation,show (r:ℤ)∣b from ⟨z,hz⟩,hsq]

def queriedValuation (r : ℕ) (j : Fin 3) := if root r j then 1 else 0

theorem guard_valuations (r : ℕ) (hr : r.Prime) (hrs : r=5 ∨ r=7) (j : Fin 3)
    (c : (ZMod r)ˣ) (V : Column r → (ZMod r)ˣ) (hg : Guard r j c V)
    (a b : ℤ) (hab : ¬ (r:ℤ)∣a ∨ ¬ (r:ℤ)∣b) {S : Column r → Prop}
    (hs : ∀ i, S (querySample r j i))
    (hx : root r j → S (atColumn r r))
    (ht : SelectedAgreement r S V a b) :
    lowValuation r (2*a+b)=some 0 ∧
    lowValuation r b=some (queriedValuation r j) ∧ queriedValuation r j≤threshold r a := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨ha,hb⟩ := guard_coefficients r hr hrs j c V hg a b hab hs hx ht
  have hsource : ((2*a+b : ℤ) : ZMod r) = c.val := by
    push_cast
    rw [ha,hb]
    simp only [queryValue,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_zero,Int.cast_ofNat]
    ring
  refine ⟨lowValuation_zero_of_cast_ne _ _ (by rw [hsource]; exact c.ne_zero),?_⟩
  unfold queriedValuation
  split
  · rename_i h
    have hv := guard_root r hr hrs j c V hg h a b ha hb (hx h) ht
    refine ⟨hv,?_⟩
    have hdiv : (r : ℤ) ∣ b := by
      by_contra hd
      simp [lowValuation,hd] at hv
    simp [threshold,primitive_slope_not_dvd r a b 0 hab (by simpa using hdiv)]
  · rename_i h
    have ht' : ∀ k : Fin 3, ¬ root r k → ¬ (r : ℤ) ∣ queryValue k 0 := by
      rcases hrs with rfl | rfl <;> decide +kernel
    refine ⟨lowValuation_zero_of_cast_ne _ _ ?_,Nat.zero_le _⟩
    rw [hb]
    exact mul_ne_zero c.ne_zero (fun hz => ht' j h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hz))

end
end TranslationTiling.Sudoku.EightArithmetic
