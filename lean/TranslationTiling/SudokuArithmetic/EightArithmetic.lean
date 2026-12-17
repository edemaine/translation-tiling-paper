import TranslationTiling.SudokuArithmetic.Congruence
import TranslationTiling.SudokuArithmetic.EightPatchGlobal

/-! Arithmetic classification on six columns. -/
namespace TranslationTiling.Sudoku.EightArithmetic
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Column (_r : ℕ) := Fin 6
def position (r : ℕ) (n : Column r) : ℕ := EightPatch.position r n.val
theorem prefix_width (r : ℕ) : 4≤6 := by decide

def atColumn (r n : ℕ) : Fin 6 :=
  if r=5 then
    if n=2 then 1 else if n=3 then 2 else if n=9 then 3 else if n=5 then 4 else if n=7 then 5 else 0
  else
    if n=1 then 1 else if n=2 then 2 else if n=5 then 3 else if n=7 then 4 else if n=9 then 5 else 0

/-- One arithmetic component on the retained column set. -/
def ArithmeticLineRule (r : ℕ) (V : (Column r) → ℤ → (ZMod r)ˣ) : Prop :=
  ∀ d e : ℤ, ∃ a b : ℤ,
    (¬ (r : ℤ) ∣ a ∨ ¬ (r : ℤ) ∣ b) ∧
    ∀ n u, lowValuation r (a * (position r n) + b) = some u → u ≤ threshold r a →
      (V n (d * (position r n) + e)).val = lowDigit r (a * (position r n) + b)

/-- On a primitive line, valuation one can occur only when the slope is a unit. -/
theorem primitive_slope_not_dvd (r : ℕ) (a b n : ℤ)
    (hprim : ¬ (r : ℤ) ∣ a ∨ ¬ (r : ℤ) ∣ b) (ht : (r : ℤ) ∣ a * n + b) :
    ¬ (r : ℤ) ∣ a := by
  intro ha
  have hb : (r : ℤ) ∣ b := by
    have h := dvd_sub ht (dvd_mul_of_dvd_left ha n)
    simpa only [add_sub_cancel_left] using h
  exact hprim.elim (fun h => h ha) (fun h => h hb)

theorem arithmetic_tests (r : ℕ) (V : (Column r) → (ZMod r)ˣ) (a b : ℤ)
    (hprim : ¬ (r : ℤ) ∣ a ∨ ¬ (r : ℤ) ∣ b)
    (hV : ∀ n u, lowValuation r (a * (position r n) + b) = some u → u ≤ threshold r a →
      (V n).val = lowDigit r (a * (position r n) + b)) (n : (Column r)) :
    (¬ (r : ℤ) ∣ a * (position r n) + b → (V n).val = ((a * (position r n) + b : ℤ) : ZMod r)) ∧
    ((r : ℤ) ∣ a * (position r n) + b → ¬ (r : ℤ) ^ 2 ∣ a * (position r n) + b →
      (V n).val = (((a * (position r n) + b) / r : ℤ) : ZMod r)) := by
  constructor
  · intro ht
    have hv : lowValuation r (a * (position r n) + b) = some 0 := by simp [lowValuation, ht]
    simpa only [lowDigit, if_neg ht] using hV n 0 hv (Nat.zero_le _)
  · intro ht ht2
    have ha := primitive_slope_not_dvd r a b (position r n) hprim ht
    have hv : lowValuation r (a * (position r n) + b) = some 1 := by simp [lowValuation, ht, ht2]
    simpa only [lowDigit, if_pos ht] using hV n 1 hv (by simp [threshold, ha])

def FullAffineApproximation {r : ℕ} (V : (Column r) → ℤ → (ZMod r)ˣ)
    (A B C : ZMod r) : Prop :=
  (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ ∀ (n : (Column r)) (m : ℤ),
    A * ((position r n) : ZMod r) + B * (m : ZMod r) + C ≠ 0 →
    (V n m).val = A * ((position r n) : ZMod r) + B * (m : ZMod r) + C

open ArithmeticRule in
theorem arithmeticLineRule_affine (r : ℕ) (V : (Column r) → ℤ → (ZMod r)ˣ)
    (hV : ArithmeticLineRule r V) (d e : ℤ) :
    ∃ a b : ZMod r, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ n : (Column r),
      a * ((position r n) : ZMod r) + b ≠ 0 →
        (V n (d * (position r n) + e)).val = a * ((position r n) : ZMod r) + b := by
  obtain ⟨a, b, hab, ht⟩ := hV d e
  refine ⟨(a : ZMod r), (b : ZMod r), ?_, ?_⟩
  · simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hab
  · intro n hn
    have hnd : ¬ (r : ℤ) ∣ a * (position r n) + b := by
      intro hd
      apply hn
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * (position r n) + b) r).mpr hd
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      (arithmetic_tests r (fun n => V n (d * (position r n) + e)) a b hab ht n).1 hnd

def arithmeticReparametrize {r : ℕ} (V : (Column r) → ℤ → (ZMod r)ˣ)
    (a u v : ℤ) : (Column r) → ℤ → (ZMod r)ˣ :=
  fun n m => V n (a * m + u * (position r n) + v)

theorem arithmeticReparametrize_lineRule {r : ℕ} {V : (Column r) → ℤ → (ZMod r)ˣ}
    (hV : ArithmeticLineRule r V) (a u v : ℤ) :
    ArithmeticLineRule r (arithmeticReparametrize V a u v) := by
  intro d e
  obtain ⟨b, c, hbc, ht⟩ := hV (a * d + u) (a * e + v)
  refine ⟨b, c, hbc, ?_⟩
  intro n t hn hs
  have he : a * (d * ((position r n) : ℤ) + e) + u * (position r n) + v =
      (a * d + u) * (position r n) + (a * e + v) := by ring
  simpa only [arithmeticReparametrize, he] using ht n t hn hs

/-- On the stride-six restriction, integral points of each rational line
come from a single original integer line. -/
theorem sixth_lines {r : ℕ} {V : Column r → ℤ → (ZMod r)ˣ}
    (hV : ArithmeticLineRule r V) : EightPatch.LineRule (fun i m => V i (6*m)) := by
  intro d e
  obtain ⟨a,b,h,ht⟩ := arithmeticLineRule_affine r V hV d e
  refine ⟨a,b,h,?_⟩
  intro n y hy hz
  dsimp only
  rw [hy]
  exact ht n hz

theorem sixth_arithmetic {r : ℕ} {V : Column r → ℤ → (ZMod r)ˣ}
    (hV : ArithmeticLineRule r V) : ArithmeticLineRule r (fun i m => V i (6*m)) := by
  have he : arithmeticReparametrize V 6 0 0 = fun i m => V i (6*m) := by
    funext i m
    simp [arithmeticReparametrize]
  rw [← he]
  exact arithmeticReparametrize_lineRule hV 6 0 0

theorem reparametrize_sixth_lines {r : ℕ} {V : Column r → ℤ → (ZMod r)ˣ}
    (h : EightPatch.LineRule V) (a u v : ℤ) :
    EightPatch.LineRule (arithmeticReparametrize V a u v) := by
  intro d e
  obtain ⟨b,c,hbc,ht⟩ := h (a*d+6*u) (a*e+6*v)
  refine ⟨b,c,hbc,?_⟩
  intro n y hy hz
  exact ht n (a*y+u*EightPatch.position r n.val+v) (by linear_combination a*hy) hz

theorem FullAffineApproximation.reparametrize {r : ℕ} {V : (Column r) → ℤ → (ZMod r)ˣ}
    {A B C : ZMod r} (hp : r.Prime) (hH : FullAffineApproximation V A B C) (a u v : ℤ)
    (hB : B ≠ 0) (ha : (a : ZMod r) ≠ 0) :
    FullAffineApproximation (arithmeticReparametrize V a u v)
      (A + B * (u : ZMod r)) (B * (a : ZMod r)) (C + B * (v : ZMod r)) := by
  let : Fact r.Prime := ⟨hp⟩
  refine ⟨Or.inr (Or.inl (mul_ne_zero hB ha)), ?_⟩
  intro n m hm
  have he : A * ((position r n) : ZMod r) + B * ((a * m + u * (position r n) + v : ℤ) : ZMod r) + C =
      (A + B * (u : ZMod r)) * (position r n) + (B * (a : ZMod r)) * (m : ZMod r) +
        (C + B * (v : ZMod r)) := by
    push_cast
    ring
  exact (hH.2 n _ (by rwa [he])).trans he

theorem FullAffineApproximation.nonconstant {r : ℕ} (hp : r.Prime)
    (hlarge : 4 < r) {V : (Column r) → ℤ → (ZMod r)ˣ} {A B C : ZMod r}
    (hH : FullAffineApproximation V A B C) (hB : B ≠ 0) :
    ∀ n, ∃ m m', V n m ≠ V n m' := by
  let : Fact r.Prime := ⟨hp⟩
  have h12 : (1 : ZMod r) ≠ 2 := by
    intro he
    have hh := congrArg (fun z : ZMod r => z.val) he
    rw [ZMod.val_one_eq_one_mod, ZMod.val_two_eq_two_mod,
      Nat.mod_eq_of_lt (by omega : 1 < r), Nat.mod_eq_of_lt (by omega : 2 < r)] at hh
    omega
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < r)
      ((ZMod.natCast_eq_zero_iff 2 r).mp he)
  intro n
  have exists_value (t : ZMod r) :
      ∃ m : ℤ, A * ((position r n) : ZMod r) + B * (m : ZMod r) + C = t := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (B⁻¹ * (t - A * ((position r n) : ZMod r) - C))
    refine ⟨m, ?_⟩
    rw [hm, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
    ring
  obtain ⟨m, hm⟩ := exists_value 1
  obtain ⟨m', hm'⟩ := exists_value 2
  refine ⟨m, m', ?_⟩
  intro he
  have hval := congrArg (fun z : (ZMod r)ˣ => z.val) he
  rw [hH.2 n m (by rw [hm]; exact one_ne_zero), hm,
    hH.2 n m' (by rw [hm']; exact h2), hm'] at hval
  exact h12 hval

theorem normalized_line_coefficients {r : ℕ} (hp : r.Prime) (hr : r=5 ∨ r=7) {V : (Column r) → ℤ → (ZMod r)ˣ} {B : ZMod r}
    (hH : FullAffineApproximation V 0 B 0) (hB : B ≠ 0)
    (d e a b : ℤ) (hab : ¬ (r : ℤ) ∣ a ∨ ¬ (r : ℤ) ∣ b)
    (ht : ∀ n u, lowValuation r (a * (position r n) + b) = some u → u ≤ threshold r a →
      (V n (d * (position r n) + e)).val = lowDigit r (a * (position r n) + b))
    (hde : (d : ZMod r) ≠ 0 ∨ (e : ZMod r) ≠ 0) :
    (a : ZMod r) = B * (d : ZMod r) ∧ (b : ZMod r) = B * (e : ZMod r) := by
  let : Fact r.Prime := ⟨hp⟩
  have hab' : (a : ZMod r) ≠ 0 ∨ (b : ZMod r) ≠ 0 := by
    simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hab
  have hBdBe : B * (d : ZMod r) ≠ 0 ∨ B * (e : ZMod r) ≠ 0 :=
    hde.imp (mul_ne_zero hB) (mul_ne_zero hB)
  let c : Fin 4 → Column r := fun k => ⟨k.val,by have := k.isLt; omega⟩
  let x : Fin 4 → ZMod r := fun i => (position r (c i) : ZMod r)
  have hx : Function.Injective x := by
    exact EightPatch.prefix_injective hr
  obtain ⟨i, j, hij, hi, hi', hj, hj'⟩ :=
    ArithmeticRule.two_common_nonzero_of_four x hx (a : ZMod r) (b : ZMod r)
      (B * (d : ZMod r)) (B * (e : ZMod r)) hab' hBdBe
  have agrees (k : Fin 4) (hk : (a : ZMod r) * x k + (b : ZMod r) ≠ 0)
      (hk' : (B * (d : ZMod r)) * x k + B * (e : ZMod r) ≠ 0) :
      (a : ZMod r) * x k + (b : ZMod r) =
        (B * (d : ZMod r)) * x k + B * (e : ZMod r) := by
    have hn : ¬ (r : ℤ) ∣ a * position r (c k) + b := by
      intro hd
      apply hk
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, x] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hd
    have htest := (arithmetic_tests r _ a b hab ht (c k)).1 hn
    have hform : 0 * (position r (c k) : ZMod r) + B * ((d * position r (c k) + e : ℤ) : ZMod r) + 0 =
        (B * (d : ZMod r)) * x k + B * (e : ZMod r) := by
      simp only [x, zero_mul, zero_add, add_zero, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      ring
    have happrox := hH.2 (c k) _ (by rwa [hform])
    have hh : (a : ZMod r) * x k + (b : ZMod r) =
        (V (c k) (d * position r (c k) + e)).val := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, x] using htest.symm
    exact hh.trans (happrox.trans hform)
  exact ArithmeticRule.affine_coefficients_eq_of_two (fun he => hij (hx he))
    (agrees i hi hi') (agrees j hj hj')

def pairBase (_p : ℕ) (i : Fin 2) : ℕ := if i=0 then 0 else 2

/-- Restrictions to the adjacent members of a residue fibre after rescaling:
the predictions have to agree at every point at which both are nonzero. -/
def Transition (p : ℕ) (B A B' C : ZMod p) :=
  ∀ i : Fin 2, ∀ d t : ZMod p, d ≠ 0 → ∃ z : ZMod p, ∀ k : Fin 2,
    let s := pairBase p i
    let old := z + B*d*(k.val:ZMod p)
    let new := A*(s:ZMod p) + B'*(t + d*(k.val:ZMod p)) + C
    old ≠ 0 → new ≠ 0 → old = new

/-- For unit B, a nonzero constant prediction cannot satisfy the two slopes
1 and 2 on the same pair. -/
private def pairRejectsConstant (p : ℕ) := ∀ B U : ZMod p, B≠0 → U≠0 →
  ∃ d : Fin 2, ∀ z : ZMod p, ∃ k : Fin 2,
    let v := z + B*((d.val+1:ℕ):ZMod p)*(k.val:ZMod p)
    v ≠ 0 ∧ v ≠ U

private def pairIdentifiesSlope (p : ℕ) := ∀ B B' : ZMod p, B≠0 → B'≠0 → B'≠B →
  ∃ U : ZMod p, ∀ z : ZMod p, ∃ k : Fin 2,
    let u := z+B*(k.val:ZMod p)
    let v := U+B'*(k.val:ZMod p)
    u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v

private theorem reject {p : ℕ} (hp : p=5 ∨ p=7) : pairRejectsConstant p := by
  rcases hp with rfl|rfl <;> unfold pairRejectsConstant <;> decide +kernel

private theorem slope {p : ℕ} (hp : p=5 ∨ p=7) : pairIdentifiesSlope p := by
  rcases hp with rfl|rfl <;> unfold pairIdentifiesSlope <;> decide +kernel

private theorem hits {p : ℕ} (hp : p=5 ∨ p=7) (A C : ZMod p) (h : A≠0 ∨ C≠0) :
    ∃ i : Fin 2, A*(pairBase p i : ZMod p)+C ≠ 0 := by
  have h' : ∀ (A C : ZMod p), A≠0 ∨ C≠0 → ∃ i : Fin 2,
      A*(pairBase p i : ZMod p)+C ≠ 0 := by
    rcases hp with rfl|rfl <;> decide +kernel
  exact h' A C h

/-- The two pairs suffice at every valuation depth. -/
theorem rescale_slope {p : ℕ} (hr : p=5 ∨ p=7) (B A B' C : ZMod p)
    (hB : B≠0) (hn : A≠0 ∨ B'≠0 ∨ C≠0) (tr : Transition p B A B' C) : B'=B := by
  have hprime : Nat.Prime p := by rcases hr with rfl|rfl <;> decide
  let : Fact p.Prime := ⟨hprime⟩
  have hB' : B'≠0 := by
    intro he
    have hAC : A≠0 ∨ C≠0 := by simpa [he] using hn
    obtain ⟨i,hi⟩ := hits hr A C hAC
    obtain ⟨d,hd⟩ := reject hr B (A*(pairBase p i : ZMod p)+C) hB hi
    have hd' : ((d.val+1:ℕ):ZMod p) ≠ 0 := by
      intro hz
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := d.isLt; rcases hr with rfl|rfl <;> omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    obtain ⟨z,hz⟩ := tr i ((d.val+1:ℕ):ZMod p) 0 hd'
    obtain ⟨k,hv,hneq⟩ := hd z
    exact hneq (by simpa [he] using hz k hv (by simpa [he] using hi))
  by_contra hh
  obtain ⟨U,hu⟩ := slope hr B B' hB hB' hh
  have hx : B' * ((B')⁻¹ * (U - C)) = U-C := by
    rw [←mul_assoc,mul_inv_cancel₀ hB',one_mul]
  obtain ⟨z,hz⟩ := tr 0 1 ((B')⁻¹ * (U-C)) one_ne_zero
  obtain ⟨k,hk,hk',hne⟩ := hu z
  have conv : A*(pairBase p 0 : ZMod p) + B'*((B')⁻¹*(U-C) + 1*(k.val:ZMod p)) + C =
      U+B'*(k.val:ZMod p) := by
    simp only [pairBase,ite_true,Nat.cast_zero,mul_zero,zero_add,one_mul,mul_add,hx]
    abel
  apply hne
  simpa only [conv,mul_one] using hz k (by simpa only [mul_one] using hk) (by rwa [conv])


/-- The old normalized line rule on values of valuation one. -/
def NormalizedLines (p : ℕ) (V : Fin 6 → ℤ → ZMod p) (B : ZMod p) :=
  ∀ d e : ℤ, (d : ZMod p) ≠ 0 → ∃ a b : ℤ,
    (a : ZMod p) = B*(d : ZMod p) ∧ (b : ZMod p) = B*(e : ZMod p) ∧
    ∀ n z, a*(position p n:ℤ)+b=(p:ℤ)*z → (z:ZMod p)≠0 → V n (d*(position p n:ℤ)+e)=(z:ZMod p)

private theorem has_pair {p : ℕ} (hr : p=5 ∨ p=7) (i k : Fin 2) :
    ∃ n : Fin 6, position p n = pairBase p i+p*k.val := by
  have h : ∀ i k : Fin 2, ∃ n : Fin 6, position p n=pairBase p i+p*k.val := by
    rcases hr with rfl|rfl <;> decide +kernel
  exact h i k

/-- A primitive affine witness on the original integer line supplies the
offset in the finite transition on both chosen pairs of columns. -/
theorem transition_of_lines {p : ℕ} (hr : p=5 ∨ p=7)
    (V : Fin 6 → ℤ → ZMod p) (B A B' C : ZMod p) (h : NormalizedLines p V B)
    (next : ∀ n (m : ℤ), A*(position p n:ZMod p)+B'*(m:ZMod p)+C ≠ 0 →
      V n ((p:ℤ)*m)=A*(position p n:ZMod p)+B'*(m:ZMod p)+C) : Transition p B A B' C := by
  intro i d t hd
  obtain ⟨D,hD⟩ := ZMod.intCast_surjective d
  obtain ⟨T,hT⟩ := ZMod.intCast_surjective t
  let j := pairBase p i
  let e : ℤ := (p:ℤ)*T-D*(j:ℤ)
  obtain ⟨a,b,ha,hb,hw⟩ := h D e (by rwa [hD])
  have hzero : ((a*(j:ℤ)+b : ℤ):ZMod p)=0 := by
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ha,hb,e,Int.cast_sub,
      ZMod.natCast_self,zero_mul,zero_sub]
    ring
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  refine ⟨(z:ZMod p),?_⟩
  intro k
  dsimp only
  intro hOld hNew
  obtain ⟨n,hn⟩ := has_pair hr i k
  have hn' : (position p n:ℤ)=(j:ℤ)+(p:ℤ)*(k.val:ℤ) := by exact_mod_cast hn
  have hnF : (position p n:ZMod p)=(j:ZMod p) := by simp [hn,j]
  have hg : a*(position p n:ℤ)+b = (p:ℤ)*(z+a*k.val) := by rw [hn']; linear_combination hz
  have harg : D*(position p n:ℤ)+e=(p:ℤ)*(T+D*k.val) := by rw [hn']; dsimp [e]; ring
  have hc : ((z+a*k.val:ℤ):ZMod p)=(z:ZMod p)+B*d*(k.val:ZMod p) := by push_cast; rw [ha,hD]
  have hc' : ((T+D*k.val:ℤ):ZMod p)=t+d*(k.val:ZMod p) := by push_cast; rw [hD,hT]
  have h₁ := hw n (z+a*k.val) hg (by rwa [hc])
  have h₂ := next n (T+D*k.val) (by rwa [hnF,hc'])
  rw [harg,hc] at h₁
  rw [hnF,hc'] at h₂
  exact h₁.symm.trans h₂


private theorem normalized_lines {r : ℕ} (hp : r.Prime) (hr : r=5 ∨ r=7)
    {V : Column r → ℤ → (ZMod r)ˣ} (hV : ArithmeticLineRule r V)
    {B : ZMod r} (hB : B ≠ 0) (hH : FullAffineApproximation V 0 B 0) :
    NormalizedLines r (fun n m => (V n m).val) B := by
  letI : Fact r.Prime := ⟨hp⟩
  · intro d e hd
    obtain ⟨a,b,hab,ht⟩ := hV d e
    obtain ⟨ha,hb⟩ := normalized_line_coefficients hp hr hH hB d e a b hab ht (Or.inl hd)
    refine ⟨a,b,ha,hb,?_⟩
    intro n z he hz
    have hdiv : (r : ℤ) ∣ a * position r n + b := ⟨z,he⟩
    have hnd : ¬ (r : ℤ) ^ 2 ∣ a * position r n + b := by
      rw [he,pow_two,Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)]
      exact fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr h)
    change (V n (d*position r n+e)).val = (z : ZMod r)
    rw [(arithmetic_tests r _ a b hab ht n).2 hdiv hnd,he,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)]

/-- On each repeated residue, the old line through the two rescaled
entries predicts their difference wherever neither prediction vanishes. -/
private theorem next_pairs {r : ℕ} [Fact r.Prime] (hr : r=5 ∨ r=7)
    {V : Column r → ℤ → (ZMod r)ˣ} {B : ZMod r}
    (h : NormalizedLines r (fun n m => (V n m).val) B) :
    EightPatch.Pairs (arithmeticReparametrize V r 0 0) B (-2) := by
  intro k i j hij
  let s := EightPatch.left r k
  let t := EightPatch.right k
  let d : ℤ := j.val-(i.val:ℤ)
  let e : ℤ := r*(-2+(i.val:ℤ))-d*(position r s)
  have hd : (d : ZMod r) ≠ 0 := by
    have test : ∀ i j : Fin 4, i≠j → (j.val-i.val:ZMod r)≠0 := by
      intro i j hne heq
      have ht := congrArg ZMod.val (sub_eq_zero.mp heq)
      rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show j.val < r by omega),
        Nat.mod_eq_of_lt (show i.val < r by omega)] at ht
      exact hne (Fin.ext ht.symm)
    simpa only [d,Int.cast_sub,Int.cast_natCast] using test i j hij
  obtain ⟨a,b,ha,hb,hw⟩ := h d e hd
  have hz : ((a*(position r s:ℤ)+b:ℤ):ZMod r)=0 := by
    simp only [Int.cast_add,Int.cast_mul,ha,hb,e,Int.cast_sub,Int.cast_natCast,ZMod.natCast_self]
    ring
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp hz
  have ht : (position r t:ℤ)=(position r s:ℤ)+r := by exact_mod_cast EightPatch.pair_positions hr k
  have he : ((z+a:ℤ):ZMod r)=(z:ZMod r)+B*(j.val-i.val:ZMod r) := by
    rw [Int.cast_add,ha]; simp [d]
  refine ⟨z,?_,?_⟩
  · intro hn
    have h1 := hw s z hz hn
    rw [show d*(position r s:ℤ)+e=r*(-2+(i.val:ℤ)) by dsimp [e]; ring] at h1
    simpa only [arithmeticReparametrize,zero_mul,add_zero] using h1
  · intro hn
    have h2 := hw t (z+a) (by rw [ht]; linear_combination hz) (by rwa [he])
    rw [show d*(position r t:ℤ)+e=r*(-2+(j.val:ℤ)) by rw [ht]; dsimp [e,d]; ring,he] at h2
    simpa only [arithmeticReparametrize,zero_mul,add_zero] using h2

theorem rescale_vertical_coefficient {r : ℕ} (hp : r.Prime) (hr : r=5 ∨ r=7)
    {V : Column r → ℤ → (ZMod r)ˣ} (hV : ArithmeticLineRule r V)
    {B A₁ B₁ C₁ : ZMod r} (hB : B ≠ 0) (hH : FullAffineApproximation V 0 B 0)
    (hH₁ : FullAffineApproximation (arithmeticReparametrize V r 0 0) A₁ B₁ C₁) :
    B₁ = B := by
  let : Fact r.Prime := ⟨hp⟩
  apply rescale_slope hr B A₁ B₁ C₁ hB hH₁.1
  apply transition_of_lines hr (fun n m => (V n m).val) B A₁ B₁ C₁
  · exact normalized_lines hp hr hV hB hH
  · intro n m hm
    simpa [arithmeticReparametrize] using hH₁.2 n m hm

theorem FullAffineApproximation.straighten {r : ℕ} (hp : r.Prime)
    {V : (Column r) → ℤ → (ZMod r)ˣ} {A B C : ZMod r}
    (hH : FullAffineApproximation V A B C) (hB : B ≠ 0) (u v : ℤ)
    (hu : (u : ZMod r) = -(B⁻¹ * A)) (hv : (v : ZMod r) = -(B⁻¹ * C)) :
    FullAffineApproximation (arithmeticReparametrize V 1 u v) 0 B 0 := by
  let : Fact r.Prime := ⟨hp⟩
  have hh := hH.reparametrize hp 1 u v hB (by simp)
  have hau : A + B * (u : ZMod r) = 0 := by
    rw [hu, mul_neg, ← mul_assoc, mul_inv_cancel₀ hB, one_mul, add_neg_cancel]
  have hcv : C + B * (v : ZMod r) = 0 := by
    rw [hv, mul_neg, ← mul_assoc, mul_inv_cancel₀ hB, one_mul, add_neg_cancel]
  simpa only [hau, hcv, Int.cast_one, mul_one] using hh

theorem normalized_finite_structure {r : ℕ} (hp : r.Prime) (hlarge : 4 < r)
    (hr : r=5 ∨ r=7) (k : ℕ) :
    ∀ (V : (Column r) → ℤ → (ZMod r)ˣ) (B : ZMod r), ArithmeticLineRule r V → EightPatch.LineRule V →
      B ≠ 0 → FullAffineApproximation V 0 B 0 →
      ∃ D E : ℤ, (r : ℤ) ∣ D ∧ (r : ℤ) ∣ E ∧
        ∀ (n : (Column r)) (m : ℤ), m - D * (position r n) - E ≠ 0 →
          padicValInt r (m - D * (position r n) - E) ≤ k →
          (V n m).val = B * (lastDigit r hp (m - D * (position r n) - E)).val := by
  let : Fact r.Prime := ⟨hp⟩
  have hr0 : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  induction k with
  | zero =>
    intro V B hV h6 hB hH
    refine ⟨0, 0, dvd_zero _, dvd_zero _, ?_⟩
    intro n m hm hv
    simp only [zero_mul, sub_zero] at hm hv ⊢
    have hnd : ¬ (r : ℤ) ∣ m := by
      intro hd
      have hh := (padicValInt_dvd_iff (p := r) 1 m).mp (by simpa using hd)
      rcases hh with hh | hh <;> omega
    have hmc : (m : ZMod r) ≠ 0 := by
      simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hnd
    have hh := hH.2 n m (by simpa using mul_ne_zero hB hmc)
    simpa only [zero_mul, zero_add, add_zero, lastDigit_eq_of_not_dvd r hp hnd] using hh
  | succ k ih =>
    intro V B hV h6 hB hH
    let S := arithmeticReparametrize V r 0 0
    have hS : ArithmeticLineRule r S := arithmeticReparametrize_lineRule hV r 0 0
    have hsix : EightPatch.LineRule S := reparametrize_sixth_lines h6 r 0 0
    have hpair := next_pairs hr (V:=V) (normalized_lines hp hr hV hB hH)
    obtain ⟨A₁,B₁,C₁,hb₁,ha₁⟩ := EightPatch.global_affine hr S hsix
      (EightPatch.paired hr S hsix (-2) B hB hpair)
    have hH₁ : FullAffineApproximation S A₁ B₁ C₁ :=
      ⟨Or.inr (Or.inl hb₁),fun n m => ha₁ m n⟩
    have hB₁ := rescale_vertical_coefficient hp hr hV hB hH hH₁
    subst B₁
    obtain ⟨u, hu⟩ := ZMod.intCast_surjective (-(B⁻¹ * A₁))
    obtain ⟨v, hv⟩ := ZMod.intCast_surjective (-(B⁻¹ * C₁))
    let S₀ := arithmeticReparametrize S 1 u v
    have hS₀ : ArithmeticLineRule r S₀ := arithmeticReparametrize_lineRule hS 1 u v
    have hN : FullAffineApproximation S₀ 0 B 0 := hH₁.straighten hp hB u v hu hv
    obtain ⟨D, E, _, _, hdepth⟩ := ih S₀ B hS₀ (reparametrize_sixth_lines hsix 1 u v) hB hN
    let D' := (r : ℤ) * (u + D)
    let E' := (r : ℤ) * (v + E)
    refine ⟨D', E', ⟨u + D, rfl⟩, ⟨v + E, rfl⟩, ?_⟩
    intro n m hm hval
    by_cases hmd : (r : ℤ) ∣ m
    · obtain ⟨t, rfl⟩ := hmd
      let s := t - u * ((position r n) : ℤ) - v
      have he : (r : ℤ) * t - D' * (position r n) - E' =
          (r : ℤ) * (s - D * (position r n) - E) := by dsimp [D', E', s]; ring
      have hnz : s - D * (position r n) - E ≠ 0 := by
        intro hz
        apply hm
        rw [he, hz, mul_zero]
      have hv' : padicValInt r (s - D * (position r n) - E) ≤ k := by
        rw [he, padicValInt.mul hr0 hnz, padicValInt_self] at hval
        omega
      have hh := hdepth n s hnz hv'
      have harg : (r : ℤ) * (1 * s + u * (position r n) + v) + 0 * (position r n) + 0 = r * t := by
        dsimp [s]; ring
      simp only [S₀, S, arithmeticReparametrize, harg] at hh
      rw [he, show (r : ℤ) * (s - D * (position r n) - E) =
        (r : ℤ) ^ 1 * (s - D * (position r n) - E) by rw [pow_one], lastDigit_mul_prime_pow]
      exact hh
    · have hDc : (D' : ZMod r) = 0 := by simp [D']
      have hEc : (E' : ZMod r) = 0 := by simp [E']
      have hzc : ((m - D' * (position r n) - E' : ℤ) : ZMod r) = (m : ZMod r) := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hDc, hEc, zero_mul, sub_zero]
      have hm0 : (m : ZMod r) ≠ 0 := by
        simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hmd
      have hznd : ¬ (r : ℤ) ∣ m - D' * (position r n) - E' := by
        intro hd
        apply hm0
        rw [← hzc]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hd
      rw [lastDigit_eq_of_not_dvd r hp hznd, hzc]
      simpa only [zero_mul, zero_add, add_zero] using
        hH.2 n m (by simpa using mul_ne_zero hB hm0)

/-- At any finite valuation depth, a nonconstant arithmetic solution is a
constant multiple of the last nonzero digit of a sheared height. -/
theorem arithmetic_finite_structure {r : ℕ} (hp : r.Prime) (hlarge : 4 < r)
    (hr : r=5 ∨ r=7) (V : (Column r) → ℤ → (ZMod r)ˣ)
    (hV : ArithmeticLineRule r V) (h6 : EightPatch.LineRule V) (hseed : EightPatch.Seeds V) (k : ℕ) :
    ∃ (D E : ℤ) (B : ZMod r), B ≠ 0 ∧
      ∀ (n : (Column r)) (m : ℤ), m - D * (position r n) - E ≠ 0 →
        padicValInt r (m - D * (position r n) - E) ≤ k →
        (V n m).val = B * (lastDigit r hp (m - D * (position r n) - E)).val := by
  let : Fact r.Prime := ⟨hp⟩
  obtain ⟨A,B,C,hB,hH⟩ := EightPatch.global_affine hr V h6
    (EightPatch.start hr V h6 hseed (fun m => by simpa [EightPartialWord.IsArithmetic,position] using hV 0 m))
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective (-(B⁻¹ * A))
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective (-(B⁻¹ * C))
  let V₀ := arithmeticReparametrize V 1 u v
  have hN : FullAffineApproximation V₀ 0 B 0 :=
    FullAffineApproximation.straighten hp ⟨Or.inr (Or.inl hB), fun n m => hH m n⟩ hB u v hu hv
  obtain ⟨D, E, _, _, hdepth⟩ := normalized_finite_structure hp hlarge hr k V₀ B
    (arithmeticReparametrize_lineRule hV 1 u v) (reparametrize_sixth_lines h6 1 u v) hB hN
  refine ⟨u + D, v + E, B, hB, ?_⟩
  intro n m hm hval
  let s := m - u * ((position r n) : ℤ) - v
  have he : s - D * (position r n) - E = m - (u + D) * (position r n) - (v + E) := by
    dsimp [s]; ring
  have hh := hdepth n s (by rwa [he]) (by rwa [he])
  have harg : 1 * s + u * (position r n) + v = m := by dsimp [s]; ring
  simpa only [V₀, arithmeticReparametrize, harg, he] using hh


end
end TranslationTiling.Sudoku.EightArithmetic
