import TranslationTiling.FiniteCompiler.Effective.RankedAxisPrimes
import TranslationTiling.FiniteCompiler.Effective.RankedAxisCRT
import TranslationTiling.FiniteCompiler.Effective.AxisSlotNumericalRows

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler.Size Compiler.Effective FiniteCompiler.Effective
open AxisParameters
open scoped BigOperators

set_option maxRecDepth 10000
attribute [local irreducible] slotSearchCap slotPrimeAt primeAt axisFallbackAt

def rowNumber {k m : ℕ} : RankedRow k m → ℕ
  | .inl i => i.val
  | .inr (.inl ((g,d,i),a)) => 20+2*wangCode k m g d i+a.toNat
  | .inr (.inr (g,i,a,b)) => 20+2*(2*k*m)+axisFallbackCode m g i a b

theorem numericalMarker_eq {k m : ℕ} (g : Bool) (d : Fin k) (i : Fin m) (j : Fin 5) :
    primeAt k m (wangCode k m g d i) j = (parameters k m).marker (g,d,i) j := by
  change _ = groupPrime (g,d,i) j
  simp only [groupPrime,primeAt,axisSlotRank_val]

theorem numericalFallback_eq {k m : ℕ} (g : Bool) (i : Fin m) (a b : Bool) :
    axisFallbackAt m (axisFallbackCode m g i a b) = (parameters k m).fallback (g,i,a,b) := by
  change _ = axisFallbackPrime (g,i,a,b)
  simp only [axisFallbackPrime,axisFallbackRank_val]

theorem numericalLow_eq {k m : ℕ} (g : Bool) (d : Fin k) (i : Fin m) (a : Bool) :
    primeAt k m (wangCode k m g d i) (5+a.toNat) = (parameters k m).low (g,d,i) a := by
  change _ = groupPrime (g,d,i) (labelIndex (.inl a))
  simp only [groupPrime,primeAt,axisSlotRank_val]
  cases a <;> rfl

/-- The two low axes are consecutive. All five marker observations belong to
the first axis row. -/
def numericalRow (k m i : ℕ) : ℕ × ℕ × ℕ :=
  if i < 20 then
    let rs := fourValueRows 0
    (rowR rs i,sharedObservedA rs i,rowB rs i)
  else if i < 20+2*(2*k*m) then
    let j := (i-20)/2
    let a := (i-20)%2
    (primeAt k m j (5+a),1,
      if a = 0 then primeAt k m j 0 * primeAt k m j 1 * primeAt k m j 2 *
        primeAt k m j 3 * primeAt k m j 4 else 1)
  else (1,1,axisFallbackAt m (i-(20+2*(2*k*m))))

@[fun_prop] theorem numericalRow_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ => numericalRow z.1 z.2.1 z.2.2) := by
  unfold numericalRow
  fun_prop

theorem numericalRow_eq {k m : ℕ} (i : RankedRow k m) :
    numericalRow k m (rowNumber i) =
      ((parameters k m).layout.lowSize i,(parameters k m).layout.firstSize i,
        (parameters k m).layout.secondSize i) := by
  rcases i with a | ⟨⟨g,d,i⟩,a⟩ | ⟨g,i,a,b⟩
  · have ha : a.val < 20 := by simpa only [fourValueRows_length, mul_zero, add_zero] using a.isLt
    simp [numericalRow,rowNumber,layout,fourValueLayout,ha]
  · let j := wangCode k m g d i
    have hj : j < 2*k*m := wangCode_lt g d i
    have ha := Bool.toNat_le a
    unfold rowNumber numericalRow
    dsimp only
    change (if 20+2*j+a.toNat<20 then _ else _) = _
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    have he : 20+2*j+a.toNat-20 = 2*j+a.toNat := by omega
    have hdiv : (2*j+a.toNat)/2 = j := by omega
    have hmod : (2*j+a.toNat)%2 = a.toNat := by omega
    rw [he,hdiv,hmod]
    change (primeAt k m j (5+a.toNat),1,_) = _
    rw [numericalLow_eq]
    cases a
    · change ((parameters k m).low (g,d,i) false,1,(if 0 = 0 then _ else _)) =
        ((parameters k m).low (g,d,i) false,1,∏ j, (parameters k m).marker (g,d,i) j)
      let f : Fin 5 → ℕ := (parameters k m).marker (g,d,i)
      have hprod : (∏ j, f j) = f 0 * f 1 * f 2 * f 3 * f 4 := by
        simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
        change f 0 * (f 1 * (f 2 * (f 3 * f 4))) = _
        ac_rfl
      rw [if_pos rfl,hprod]
      have h₀ : primeAt k m j 0 = f 0 := numericalMarker_eq g d i 0
      have h₁ : primeAt k m j 1 = f 1 := numericalMarker_eq g d i 1
      have h₂ : primeAt k m j 2 = f 2 := numericalMarker_eq g d i 2
      have h₃ : primeAt k m j 3 = f 3 := numericalMarker_eq g d i 3
      have h₄ : primeAt k m j 4 = f 4 := numericalMarker_eq g d i 4
      rw [h₀,h₁,h₂,h₃,h₄]
    · rfl
  · change numericalRow k m (20+2*(2*k*m)+axisFallbackCode m g i a b) = (1,1,(parameters k m).fallback (g,i,a,b))
    unfold numericalRow
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,numericalFallback_eq]

def rowEquiv (k m : ℕ) : RankedRow k m ≃ Fin (20+2*(2*k*m)+8*m) :=
  let axes := ((axisSlotRank k m).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _)))
  ((Equiv.sumCongr (finCongr (by simp)) ((Equiv.sumCongr axes (axisFallbackRank m)).trans
    finSumFinEquiv)).trans finSumFinEquiv).trans (finCongr (Nat.add_assoc 20 _ _).symm)

theorem rowEquiv_val {k m : ℕ} (i : RankedRow k m) :
    (rowEquiv k m i).val = rowNumber i := by
  rcases i with i | ⟨⟨g,d,i⟩,a⟩ | ⟨g,i,a,b⟩
  · rfl
  · change 20+((finTwoEquiv.symm a).val + 2*(axisSlotRank k m (g,d,i)).val) = 20 + 2*wangCode k m g d i+a.toNat
    rw [axisSlotRank_val]
    cases a <;> simp [finTwoEquiv,Bool.toNat,wangCode] <;> omega
  · change 20+(2*(2*k*m)+(axisFallbackRank m (g,i,a,b)).val) = 20+2*(2*k*m)+_
    rw [axisFallbackRank_val,Nat.add_assoc]

def numericalLows (k m : ℕ) : List ℕ :=
  (List.range (20+2*(2*k*m)+8*m)).map fun i => (numericalRow k m i).1

theorem numericalLows_primrec :
    Primrec (fun z : ℕ × ℕ => numericalLows z.1 z.2) := by
  unfold numericalLows
  have h : Primrec (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact mapList (by fun_prop) (Primrec.fst.comp (numericalRow_primrec.comp h))

theorem numericalLows_mem {k m : ℕ} (r : ℕ) :
    r ∈ numericalLows k m ↔ ∃ i : RankedRow k m, (parameters k m).layout.lowSize i = r := by
  simp only [numericalLows,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    let a := (rowEquiv k m).symm ⟨i,hi⟩
    have he : rowNumber a = i := by
      rw [← rowEquiv_val]
      exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply ⟨i,hi⟩)
    exact ⟨a,by rw [← he]; exact (congrArg Prod.fst (numericalRow_eq a)).symm⟩
  · rintro ⟨a,rfl⟩
    refine ⟨rowNumber a,?_,congrArg Prod.fst (numericalRow_eq a)⟩
    rw [← rowEquiv_val]
    exact (rowEquiv k m a).isLt

def rowSize (r : ℕ × ℕ × ℕ) : ℕ := r.1^2*r.2.1*r.2.2

@[fun_prop] theorem rowSize_primrec : Primrec rowSize := by
  unfold rowSize
  fun_prop

def numericalOrder (k m : ℕ) : ℕ :=
  (1225*199*163) * ((List.range (20+2*(2*k*m)+8*m)).map fun i => rowSize (numericalRow k m i)).prod

@[fun_prop] theorem numericalOrder_primrec :
    Primrec (fun z : ℕ × ℕ => numericalOrder z.1 z.2) := by
  unfold numericalOrder
  have h : Primrec (fun z : (ℕ × ℕ) × ℕ => numericalRow z.1.1 z.1.2 z.2) :=
    numericalRow_primrec.comp (show Primrec (fun z : (ℕ × ℕ) × ℕ => (z.1.1,z.1.2,z.2)) by fun_prop)
  exact Primrec.nat_mul.comp (Primrec.const _)
    (product_primrec.comp (mapList (by fun_prop) (rowSize_primrec.comp h)))

theorem numericalOrder_eq (k m : ℕ) : numericalOrder k m = order (parameters k m).layout := by
  have he (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getElem_finRange]
      rfl
  simp only [numericalOrder,he (20+2*(2*k*m)+8*m),List.map_ofFn,List.finRange,
    Function.comp_apply,List.prod_ofFn,order]
  congr 1
  apply Fintype.prod_equiv (rowEquiv k m).symm
  intro i
  rw [← show rowNumber ((rowEquiv k m).symm i) = i.val by
    rw [← rowEquiv_val,Equiv.apply_symm_apply], numericalRow_eq]
  rfl


end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
