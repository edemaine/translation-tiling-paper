import TranslationTiling.FiniteCompiler.Effective.RankedAxisLayout

namespace TranslationTiling.FiniteCompiler.Packed

open SharedCoordinates
open scoped Classical BigOperators

noncomputable section

namespace RankedAxisParameters

variable {k m : ℕ} (s : RankedAxisParameters k m)

abbrev AddedRow (k m : ℕ) := (WangSlot k m × Bool) ⊕ AxisFallback m

private def owner : RankedPrime k m → AddedRow k m
  | .inl (i,.inl a) => .inl (i,a)
  | .inl (i,.inr _) => .inl (i,false)
  | .inr f => .inr f

private def factors : AddedRow k m → List (RankedPrime k m)
  | .inl (i,false) => [.inl (i,.inl false),.inl (i,.inl false)] ++
      List.ofFn (fun j : RankedAxis.Marker => .inl (i,.inr j))
  | .inl (i,true) => [.inl (i,.inl true),.inl (i,.inl true)]
  | .inr i => [.inr i]

private theorem owner_of_mem (i : AddedRow k m) {t : RankedPrime k m} (ht : t ∈ factors i) :
    owner t = i := by
  rcases i with ⟨i,a⟩ | i
  · cases a
    · simp only [factors,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_ofFn] at ht
      rcases ht with (rfl | rfl) | ⟨_,rfl⟩ <;> rfl
    · simp only [factors,List.mem_cons,List.not_mem_nil,or_false,or_self] at ht
      subst t
      rfl
  · have he : t = Sum.inr i := by simpa [factors] using ht
    subst t
    rfl

theorem modulus_eq (i : AddedRow k m) :
    rowModulus s.layout (.inr i) = ((factors i).map s.prime).prod := by
  rcases i with ⟨i,a⟩ | i
  · cases a
    · simp [factors,rowModulus,layout,marker,low,pow_two,Fin.prod_univ_succ]
      ring
    · simp [factors,rowModulus,layout,low,pow_two]
  · simp [factors,rowModulus,layout,fallback]

private theorem pairwise_added :
    Pairwise fun i j : AddedRow k m =>
      (rowModulus s.layout (.inr i)).Coprime (rowModulus s.layout (.inr j)) := by
  intro i j hij
  rw [modulus_eq s i,modulus_eq s j]
  apply Nat.coprime_list_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_list_prod_right_iff.mpr
  intro q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  apply (Nat.coprime_primes (s.prime_isPrime a) (s.prime_isPrime b)).mpr
  intro h
  have he := s.prime_injective h
  exact hij ((owner_of_mem i ha).symm.trans (he ▸ owner_of_mem j hb))

private theorem arithmetic_coprime :
    (order (fourValueLayout 0)).Coprime (∏ i : AddedRow k m, rowModulus s.layout (.inr i)) := by
  apply Nat.coprime_fintype_prod_right_iff.mpr
  intro i
  rw [modulus_eq]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro q hq
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  exact (s.coprime_arithmetic j).symm

private theorem internal_coprime (i : AddedRow k m) :
    ((s.layout.lowSize (.inr i))^2 * s.layout.firstSize (.inr i)).Coprime
      (s.layout.secondSize (.inr i)) := by
  rcases i with ⟨i,a⟩ | i
  · cases a
    · change (s.low i false ^ 2 * 1).Coprime (∏ j, s.marker i j)
      rw [mul_one]
      apply Nat.coprime_fintype_prod_right_iff.mpr
      intro j
      apply Nat.Coprime.pow_left
      exact s.prime_coprime (by intro h; cases h)
    · exact Nat.coprime_one_right _
  · exact Nat.coprime_one_left _

/-- Appending the slot rows preserves the arithmetic-frame projection. -/
def splitFactor : Factor s.layout ≃+* Factor (fourValueLayout 0) ×
    (∀ i : AddedRow k m, Private s.layout (.inr i)) where
  toFun v := ((v.1,fun i => v.2 (.inl i)),fun i => v.2 (.inr i))
  invFun v := (v.1.1,fun
    | .inl i => v.1.2 i
    | .inr i => v.2 i)
  left_inv v := Prod.ext rfl (funext fun i => by cases i <;> rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem order_split : order s.layout =
    order (fourValueLayout 0) * (∏ i : AddedRow k m, rowModulus s.layout (.inr i)) := by
  rw [order,order,Fintype.prod_sum_type,← mul_assoc]
  rfl

/-- A cap on the added primes and the fixed arithmetic primes bounds
all primes of the layout, including the repeated low factors. -/
theorem primeBound {P : ℕ} (h₀ : SlotParameters.slotBasePrimeCap ≤ P)
    (h : ∀ i, s.prime i ≤ P) : Effective.PrimeBound (order s.layout) P := by
  intro q _
  by_cases hq : q.Prime
  · right
    by_cases hd : q ∣ order s.layout
    · right
      rw [s.order_split] at hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · have hle := Nat.le_of_dvd (fourValueOrder_pos 0) hd
        have hbase := SlotParameters.slotBasePrimeBound q (List.mem_range.mpr (by omega))
        exact ((hbase.resolve_left (not_not.mpr hq)).resolve_left (not_not.mpr hd)).trans h₀
      · obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
        rw [s.modulus_eq] at hi
        by_contra! hlt
        have he : q.Coprime ((factors i).map s.prime).prod := by
          apply Nat.coprime_list_prod_right_iff.mpr
          intro p hp
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
          exact hq.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_of_pos_of_lt (s.prime_isPrime j).pos ((h j).trans_lt hlt))
        exact (hq.coprime_iff_not_dvd.mp he) hi
    · exact Or.inl hd
  · exact Or.inl hq

/-- The entire finite factor is cyclic. -/
def crt : ZMod (order s.layout) ≃+* Factor s.layout := by
  rw [order_split]
  exact (ZMod.chineseRemainder (arithmetic_coprime s)).trans
    (((fourValueLayoutCRT 0).prodCongr
      ((ZMod.prodEquivPi _ (pairwise_added s)).trans
        (RingEquiv.piCongrRight fun i => privateCRT s.layout (.inr i)
          (by change Nat.Coprime _ 1; simp) (internal_coprime s i)))).trans (splitFactor s).symm)

end RankedAxisParameters

end

end TranslationTiling.FiniteCompiler.Packed
