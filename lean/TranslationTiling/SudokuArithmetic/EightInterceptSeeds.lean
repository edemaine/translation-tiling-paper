import TranslationTiling.SudokuArithmetic.EightArithmetic

namespace TranslationTiling.Sudoku.EightArithmetic.InterceptSeeds

private def guardTest (r : ℕ) := ∀ a d e : ZMod r,
  a ≠ 0 → e ≠ 0 → ∃ j : Fin 3,
    let i := (j.val + 2 : ZMod r)
    d*i+e ≠ 0 ∧ d*i+e ≠ a*i

private theorem canonical_test {r : ℕ} (hr : r=5 ∨ r=7) : guardTest r := by
  rcases hr with rfl|rfl <;> unfold guardTest <;> decide +kernel

/-- Every canonical word at a height with nonzero residue avoids all the new triples. -/
theorem canonical_triples {r : ℕ} [NeZero r] (hr : r=5 ∨ r=7) (hp : r.Prime)
    (d e : ℤ) (he : (e : ZMod r) ≠ 0) (a : ZMod r) (ha : a≠0) : ∃ j : Fin 3,
    let n := j.val+2
    (TranslationTiling.Sudoku.lastDigit r hp (d*n+e)).val ≠ a*(n : ZMod r) := by
  obtain ⟨j,hne,hdiff⟩ := canonical_test hr a (d : ZMod r) e ha he
  refine ⟨j,?_⟩
  let n := j.val+2
  have hne' : ((d*(n:ℤ)+e:ℤ):ZMod r)≠0 := by simpa [n] using hne
  have hnd : ¬ (r:ℤ)∣ d*(n:ℤ)+e := fun h => hne' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h)
  change (TranslationTiling.Sudoku.lastDigit r hp _).val ≠ a*(n:ZMod r)
  rw [TranslationTiling.Sudoku.lastDigit_eq_of_not_dvd r hp hnd]
  simpa [n] using hdiff

/-- A distinguishing pair of heights in column 0 and one triple guard recover all-column nonconstancy. -/
theorem seed_nonconstant {r : ℕ} (hr : r=5 ∨ r=7) (hp : r.Prime)
    (V : Column r → ℤ → (ZMod r)ˣ) (hV : ArithmeticLineRule r V)
    (h0 : ∃ u v, V (atColumn r 0) u ≠ V (atColumn r 0) v)
    (hseed : ∃ d e : ℤ, ∀ a : ZMod r, a≠0 → ∃ j : Fin 3,
      let n := j.val+2
      (V (atColumn r n) (d*n+e)).val ≠ a*(n : ZMod r)) :
    ∀ n, ∃ m m', V n m ≠ V n m' := by
  letI : Fact r.Prime := ⟨hp⟩
  have hl : 4<r := by omega
  obtain ⟨A,B,C,h⟩ := arithmetic_initial_affine r hr hp hl V hV
  apply h.nonconstant hp hl
  intro hB
  have hC : C=0 := by
    by_contra hC
    obtain ⟨u,v,huv⟩ := h0
    apply huv
    apply Units.ext
    have fixed (w : ℤ) : (V (atColumn r 0) w).val=C := by
      have hz := position_at r 0 (Or.inl rfl)
      simpa [hz,hB] using h.2 (atColumn r 0) w (by simpa [hz,hB] using hC)
    exact (fixed u).trans (fixed v).symm
  have hA : A≠0 := by simpa [hB,hC] using h.1
  obtain ⟨d,e,hde⟩ := hseed
  obtain ⟨j,hj⟩ := hde A hA
  let n := j.val+2
  have hn : n<5 := by dsimp [n]; omega
  have hnr : n<r := by omega
  have hpos : (n:ZMod r)≠0 := by
    exact fun h => Nat.not_dvd_of_pos_of_lt (by dsimp [n]; omega) hnr ((ZMod.natCast_eq_zero_iff n r).mp h)
  have hpos' : position r (atColumn r n) = n := by
    have valid : ∀ k : Fin 3, position 0 (atColumn 0 (k.val+2)) = k.val+2 := by decide +kernel
    exact valid j
  apply hj
  simpa [n,hB,hC,hpos'] using h.2 (atColumn r n) (d*(n:ℤ)+e) (by simpa [hB,hC,hpos'] using mul_ne_zero hA hpos)
end TranslationTiling.Sudoku.EightArithmetic.InterceptSeeds
