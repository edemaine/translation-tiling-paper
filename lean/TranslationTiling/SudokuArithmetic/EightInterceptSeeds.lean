import TranslationTiling.SudokuArithmetic.EightArithmetic

namespace TranslationTiling.Sudoku.EightArithmetic.InterceptSeeds

def sample (r : ℕ) (j : Fin 3) : ℕ := EightPatch.position r (j.val+1)

theorem sample_nonzero {r : ℕ} (hr : r=5 ∨ r=7) :
    ∀ i : Fin 3, (sample r i : ZMod r) ≠ 0 := by
  rcases hr with rfl|rfl <;> decide +kernel

private def guardTest (r : ℕ) := ∀ a d e : ZMod r,
  a ≠ 0 → e ≠ 0 → ∃ j : Fin 3,
    let i := (sample r j : ZMod r)
    d*i+e ≠ 0 ∧ d*i+e ≠ a*i

private theorem canonical_test {r : ℕ} (hr : r=5 ∨ r=7) : guardTest r := by
  rcases hr with rfl|rfl <;> unfold guardTest <;> decide +kernel

/-- Every canonical word at a height with nonzero residue avoids all the new triples. -/
theorem canonical_triples {r : ℕ} [NeZero r] (hr : r=5 ∨ r=7) (hp : r.Prime)
    (d e : ℤ) (he : (e : ZMod r) ≠ 0) (a : ZMod r) (ha : a≠0) : ∃ j : Fin 3,
    let n := sample r j
    (TranslationTiling.Sudoku.lastDigit r hp (d*n+e)).val ≠ a*(n : ZMod r) := by
  obtain ⟨j,hne,hdiff⟩ := canonical_test hr a (d : ZMod r) e ha he
  refine ⟨j,?_⟩
  let n := sample r j
  have hne' : ((d*(n:ℤ)+e:ℤ):ZMod r)≠0 := by simpa [n] using hne
  have hnd : ¬ (r:ℤ)∣ d*(n:ℤ)+e := fun h => hne' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h)
  change (TranslationTiling.Sudoku.lastDigit r hp _).val ≠ a*(n:ZMod r)
  rw [TranslationTiling.Sudoku.lastDigit_eq_of_not_dvd r hp hnd]
  simpa [n] using hdiff

end TranslationTiling.Sudoku.EightArithmetic.InterceptSeeds
