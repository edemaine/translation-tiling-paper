import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticData

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open SharedCoordinates
open scoped BigOperators
noncomputable section

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem positive_order : 0 < order layout :=
  Nat.mul_pos (by decide)
    (Finset.prod_pos fun i _ => Nat.mul_pos (Nat.mul_pos (pow_pos (low_pos i) _) (first_pos i)) (second_pos i))

instance : NeZero (order layout) := ⟨positive_order.ne'⟩
instance (i : Row) : NeZero (layout.firstSize i) := ⟨(first_pos i).ne'⟩
instance (i : Row) : NeZero (layout.secondSize i) := ⟨(second_pos i).ne'⟩

def crt : ZMod (order layout) ≃+* Factor layout :=
  finiteCRT layout (by decide +kernel) (by decide +kernel)
    (fun i j h => (by decide +kernel : ∀ i j : Row, i ≠ j →
      (rowModulus layout i).Coprime (rowModulus layout j)) i j h)
    (by
      rw [Subsingleton.elim Compiler.columnFintype (Fin.fintype 16),← List.prod_ofFn]
      decide +kernel)

def lowList : List ℕ := (List.finRange 16).map lowSize

theorem lowList_mem (r : ℕ) : r ∈ lowList ↔ ∃ i : Row, layout.lowSize i = r := by
  simp [lowList,layout]

theorem low_injective : Function.Injective layout.lowSize :=
  fun i j h => (by decide +kernel : ∀ i j : Row, lowSize i = lowSize j → i = j) i j h

def otherLows (i : Row) : List ℕ := lowList.filter (· != lowSize i)

theorem otherLows_mem (i : Row) (r : ℕ) :
    r ∈ otherLows i ↔ ∃ j : Row, j ≠ i ∧ layout.lowSize j = r := by
  simp only [otherLows,List.mem_filter,lowList_mem,bne_iff_ne]
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    exact ⟨j,fun e => h (congrArg layout.lowSize e),rfl⟩
  · rintro ⟨j,h,rfl⟩
    exact ⟨⟨j,rfl⟩,fun e => h (low_injective e)⟩

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
