import TranslationTiling.FiniteCompiler.Effective.RankedAxisArithmetic

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

instance firstSize_neZero (i : RankedRow k m) : NeZero (s.layout.firstSize i) := by
  rcases i with i | i
  · exact inferInstanceAs (NeZero ((fourValueLayout 0).firstSize i))
  · exact ⟨Nat.one_ne_zero⟩

instance secondSize_neZero (i : RankedRow k m) : NeZero (s.layout.secondSize i) := by
  rcases i with i | ⟨i,a⟩ | i
  · exact inferInstanceAs (NeZero ((fourValueLayout 0).secondSize i))
  · cases a
    · refine ⟨?_⟩
      change (∏ j : RankedAxis.Marker, s.marker i j) ≠ 0
      exact (Finset.prod_pos (fun j _ => (s.prime_isPrime (.inl (i,.inr j))).pos)).ne'
    · exact ⟨Nat.one_ne_zero⟩
  · exact ⟨(s.prime_isPrime (.inr i)).ne_zero⟩

theorem positive_order : 0 < order s.layout := by
  unfold order rowModulus
  exact Nat.mul_pos (by decide) (Finset.prod_pos fun i _ =>
    Nat.mul_pos (Nat.mul_pos (pow_pos (s.layout.lowSize_pos i) _) (NeZero.pos _)) (NeZero.pos _))

instance order_neZero : NeZero (order s.layout) := ⟨s.positive_order.ne'⟩

instance finiteFactor : Fintype (Factor s.layout) := by
  unfold Factor Private Square
  haveI (i : RankedRow k m) : NeZero ((s.layout.lowSize i)^2) :=
    ⟨(pow_pos (s.layout.lowSize_pos i) _).ne'⟩
  infer_instance

instance finiteExtra : Fintype s.Extra := by
  unfold Extra Private Square
  haveI (i : AddedRow k m) : NeZero ((s.layout.lowSize (.inr i))^2) :=
    ⟨(pow_pos (s.layout.lowSize_pos (.inr i)) _).ne'⟩
  infer_instance

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
