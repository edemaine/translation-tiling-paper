import TranslationTiling.Compiler.RankedAxisDeckCode
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalActivationProof
import TranslationTiling.FiniteCompiler.Effective.RankedAxisWordCoordinates

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Effective FiniteCompiler.Packed
open FiniteCompiler.Packed.RankedAxisParameters FiniteCompiler.SharedCoordinates Compiler.Effective
open scoped Classical

noncomputable section

variable {k m w : ℕ}

local instance rankedAxisActivationDeckDecEq :
    DecidableEq (SharedCoordinates.Ambient (parameters k m).layout) :=
  fun a b => Classical.propDecidable (a = b)

private theorem activation_decoded (g : Bool) (d : Fin k) (code : Fin (5^m))
    [NeZero (count (rawCap m code))] :
    (numericalActivation k m g d code).toFinset.image (decodePoint (parameters k m).layout) =
      (parameters k m).mask g d (rawCap m code) := by
  have h := RankedAxisParameters.numericalActivation_correct g d code
  rw [← h]
  ext v
  simp only [Finset.mem_image]

theorem rankedActivationCodes_correct (hw : w ≤ 3*m)
    (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ rankedActivationCodes k m w,
      G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔
      ∃ (g : Bool) (d : Fin k) (c : Fin m → RankedAxis.Cap) (hc : RankedAxis.capWeight c < w),
        F = @mask k m (parameters k m) g d c (count_neZero hc hw) := by
  simp only [rankedActivationCodes,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨G,⟨g,_,d,hd,i,⟨hi,hweight⟩,rfl⟩,hG⟩
    let c : Fin (5^m) := ⟨i,hi⟩
    have hc : RankedAxis.capWeight (rawCap m c) < w := by
      rw [← numericalCapWeight_eq]
      exact hweight
    haveI : NeZero (count (rawCap m c)) := count_neZero hc hw
    exact ⟨g,⟨d,hd⟩,rawCap m c,hc,hG.symm.trans (activation_decoded g ⟨d,hd⟩ c)⟩
  · rintro ⟨g,d,c,hc,rfl⟩
    let i : Fin (5^m) := finFunctionFinEquiv c
    have hi : rawCap m i = c := finFunctionFinEquiv.symm_apply_apply c
    have hw' : numericalCapWeight m i.val < w := by rw [numericalCapWeight_eq,hi]; exact hc
    haveI : NeZero (count (rawCap m i)) := count_neZero (hi.symm ▸ hc) hw
    refine ⟨_,⟨g,by cases g <;> decide,d,d.isLt,i,⟨i.isLt,hw'⟩,rfl⟩,?_⟩
    have he (c' : Fin m → RankedAxis.Cap) (h : rawCap m i = c')
        (hh : RankedAxis.capWeight c' < w) :
        @mask k m (parameters k m) g d (rawCap m i) this =
          @mask k m (parameters k m) g d c' (count_neZero hh hw) := by
      subst c'
      rfl
    exact (activation_decoded g d i).trans (he c hi hc)

end
end TranslationTiling.Compiler.Size
