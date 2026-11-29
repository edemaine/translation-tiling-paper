import TranslationTiling.Compiler.RankedAxisDeckCode
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalLift

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Effective FiniteCompiler.Packed
open FiniteCompiler.Packed.RankedAxisParameters FiniteCompiler.SharedCoordinates Compiler.Effective
open scoped Classical

noncomputable section
variable {k m : ℕ}
local instance arithmeticDecEq : DecidableEq (SharedCoordinates.Ambient (parameters k m).layout) :=
  fun a b => Classical.propDecidable (a = b)

private theorem addedRow_iff (i : RankedRow k m) :
    20 ≤ rowNumber i ↔ ∃ j : AddedRow k m, Sum.inr j = i := by
  rcases i with i | ⟨⟨g,d,i⟩,a⟩ | ⟨g,i,a,b⟩
  · have h : i.val < 20 := by simpa [fourValueRows_length] using i.isLt
    simp [rowNumber,h.not_ge]
  · simp [rowNumber]
    omega
  · simp [rowNumber]
    omega

private theorem rankedExtraLows_mem (r : ℕ) :
    r ∈ rankedExtraLows k m ↔ ∃ i : AddedRow k m, (parameters k m).layout.lowSize (.inr i) = r := by
  simp only [rankedExtraLows,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,hj,he⟩
    let i := (rowEquiv k m).symm ⟨20+j,by omega⟩
    have hval : rowNumber i = 20+j := by
      rw [← rowEquiv_val]
      exact congrArg Fin.val ((rowEquiv k m).apply_symm_apply _)
    obtain ⟨r₀,hr⟩ := (addedRow_iff i).mp (by omega)
    have he' := (congrArg Prod.fst (numericalRow_eq i)).symm
    exact ⟨r₀,hr ▸ he'.trans (hval.symm ▸ he)⟩
  · rintro ⟨i,rfl⟩
    let a : RankedRow k m := .inr i
    have hlo := (addedRow_iff a).mpr ⟨i,rfl⟩
    have hhi : rowNumber a < 20+2*(2*k*m)+8*m := by
      rw [← rowEquiv_val]
      exact (rowEquiv k m a).isLt
    refine ⟨rowNumber a-20,by omega,?_⟩
    rw [Nat.add_sub_of_le hlo]
    exact congrArg Prod.fst (numericalRow_eq a)

theorem rankedArithmeticCodes_correct
    (F : Finset (SharedCoordinates.Ambient (parameters k m).layout)) :
    (∃ G ∈ rankedArithmeticCodes (order (parameters k m).layout) k m,
      G.toFinset.image (decodePoint (parameters k m).layout) = F) ↔ F ∈ (parameters k m).arithmeticTiles := by
  simp only [rankedArithmeticCodes,arithmeticTiles,List.mem_map]
  constructor
  · rintro ⟨G,⟨H,hH,rfl⟩,h⟩
    exact ⟨H,hH,((parameters k m).numericalArithmeticLift_correct H (rankedExtraLows k m) rankedExtraLows_mem).symm.trans h⟩
  · rintro ⟨H,hH,rfl⟩
    exact ⟨_,⟨H,hH,rfl⟩,(parameters k m).numericalArithmeticLift_correct H (rankedExtraLows k m) rankedExtraLows_mem⟩


end
end TranslationTiling.Compiler.Size
