import TranslationTiling.FiniteCompiler.Effective.QuotientAssembly
import TranslationTiling.FiniteCompiler.Effective.QuotientKernel

namespace TranslationTiling.FiniteCompiler.Packed

open Compiler Compiler.Effective FiniteCompiler.Effective
open scoped Classical
noncomputable section

/-- Both numerical compilers have the same kernel and arithmetic prefix.
The remaining tests can use any moduli dividing the retained order. -/
theorem quotientReady_of_tests {N R : ℕ} (hN : 0 < N) (hR : 0 < R)
    (hdiv : discardedOrder ∣ N) (hcop : (reducedOrder N).Coprime discardedOrder)
    (hperiod : R ∣ reducedOrder N)
    (hbase : arithmeticOrder ∣ N) (hsmall : smallArithmeticOrder ∣ reducedOrder N)
    (lows : List ℕ) (hlows : ∀ r ∈ lows, r ∣ reducedOrder N)
    (hk : ∀ n, KernelTest (guardedModuli arithmeticRows ++ lows) n ↔ n % R = 0)
    (Fs : List CyclicTile) (hFs : ∀ F ∈ Fs, FullFibres (reducedOrder_dvd N hdiv) F) :
    QuotientReady N R (SlotParameters.numericalKernel N R ::
      arithmeticBaseline.map (SlotParameters.numericalArithmeticLift N arithmeticOrder lows) ++ Fs) := by
  obtain ⟨M,hM⟩ : ∃ M, N = M*discardedOrder :=
    ⟨reducedOrder N,reducedOrder_factor hdiv⟩
  subst N
  have hred : reducedOrder (M*discardedOrder) = M := Nat.mul_div_cancel _ discardedOrder_pos
  rw [hred] at hcop hperiod hsmall hlows
  simp only [hred] at hFs
  letI : NeZero (M*discardedOrder) := ⟨hN.ne'⟩
  letI : NeZero M := ⟨(show 0<M from Nat.pos_of_ne_zero (by intro hz; simp [hz] at hN)).ne'⟩
  let K := SlotParameters.numericalKernel (M*discardedOrder) R
  let lift := SlotParameters.numericalArithmeticLift (M*discardedOrder) arithmeticOrder lows
  let A := arithmeticDependencePrefix.map lift
  let B := keptArithmeticSuffix.map lift ++ Fs
  have he : K :: arithmeticBaseline.map lift ++ Fs =
      K :: (A ++ lift (discardedArithmeticMask true) :: lift (discardedArithmeticMask false) :: B) := by
    simp only [arithmeticBaseline_split,List.map_append,List.map_cons,List.append_assoc,A,B,List.cons_append]
  change QuotientReady (M*discardedOrder) R (K :: arithmeticBaseline.map lift ++ Fs)
  rw [he]
  have ha : A.length = 402 := by simp [A,arithmeticDependencePrefix_length]
  have ht : omitSharedTests (K :: (A ++ lift (discardedArithmeticMask true) ::
      lift (discardedArithmeticMask false) :: B)) = K :: (A ++ B) := by
    exact omitSharedTests_split (K::A) B _ _ (by simp [ha])
  have hfull (F : CyclicTile) (hF : F ∈ K :: (A ++ B)) :
      FullFibres (dvd_mul_right M discardedOrder) F := by
    simp only [List.mem_cons,List.mem_append,A,B,List.mem_map] at hF
    rcases hF with rfl | (⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩ | hF)
    · exact fullFibres_numericalKernel _ hR hperiod
    · exact fullFibres_arithmeticLift _ hsmall hlows (keptArithmetic_full _ (List.mem_append_left _ hG))
    · exact fullFibres_arithmeticLift _ hsmall hlows (keptArithmetic_full _ (List.mem_append_right _ hG))
    · exact hFs F hF
  refine ⟨dvd_mul_left ..,by simpa only [hred],by simpa only [hred],by simp [ht],by simp [ht],?_,?_,omitSharedTests_sublist _⟩
  · intro F hF
    rw [ht] at hF
    simpa only [hred] using hfull F hF
  · simpa only [hred] using coversDeck_omitShared hcop ha hfull (fun S hS =>
      ⟨tiles_discardedLift hcop hbase hR hperiod (fun r hr => (hlows r hr).trans (dvd_mul_right ..))
        hk true S hS,
       tiles_discardedLift hcop hbase hR hperiod (fun r hr => (hlows r hr).trans (dvd_mul_right ..))
        hk false S hS⟩)

end
end TranslationTiling.FiniteCompiler.Packed
