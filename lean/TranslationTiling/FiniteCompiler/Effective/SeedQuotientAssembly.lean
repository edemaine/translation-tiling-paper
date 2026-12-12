import TranslationTiling.FiniteCompiler.SharedCoordinates
import TranslationTiling.FiniteCompiler.Effective.FullFibreDescent
import TranslationTiling.FiniteCompiler.Effective.QuotientAssembly

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective Compiler.StripLift Rails.Strips
open scoped Classical BigOperators
noncomputable section

/-- The fixed seed coordinate is read modulo 35. The primes 163 and 199
also occur only in full fibres. -/
def seedQuotientOrder (N : ℕ) : ℕ := N / (35 * discardedOrder)

open SharedCoordinates in
theorem seedQuotientOrder_layout {I : Type*} [Fintype I] (L : Layout I) :
    seedQuotientOrder (order L) = 35 * ∏ i, rowModulus L i := by
  unfold seedQuotientOrder order discardedOrder
  rw [show (1225*199*163)*(∏ i, rowModulus L i) =
    (35*(∏ i, rowModulus L i))*(35*(199*163)) by ring, Nat.mul_div_cancel _ (by decide)]

open SharedCoordinates in
theorem seedQuotientOrder_factor {I : Type*} [Fintype I] (L : Layout I) :
    order L = seedQuotientOrder (order L) * (35*discardedOrder) := by
  rw [seedQuotientOrder_layout]
  unfold order discardedOrder
  ring

open SharedCoordinates in
theorem seedQuotientOrder_dvd {I : Type*} [Fintype I] (L : Layout I) :
    seedQuotientOrder (order L) ∣ order L := ⟨_,seedQuotientOrder_factor L⟩

open SharedCoordinates in
theorem rowModulus_dvd_seedQuotient {I : Type*} [Fintype I] (L : Layout I) (i : I) :
    rowModulus L i ∣ seedQuotientOrder (order L) := by
  rw [seedQuotientOrder_layout]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

open SharedCoordinates in
theorem period_dvd_seedQuotient {I : Type*} [Fintype I] (L : Layout I) :
    (∏ i, L.lowSize i) ∣ seedQuotientOrder (order L) := by
  rw [seedQuotientOrder_layout]
  apply dvd_mul_of_dvd_right
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  unfold rowModulus
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _

structure SeedQuotientReady (N R : ℕ) (L : List CyclicTile) : Prop where
  factor : N = seedQuotientOrder N * (35 * discardedOrder)
  period_dvd : R ∣ seedQuotientOrder N
  full : ∀ F ∈ L, FullFibres (show seedQuotientOrder N ∣ N from ⟨_,factor⟩) F

def seedQuotientAssembly (z : GuardedAssemblyBySlopeData) : Tile 3 :=
  guardedAssemblyBySlope (((seedQuotientOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),z.2)

theorem seedQuotientAssembly_computable : Computable seedQuotientAssembly :=
  guardedAssemblyBySlope_computable.comp (show Primrec (fun z : GuardedAssemblyBySlopeData =>
    (((seedQuotientOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),z.2)) from by
    unfold seedQuotientOrder
    fun_prop).to_comp

theorem seedQuotientAssembly_precise {N P X R J : ℕ} {H : List ℕ} {L : List CyclicTile}
    (hq : SeedQuotientReady N R L) (hN : 0 < N) (hP : 3 < P) (hX : 2313 ≤ X)
    (hpr : PrimeBound N P) (hP₁ : P ≤ X^2) (hP₂ : P+3 ≤ 2*X^2)
    (hR : 0 < R) (hL : 0 < L.length) (hsX : L.length ≤ X)
    (hne : ∀ F ∈ L, F ≠ []) (hmass : ∀ F ∈ L, (cyclicTileSet N F).card ≤ J)
    (hstrip : ∀ F ∈ L, ∀ f ∈ F, TestSupportAt 35 (fun s => H.getD s 0) f.1)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N) ∈ cyclicTileSet N (L.getD 0 [])) :
    let U := seedQuotientAssembly (((N,P,X),R,H),L)
    U ≠ [] ∧ FaceConnected U ∧ (coversDeck N L ↔ TranslationTiling.Tiles U) ∧
      discardedOrder*U.length ≤ rectangularVolumeCap (fun s => H.getD s 0) R (J/35)
        (reservedPrimeCapWith true X P) := by
  let M := seedQuotientOrder N
  have he : N = M * (35*discardedOrder) := hq.factor
  have hd : M ∣ N := ⟨_,he⟩
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [he,h,zero_mul] at hN; omega)
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero (35*discardedOrder) := ⟨by decide⟩
  have hp : PrimeBound M P := by
    intro p hp
    have hle := Nat.le_of_dvd hN hd
    rcases hpr p (List.mem_range.mpr ((List.mem_range.mp hp).trans_le (Nat.succ_le_succ hle))) with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl fun hh => h (hh.trans hd))
    · exact Or.inr (Or.inr h)
  have hm (F : CyclicTile) (hF : F ∈ L) : (cyclicTileSet M F).card ≤ (J/35)/discardedOrder := by
    rw [Nat.div_div_eq_div_mul]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 35*discardedOrder)).mpr
    have aux {A : ℕ} (h : A = M*(35*discardedOrder)) (d : M ∣ A) (hf : FullFibres d F) :
        (cyclicTileSet M F).card*(35*discardedOrder) ≤ (cyclicTileSet A F).card := by
      subst A
      exact fullFibres_mass F hf
    exact (aux he hd (hq.full F hF)).trans (hmass F hF)
  have hk (k : ℤ) : (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod M) ∈ cyclicTileSet M (L.getD 0 []) := by
    have h := (hq.full _ (getD_mem_of_lt _ _ _ hL) _).mp (hker k)
    change ((0:Plane),ZMod.castHom hd (ZMod M) (((R:ℤ)*k:ℤ) : ZMod N)) ∈ _ at h
    simpa only [map_intCast] using h
  obtain ⟨hne',hc,ht,hv⟩ := guardedAssemblyBySlope_precise hM hP hX hp hP₁ hP₂ hR
    (Nat.le_of_dvd hM hq.period_dvd) hL hsX hne hm hstrip hk
  refine ⟨hne',hc,(coversDeck_of_fullFibres hd hq.full).trans ((coversDeck_indexed M L).trans ht),?_⟩
  apply (Nat.mul_le_mul_left discardedOrder hv).trans
  unfold rectangularVolumeCap
  have hJ := Nat.div_mul_le_self (J/35) discardedOrder
  calc
    _ = 45 * ((J / 35 / discardedOrder * discardedOrder) * reservedPrimeCapWith true X P) *
        Rails.Thin.bestCap (Rails.RectangularStrips.tightCountCap (fun s => H.getD s 0)) (3*(4*R+1)+401) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hJ))
end
end TranslationTiling.FiniteCompiler.Effective
