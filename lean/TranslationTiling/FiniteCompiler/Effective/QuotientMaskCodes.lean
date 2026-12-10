import TranslationTiling.FiniteCompiler.Effective.CyclicQuotientDeck
import TranslationTiling.FiniteCompiler.Effective.SharedNumericalDeck

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective
open scoped Classical
noncomputable section

section Residues

variable {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N)

theorem kernelTest_congr {rs : List ℕ} (hrs : ∀ r ∈ rs, r ∣ M) {x y : ℕ}
    (he : x % M = y % M) : KernelTest rs x ↔ KernelTest rs y := by
  unfold KernelTest
  exact forall_congr' fun r => forall_congr' fun hr => by rw [eq_mod_of_eq_mod (hrs _ hr) he]

theorem congruences_congr {cs : CongruenceList} (hc : ∀ c ∈ cs, c.1 ∣ M)
    {x y : ℕ} (he : x % M = y % M) : Congruences cs x ↔ Congruences cs y := by
  unfold Congruences
  exact forall_congr' fun c => forall_congr' fun hm => by rw [eq_mod_of_eq_mod (hc _ hm) he]

theorem fullFibres_kernelCodes {rs : List ℕ} (hrs : ∀ r ∈ rs, r ∣ M) :
    FullFibres h (kernelCodes N rs) :=
  fullFibres_filter h _ _ (fun _ _ => kernelTest_congr hrs)

theorem fullFibres_invarianceCodes {rs : List ℕ} {a b : ℕ} {δ : Plane} {cs : CongruenceList}
    (hrs : ∀ r ∈ rs, r ∣ M) (ha : a ∣ M) (hb : b ∣ M) (hc : ∀ c ∈ cs, c.1 ∣ M) :
    FullFibres h (invarianceCodes N rs a b δ cs) := by
  have hu {x y : ℕ} (he : x % M = y % M) : UsefulZero a b x ↔ UsefulZero a b y := by
    unfold UsefulZero
    rw [eq_mod_of_eq_mod ha he,eq_mod_of_eq_mod hb he]
  apply fullFibres_append
  · exact fullFibres_filter h _ _ (fun _ _ he => and_congr (kernelTest_congr hrs he) (not_congr (hu he)))
  · exact fullFibres_filter h _ _ (fun _ _ he => and_congr (congruences_congr hc he) (hu he))

theorem fullFibres_activationBatchCodes {z : ActivationBatchData} (hN : z.1.1 = N)
    (hr : z.2.1.1^2 ∣ M) (ha : z.2.1.2.1 ∣ M) (hb : z.2.1.2.2.1 ∣ M)
    (hs : ∀ r ∈ z.1.2, r ∣ M) (hf : z.2.1.2.2.2 ∣ M) :
    FullFibres h (activationBatchCodes z) := by
  unfold activationBatchCodes
  rw [hN]
  apply fullFibres_filter
  intro x y he
  unfold ActivationBatchTest
  rw [eq_mod_of_eq_mod hr he,eq_mod_of_eq_mod ha he,eq_mod_of_eq_mod hb he,
    kernelTest_congr hs he,eq_mod_of_eq_mod hf he]

theorem fullFibres_cycleCodes {rows : List CycleRow}
    (hs : ∀ row ∈ rows, row.1 ∣ M ∧ row.2.1 ∣ M ∧ row.2.2.1 ∣ M) :
    FullFibres h (cycleCodes N rows) := by
  apply fullFibres_filter
  intro x y he
  unfold CycleTest
  apply forall_congr'
  intro row
  apply forall_congr'
  intro hr
  obtain ⟨h₀,h₁,h₂⟩ := hs row hr
  unfold CycleRowTest
  rw [eq_mod_of_eq_mod h₀ he,eq_mod_of_eq_mod h₁ he,eq_mod_of_eq_mod h₂ he]

end Residues

/-- The two shared Wang coordinates in the older arithmetic deck. -/
def discardedOrder : ℕ := 199*163

def reducedOrder (N : ℕ) : ℕ := N/discardedOrder

theorem discardedOrder_pos : 0 < discardedOrder := by decide

/-- Cube count scaled by the factor removed from each cyclic fibre. -/
abbrev scaledCubeCount (U : Tile 3) : ℕ := discardedOrder*U.length

theorem length_le_scaledCubeCount (U : Tile 3) : U.length ≤ scaledCubeCount U :=
  Nat.le_mul_of_pos_left _ discardedOrder_pos

theorem scaledCubeCount_pos {U : Tile 3} (h : U ≠ []) : 0 < scaledCubeCount U :=
  Nat.mul_pos discardedOrder_pos (List.length_pos_iff.mpr h)

theorem reducedOrder_factor {N : ℕ} (h : discardedOrder ∣ N) :
    N = reducedOrder N * discardedOrder := (Nat.div_mul_cancel h).symm

theorem reducedOrder_dvd (N : ℕ) (h : discardedOrder ∣ N) : reducedOrder N ∣ N :=
  ⟨discardedOrder,reducedOrder_factor h⟩

theorem fullFibres_congr {N M : ℕ} [NeZero N] (h : M ∣ N) {F : CyclicTile}
    (hb : ∀ p ∈ F, p.2 < N)
    (hf : ∀ (x : Plane) (a b : ℕ), a < N → b < N → a % M = b % M →
      ((x,a) ∈ F ↔ (x,b) ∈ F)) : FullFibres h F := by
  rintro ⟨x,z⟩
  constructor
  · intro hm
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨p,hp,(quotientMap_point h p).symm.trans (congrArg (quotientMap h) he)⟩
  · intro hm
    obtain ⟨⟨y,b⟩,hb',he⟩ := Finset.mem_image.mp hm
    have he' : (y,(b : ZMod M)) = quotientMap h (x,z) := he
    have hxy : y = x := congrArg Prod.fst he'
    subst y
    have hmod : b % M = z.val % M := by
      have hh : (b : ZMod M) = ZMod.castHom h (ZMod M) z := congrArg Prod.snd he'
      rw [← ZMod.natCast_zmod_val z, map_natCast] at hh
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hh
    have hm' := (hf x b z.val (hb _ (List.mem_toFinset.mp hb')) (ZMod.val_lt _) hmod).mp
      (List.mem_toFinset.mp hb')
    exact Finset.mem_image.mpr ⟨(x,z.val),List.mem_toFinset.mpr hm',
      Prod.ext rfl (ZMod.natCast_zmod_val z)⟩

theorem fullFibres_shift {N M : ℕ} [NeZero N] (h : M ∣ N) {F : CyclicTile}
    (hf : FullFibres h F) (d : Plane) :
    FullFibres h (F.map fun p => (p.1+d,p.2)) := by
  have hshift (Q : ℕ) (u : Plane × ZMod Q) :
      u ∈ cyclicTileSet Q (F.map fun p => (p.1+d,p.2)) ↔
        (u.1-d,u.2) ∈ cyclicTileSet Q F := by
    constructor
    · intro hu
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hu
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      have hz : (p.2 : ZMod Q) = u.2 := congrArg Prod.snd he
      exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,
        Prod.ext (eq_sub_of_add_eq (congrArg Prod.fst he)) hz⟩
    · intro hu
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hu
      have hz : (p.2 : ZMod Q) = u.2 := congrArg Prod.snd he
      exact Finset.mem_image.mpr ⟨(p.1+d,p.2),List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p,List.mem_toFinset.mp hp,rfl⟩),
        Prod.ext (add_eq_of_eq_sub (congrArg Prod.fst he)) hz⟩
  intro u
  rw [hshift,hshift,hf]
  rfl

theorem mem_cyclicTileSet_at {Q : ℕ} [NeZero Q] (F : CyclicTile) (p : CyclicPoint) :
    cyclicPoint Q p ∈ cyclicTileSet Q F ↔
      ∃ q ∈ F, q.1 = p.1 ∧ q.2 % Q = p.2 % Q := by
  simp only [cyclicTileSet,Finset.mem_image,List.mem_toFinset,cyclicPoint,Prod.mk.injEq]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  exact and_congr_right (fun _ => by simpa only [ZMod.val_natCast] using
    ((ZMod.val_injective Q).eq_iff (a := (q.2 : ZMod Q)) (b := (p.2 : ZMod Q))).symm)

end
end TranslationTiling.FiniteCompiler.Effective
