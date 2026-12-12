import TranslationTiling.FiniteCompiler.Effective.CyclicQuotientDeck

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective
open scoped Classical
noncomputable section

/-- A full-fibre tile tests a centre only through its image in the quotient. -/
private theorem tiles_full_range {G Q I : Type*} [AddCommGroup G] [AddCommGroup Q]
    (q : G →+ Q) (hq : Function.Surjective q) (s : I → G) (hs : Function.Injective s)
    (F : Finset G) (D : Finset Q) (hf : ∀ x, x ∈ F ↔ q x ∈ D) :
    Tiles F (Set.range s) ↔ ∀ y : Q, ∃! i, y - q (s i) ∈ D := by
  rw [tiles_range_iff_unique_base s hs]
  simp_rw [hf, map_sub]
  exact ⟨fun h y => (hq y).choose_spec ▸ h (hq y).choose, fun h x => h (q x)⟩

theorem quotientMap_surj {M N : ℕ} (hd : M ∣ N) :
    Function.Surjective (quotientMap hd) := by
  rintro ⟨x,z⟩
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(x,(a : ZMod N)), Prod.ext rfl (map_intCast (ZMod.castHom hd (ZMod M)) a)⟩

/-- Full-fibre masks descend along every cyclic quotient, even when the two orders
share primes. One section lifts the centres for the entire deck. -/
theorem coversDeck_of_fullFibres {M N : ℕ} (hd : M ∣ N) {L : List CyclicTile}
    (hF : ∀ F ∈ L, FullFibres hd F) :
    (∃ A, ∀ F ∈ L, Tiles (cyclicTileSet N F) A) ↔
      ∃ A, ∀ F ∈ L, Tiles (cyclicTileSet M F) A := by
  let q := quotientMap hd
  have hq : Function.Surjective q := quotientMap_surj hd
  constructor
  · rintro ⟨A,hA⟩
    let s : A → Plane × ZMod M := fun a => q a
    refine ⟨Set.range s,fun F hmem => ?_⟩
    have h := hA F hmem
    rw [← Subtype.range_coe (s := A)] at h
    have hu := (tiles_full_range q hq Subtype.val Subtype.val_injective _ _ (hF F hmem)).mp h
    have hinj : Function.Injective s := by
      intro a b hab
      obtain ⟨z,hz,_⟩ := hu 0
      let y := -s z+s a
      obtain ⟨w,_,hw⟩ := hu y
      have ha : y-s a ∈ cyclicTileSet M F := by simpa [y,s] using hz
      have hb : y-s b ∈ cyclicTileSet M F := hab ▸ ha
      exact (hw a ha).trans (hw b hb).symm
    exact (tiles_range_iff_unique_base s hinj _).mpr hu
  · rintro ⟨A,hA⟩
    let s : A → Plane × ZMod N := fun a => (hq a).choose
    have hs (a : A) : q (s a) = a := (hq a).choose_spec
    have hinj : Function.Injective s := fun a b e => Subtype.ext <|
      (hs a).symm.trans ((congrArg q e).trans (hs b))
    refine ⟨Set.range s,fun F hmem => (tiles_full_range q hq s hinj _ _ (hF F hmem)).mpr ?_⟩
    simp_rw [hs]
    have h := hA F hmem
    rw [← Subtype.range_coe (s := A)] at h
    exact (tiles_range_iff_unique_base Subtype.val Subtype.val_injective _).mp h

/-- Above each retained point are the residues z, z+M, ..., z+(C-1)M.
Their cardinality gives the exact gain in tile mass. -/
theorem fullFibres_mass {M C : ℕ} [NeZero M] [NeZero C] (F : CyclicTile)
    (hF : FullFibres (dvd_mul_right M C) F) :
    (cyclicTileSet M F).card*C ≤ (cyclicTileSet (M*C) F).card := by
  let lift (p : (cyclicTileSet M F) × Fin C) : Plane × ZMod (M*C) :=
    (p.1.val.1, ((p.1.val.2.val + M*p.2.val : ℕ) : ZMod (M*C)))
  have hlt (p : (cyclicTileSet M F) × Fin C) : p.1.val.2.val + M*p.2.val < M*C := by
    calc
      _ < M + M*p.2.val := Nat.add_lt_add_right (ZMod.val_lt _) _
      _ = M*(p.2.val+1) := by ring
      _ ≤ M*C := Nat.mul_le_mul_left _ p.2.isLt
  have hq (p : (cyclicTileSet M F) × Fin C) :
      quotientMap (dvd_mul_right M C) (lift p) = p.1.val := by
    refine Prod.ext rfl ?_
    change ZMod.castHom (dvd_mul_right M C) (ZMod M) ((p.1.val.2.val + M*p.2.val : ℕ) : ZMod (M*C)) = _
    rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]
  let f (p : (cyclicTileSet M F) × Fin C) : cyclicTileSet (M*C) F :=
    ⟨lift p,(hF _).mpr ((hq p).symm ▸ p.1.property)⟩
  have hinj : Function.Injective f := by
    intro p q e
    have he : lift p = lift q := congrArg Subtype.val e
    have h₁ : p.1 = q.1 := Subtype.ext <|
      (hq p).symm.trans ((congrArg (quotientMap (dvd_mul_right M C)) he).trans (hq q))
    have h₂ := congrArg (fun a : Plane × ZMod (M*C) => a.2.val) he
    change ((_ : ℕ) : ZMod (M*C)).val = ((_ : ℕ) : ZMod (M*C)).val at h₂
    rw [ZMod.val_natCast_of_lt (hlt p),ZMod.val_natCast_of_lt (hlt q), h₁] at h₂
    exact Prod.ext h₁ (Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) (Nat.add_left_cancel h₂)))
  simpa using Fintype.card_le_of_injective f hinj

end
end TranslationTiling.FiniteCompiler.Effective
