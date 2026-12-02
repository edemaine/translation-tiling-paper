import TranslationTiling.FiniteCompiler.Effective.ReservedStack
import TranslationTiling.FiniteCompiler.StripLift
import TranslationTiling.Rails.CompactStrips

namespace TranslationTiling.Compiler.StripLift
open Rails Rails.Strips FiniteCompiler.Effective
open scoped Classical
noncomputable section

private theorem samples (Q U : ℕ) (hU : U<2*Q) (P : ℕ → Prop)
    (h : ∀ z, ∃ v, z≤v ∧ v≤z+U ∧ P (v%Q)) :
    ∃ a : Fin (2*Q) → ℕ,
      (∀ k, a k<2*Q ∧ P (a k%Q)) ∧
      (∀ k l, l.val=k.val+1 → ((a l:ℤ)-a k).natAbs≤U+1) ∧
      ∀ k, ((a k:ℤ)-k.val).natAbs≤U := by
  have hex (z : ℕ) : ∃ v, z≤v ∧ P (v%Q) := (h z).imp fun _ hv => ⟨hv.1,hv.2.2⟩
  let f (z : ℕ) := Nat.find (hex z)
  have hf (z : ℕ) : z≤f z ∧ f z≤z+U ∧ P (f z%Q) := by
    obtain ⟨v,hv,hvu,hp⟩ := h z
    exact ⟨(Nat.find_spec (hex z)).1,(Nat.find_min' (hex z) ⟨hv,hp⟩).trans hvu,
      (Nat.find_spec (hex z)).2⟩
  let S := (Finset.range (2*Q)).filter (fun v => P (v%Q))
  have hS : S.Nonempty := ⟨f 0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := (hf 0).2.1; omega),(hf 0).2.2⟩⟩
  let last := S.max' hS
  have hlast : last<2*Q ∧ P (last%Q) :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp (S.max'_mem hS)).1,
      (Finset.mem_filter.mp (S.max'_mem hS)).2⟩
  have hlastU : 2*Q-1≤last+U := by
    let z := 2*Q-1-U
    have ht : f z < 2*Q := by have := (hf z).2.1; dsimp [z] at *; omega
    have hl := S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,(hf z).2.2⟩)
    have := (hf z).1
    dsimp [z] at *
    omega
  let a (z : ℕ) := min (f z) last
  refine ⟨fun k => a k.val,?_,?_,?_⟩
  · intro k
    obtain ⟨h₁,h₂⟩ := hlast
    dsimp only [a]
    rw [min_def]
    split
    · exact ⟨by omega,(hf k.val).2.2⟩
    · exact ⟨h₁,h₂⟩
  · intro k l hkl
    have hk := (hf k.val)
    have hl := (hf l.val)
    have hmin : f k.val≤f l.val := Nat.find_min' (hex k.val) ⟨by omega,hl.2.2⟩
    have hmon : a k.val≤a l.val := min_le_min hmin (le_refl last)
    have hstep : a l.val≤a k.val+(U+1) := by
      by_cases hh : f k.val≤last
      · dsimp only [a]
        rw [min_eq_left hh]
        have hm : min (f l.val) last≤f l.val := min_le_left _ _
        omega
      · dsimp only [a]
        rw [min_eq_right (by omega : last≤f k.val)]
        exact (min_le_right _ _).trans (by omega)
    change ((a l.val:ℤ)-(a k.val:ℤ)).natAbs≤U+1
    omega
  · intro k
    obtain ⟨hk,hku,_⟩ := hf k.val
    have hi := k.isLt
    change (((min (f k.val) last:ℕ):ℤ)-(k.val:ℤ)).natAbs≤U
    rw [min_def]
    split <;> omega

private theorem connected_forwardOriented (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ)
    (slope : ℕ → ℤ) (W : ℕ → ℕ)
    (hS : ∀ s<17, (slope s).natAbs<17)
    (hW : ∀ s<17, max (slope s).natAbs (3*(slope s).natAbs-9) +
      201*(if s=0 then M else 0) ≤ W s)
    (X : Tile 3) [NeZero X.length] (hX : SlotAssembly.Valid X)
    (hpath : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hlocal : ∀ x y : ℤ, x.natAbs≤465 → y.natAbs≤400 → Rails.point x y 0∈X)
    (hlong : ∀ s<17, ∀ x y : ℤ, x.natAbs≤radius (H s) →
      (y+slope s*x).natAbs≤W s →
      (∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) → Rails.point x y 0∈X) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, OrientedSupport M H slope f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) X (railHeight (U+1))) := by
  letI : NeZero d.1 := ⟨hQ.ne'⟩
  let f₀ := cyclicPoint d.1 (d.2.headD ((0,0),0))
  let P (z : ℕ) := (((0:Plane),(z:ZMod d.1)+f₀.2) : Plane × ZMod d.1)∈cyclicTileSet d.1 d.2
  have hP (z : ℕ) : ∃ v, z≤v ∧ v≤z+U ∧ P (v%d.1) := by
    obtain ⟨v,hlo,hhi,hmem⟩ := hc (z+f₀.2.val)
    let t := v-f₀.2.val
    have ht : t+f₀.2.val=v := by dsimp [t]; omega
    have he : ((t%d.1:ℕ):ZMod d.1)+f₀.2=(v:ZMod d.1) := by
      rw [←ZMod.val_natCast,ZMod.natCast_zmod_val,←ZMod.natCast_zmod_val f₀.2,←Nat.cast_add,ht]
    refine ⟨t,by dsimp [t]; omega,by dsimp [t]; omega,?_⟩
    change ((0:Plane),_)∈_
    rwa [he]
  obtain ⟨a,ha,hstep,hnear⟩ := samples d.1 U hU P hP
  apply connectedAtOriented d M H slope W hS hW X hX hpath hlocal hlong (U+1) hQ (2*d.1) (by omega) a (fun k => (ha k).1)
  · intro k
    let z := a k%d.1
    have hm : ((0:Plane),(z:ZMod d.1)+f₀.2)-f₀ ∈
        (cyclicTileSet d.1 d.2).image (fun f => f-f₀) :=
      Finset.mem_image.mpr ⟨_,(ha k).2,rfl⟩
    have hx := CyclicQuotient.lift_mem_representatives d.1 hm
    have he : CyclicQuotient.lift d.1 (((0:Plane),(z:ZMod d.1)+f₀.2)-f₀) =
        Rails.point (-(d.2.headD ((0,0),0)).1.1) (-(d.2.headD ((0,0),0)).1.2) z := by
      ext i
      fin_cases i
      · change 0-f₀.1.1= -f₀.1.1
        simp
      · change 0-f₀.1.2= -f₀.1.2
        simp
      · change (((z:ZMod d.1)+f₀.2-f₀.2).val:ℤ)=(z:ℤ)
        rw [add_sub_cancel_right,ZMod.val_natCast_of_lt (Nat.mod_lt _ hQ)]
    rw [he] at hx
    exact hx
  · exact hstep
  · intro z hz
    exact ⟨⟨z,hz⟩,(hnear ⟨z,hz⟩).trans (by omega)⟩
  · exact hsup

private theorem connected_forwardUsing (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ)
    (X : Tile 3) [NeZero X.length] (hX : SlotAssembly.Valid X)
    (hpath : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hlocal : ∀ x y : ℤ, x.natAbs≤465 → y.natAbs≤400 → Rails.point x y 0∈X)
    (hlong : ∀ s<17, ∀ x y : ℤ, x.natAbs≤radius (H s) →
      (y+(s:ℤ)*x).natAbs≤narrowWidth M s →
      (∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) → Rails.point x y 0∈X) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) X (railHeight (U+1))) := by
  have hW (s : ℕ) (_ : s<17) :
      max ((s:ℤ).natAbs) (3*(s:ℤ).natAbs-9) + 201*(if s=0 then M else 0) ≤ narrowWidth M s := by
    by_cases hs : s=0 <;> simp [narrowWidth,hs]
  exact connected_forwardOriented d M H (fun s => s) (narrowWidth M) (by simpa)
    hW X hX hpath hlocal hlong U hQ hU hc (fun f hf => orientedSupport_standard (hsup f hf))

theorem connected_forwardShear (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, OrientedSupport M H shearSlope f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) (shearSlots M H) (railHeight (U+1))) := by
  refine connected_forwardOriented d M H shearSlope (shearWidth M) ?_ ?_
    (shearSlots M H) (validShear M H) (pathShear M H) (shear_local M H)
    (shear_long M H) U hQ hU hc hsup
  · intro s hs
    unfold shearSlope
    omega
  · intro s hs
    unfold shearWidth
    by_cases he : s=0 <;> simp [he]

theorem connected_forwardWith (d : CyclicTileData) (M : ℕ) (H W : ℕ → ℕ)
    (hW : ∀ s, narrowWidth M s ≤ W s) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) (slotsWith W H) (railHeight (U+1))) := by
  apply connected_forwardUsing d M H (slotsWith W H) (validWith W H)
    (pathWith W H (fun s => (le_narrowWidth M s).trans (hW s))) _ _ U hQ hU hc hsup
  · intro x y hx hy
    apply (mem_slotsWith W H _).mpr
    refine ⟨0,by decide,rfl,?_,?_⟩
    · change x.natAbs ≤ radius (H 0)
      exact hx.trans (by unfold radius; omega)
    · have hw : 201*M+400≤W 0 := by simpa [narrowWidth] using hW 0
      change (y+(0:ℤ)*x).natAbs ≤ W 0
      simp only [zero_mul,add_zero]
      exact hy.trans ((show 400≤201*M+400 by omega).trans hw)
  · intro s hs x y hx hy _
    exact (mem_slotsWith W H _).mpr ⟨s,hs,rfl,hx,hy.trans (hW s)⟩

theorem connected_forwardCompact (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) (compactSlots M H) (railHeight (U+1))) :=
  connected_forwardUsing d M H _ (validCompact M H) (pathCompact M H)
    (compact_local M H) (compact_long M H) U hQ hU hc hsup

theorem connected_forward (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) (slotsAt M H) (railHeight (U+1))) :=
  connected_forwardWith d M H (widthAt M) (narrowWidth_le M) U hQ hU hc hsup

end
end TranslationTiling.Compiler.StripLift
