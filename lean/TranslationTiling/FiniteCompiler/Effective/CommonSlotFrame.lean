import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticCorrectness
import TranslationTiling.FiniteCompiler.Effective.CommonSlotFinite
import TranslationTiling.FiniteCompiler.Effective.SlotInvariance
import TranslationTiling.FiniteCompiler.Effective.FourValueDeckCorrect
import TranslationTiling.FiniteCompiler.Effective.FourValueStrip

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open Compiler Compiler.Effective Effective SharedCoordinates Packed
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : SlotParameters k m)

def arithmeticTiles : List (Finset (SharedCoordinates.Ambient s.layout)) :=
  ArithmeticMarkers.CommonEight.baseline.map fun F => s.oldTileLift (F.toFinset.image (decodePoint ArithmeticMarkers.CommonEight.layout))

def anchorTests : List (Finset (SharedCoordinates.Ambient s.layout)) :=
  (Finset.univ : Finset (ArithmeticMarkers.CommonEight.Row × AddedRow k m)).toList.map fun (i,j) =>
    productInvariance s.layout (privateUseful s.layout (.inl i)) (lowStep s.layout (.inr j))

variable (o : SharedCoordinates.Outputs s.layout)
local notation "Holds" => fun F => Tiles F (Set.range (SharedCoordinates.point s.layout o))

private theorem tiles_map_translate_iff {G : Type*} [AddCommGroup G]
    (A : Finset G) (B : Set G) (d : G) :
    Tiles (A.map (Equiv.addRight d).toEmbedding) B ↔ Tiles A B := by
  let e := Equiv.addRight d
  let E := (A.equivMap e.toEmbedding).prodCongr (Equiv.refl B)
  change Function.Bijective (fun p : ↥(A.map e.toEmbedding) × B => p.1.val + p.2.val) ↔
    Function.Bijective (fun p : ↥A × B => p.1.val + p.2.val)
  have hm : (fun p : ↥(A.map e.toEmbedding) × B => p.1.val + p.2.val) ∘ E =
      e ∘ (fun p : ↥A × B => p.1.val + p.2.val) := by
    funext p
    change p.1.val + d + p.2.val = p.1.val + p.2.val + d
    exact add_right_comm _ _ _
  exact (Function.Bijective.of_comp_iff _ E.bijective).symm.trans
    (hm.symm ▸ e.bijective.of_comp_iff' _)

theorem fourValueHolds_shift (d : Plane) (F : CyclicTile) (a : FourValueOutputGraph 0) :
    fourValueHolds 0 a (shiftCyclicMask d F) ↔ fourValueHolds 0 a F := by
  let G := SharedCoordinates.Ambient (fourValueLayout 0)
  let t : G := (d,0)
  let e : G ≃ G := Equiv.addRight t
  let A : Finset G := F.toFinset.image (decodePoint (fourValueLayout 0))
  let B : Set G := Set.range (SharedCoordinates.point (fourValueLayout 0) a)
  have hd (f : CyclicPoint) : e (decodePoint (fourValueLayout 0) f) =
      decodePoint (fourValueLayout 0) (f.1+d,f.2) :=
    Prod.ext rfl (add_zero _)
  have he : (shiftCyclicMask d F).toFinset.image (decodePoint (fourValueLayout 0)) =
      A.map e.toEmbedding := by
    ext w
    constructor
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact Finset.mem_map.mpr ⟨decodePoint (fourValueLayout 0) f,
        Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hf,rfl⟩,hd f⟩
    · intro hw
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨(f.1+d,f.2),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,List.mem_toFinset.mp hf,rfl⟩),(hd f).symm⟩
  change Tiles _ B ↔ Tiles A B
  rw [he]
  exact tiles_map_translate_iff A B t

theorem arithmetic_holds (h : ∀ F ∈ s.arithmeticTiles, Holds F) (F : CyclicTile)
    (hF : F ∈ ArithmeticMarkers.CommonEight.baseline) (v : s.ExtraLow) :
    ArithmeticMarkers.CommonEight.boardHolds (s.oldSlice o v) F :=
  (s.oldTileLift_iff _ o).mp (h _ (List.mem_map.mpr ⟨F,hF,rfl⟩)) v

theorem arithmetic_dependence (h : ∀ F ∈ s.arithmeticTiles, Holds F) (v : s.ExtraLow) :
    ArithmeticMarkers.CommonEight.baseFrame.Dependence (s.oldSlice o v) :=
  ArithmeticMarkers.CommonEight.baseline_dependence _ (fun F hF => s.arithmetic_holds o h F hF v)

def arithmeticRead (i : ArithmeticMarkers.CommonEight.Row) (a : ArithmeticMarkers.CommonEight.CycleLabel i) :
    Factor s.layout →+ ArithmeticMarkers.CommonEight.baseFrame.CycleObserved i a :=
  (ArithmeticMarkers.CommonEight.baseFrame.usefulCycleRead i a).comp (privateUseful s.layout (.inl (ArithmeticMarkers.CommonEight.storage i)))

theorem arithmeticRead_decode (i : ArithmeticMarkers.CommonEight.Row) (a : ArithmeticMarkers.CommonEight.CycleLabel i) (n : ℕ) :
    s.arithmeticRead i a (decode s.layout n) =
      ((n : ZMod (ArithmeticMarkers.CommonEight.baseFrame.cycleModuli i a).1),
       (n : ZMod (ArithmeticMarkers.CommonEight.baseFrame.cycleModuli i a).2)) :=
  ArithmeticMarkers.CommonEight.baseFrame.cycleRead_decode i a n

theorem arithmetic_privateAt (h : ∀ F ∈ s.arithmeticTiles, Holds F)
    (ha : ∀ F ∈ s.anchorTests, Holds F) (x : SharedCoordinates.Base s.layout)
    (u : ∀ j, SharedCoordinates.Low ArithmeticMarkers.CommonEight.layout j)
    (i : ArithmeticMarkers.CommonEight.Row) (a : ArithmeticMarkers.CommonEight.CycleLabel i)
    (hu : ∀ j ∈ ArithmeticMarkers.CommonEight.baseFrame.group i, j ≠ i → x.2 (.inl j) = u j) :
    s.arithmeticRead i a (SharedCoordinates.point s.layout o x).2 =
      ArithmeticMarkers.CommonEight.baseFrame.rowFunction (s.oldSlice o 0) x.1 u i a (x.2 (.inl i)) := by
  let f (x : SharedCoordinates.Base s.layout) := o.privateOutput x (.inl (ArithmeticMarkers.CommonEight.storage i))
  let x₀ : ArithmeticMarkers.CommonEight.BoardBase := (x.1,fun j => x.2 (.inl j))
  let J : Set (SlotRow k m) := Set.range Sum.inl
  have hl : ∀ j ∉ J, ∀ b, f (b-lowStep s.layout j) = f b := by
    intro j hj
    rcases j with j | j
    · exact (hj ⟨j,rfl⟩).elim
    · exact (productInvariance_iff s.layout _ _ o).mp
        (ha _ (List.mem_map.mpr ⟨(ArithmeticMarkers.CommonEight.storage i,j),by simp,rfl⟩))
  have hx := factor_selected_lows s.layout f J hl x.1 x.2 (s.joinBase x₀ 0).2 (by
    rintro _ ⟨j,rfl⟩
    rfl)
  change ArithmeticMarkers.CommonEight.baseFrame.usefulCycleRead i a (f x) = _
  rw [hx]
  exact ArithmeticMarkers.CommonEight.baseFrame.rowFunction_factors (s.arithmetic_dependence o h 0) x.1 u x₀.2 i a hu

theorem arithmetic_active (h : ∀ F ∈ s.arithmeticTiles, Holds F)
    (i : ArithmeticMarkers.CommonEight.Ordinary) (x : Plane) :
    ∃ a : ArithmeticMarkers.CommonEight.CycleLabel (ArithmeticMarkers.CommonEight.ordinaryRow i),
      DigitActive (ArithmeticMarkers.CommonEight.baseFrame.rowFunction (s.oldSlice o 0) x 0
        (ArithmeticMarkers.CommonEight.ordinaryRow i) a) ⊤ := by
  obtain ⟨j,hj⟩ := ArithmeticMarkers.CommonEight.baseline_active (s.oldSlice o 0)
    (fun F hF => s.arithmetic_holds o h F hF 0) i x
  let e := finCongr (ArithmeticMarkers.CommonEight.arity_eq i)
  refine ⟨e j, (ArithmeticMarkers.CommonEight.baseFrame.cycle_active_ordinary ArithmeticMarkers.CommonEight.crt _ i _ x 0).mpr ?_⟩
  have he : ArithmeticMarkers.CommonEight.ordinaryLabel i (e j) = j := e.symm_apply_apply j
  rw [he]
  exact hj

theorem arithmetic_seed_active (h : ∀ F ∈ s.arithmeticTiles, Holds F) (t : Fin 2)
    (a : ArithmeticMarkers.CommonEight.CycleLabel (ArithmeticMarkers.CommonEight.seedRow t)) :
    ∃ x : Plane, DigitActive
      (ArithmeticMarkers.CommonEight.baseFrame.rowFunction (s.oldSlice o 0) x 0 (ArithmeticMarkers.CommonEight.seedRow t) a) ⊤ := by
  obtain ⟨x,hx⟩ := ArithmeticMarkers.CommonEight.baseline_seed_active (s.oldSlice o 0)
    (fun F hF => s.arithmetic_holds o h F hF 0) t
  exact ⟨x,(ArithmeticMarkers.CommonEight.baseFrame.cycle_active_seed ArithmeticMarkers.CommonEight.crt _ t a x 0).mpr hx⟩

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
