import TranslationTiling.FiniteCompiler.Effective.CommonSlotDeck
import TranslationTiling.FiniteCompiler.Effective.CommonSlotAssembly

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall GuardedCompiler SharedCoordinates Compiler Compiler.Effective Effective Compiler.StripLift Packed
open Compiler.Size
open scoped Classical
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotPolycubeFrame : SeedFrame := compactSeedFrame
set_option maxRecDepth 8000

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance slotPolycubeAlphabet : AlphabetFamily (system c) := EightSmall.family c
variable (s : SlotParameters k m)

private theorem slotDeck_strip_of (hwm : w ≤ m) {H : ℕ → ℕ}
    (hArith : ∀ j < 17, ArithmeticMarkers.CommonEight.radii.getD j 0 ≤ H j)
    (hmask : ∀ (g : Bool) (d : Fin k) (S : Finset (Fin m)) (hS : S.card = m+1-w)
      (v : SharedCoordinates.Ambient s.layout),
      v ∈ s.activationTest g d S (selected_nonempty hwm hS) →
        TestSupportAt 35 H v.1)
    (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.slotDeck c hwm)
    (v : SharedCoordinates.Ambient s.layout) (hv : v ∈ F) :
    TestSupportAt 35 H v.1 := by
  have hH : 1 ≤ H 0 := (by decide : 1 ≤ ArithmeticMarkers.CommonEight.radii.getD 0 0).trans (hArith 0 (by decide))
  have hz : TestSupportAt 35 H 0 := Or.inl (by simp)
  rcases (s.slotDeck_membership c hwm F).mp hF with
    rfl | ha | hb | ⟨i,j,hj⟩ | ⟨g,i,hi⟩ | ⟨g,d,S,hS,rfl⟩ | ⟨seed,rfl⟩ | ⟨p,hp,rfl⟩
  · simp only [productKernel,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and] at hv
    obtain ⟨⟨a,ha⟩,_⟩ := hv
    have hh : (0 : Plane) = v.1 := congrArg Prod.fst ha
    exact hh ▸ hz
  · exact s.arithmetic_strip hArith F ha v hv
  · exact s.anchor_strip H F hb v hv
  · exact s.marker_strip hH i j F hj v hv
  · exact s.fallback_strip hH g i F hi v hv
  · exact hmask g d S hS v hv
  · rw [(s.exists_seedMask c seed).choose_spec.1 v hv]
    exact hz
  · rw [(s.exists_guardMask c p hp).choose_spec.1 v hv]
    exact hz

theorem slotDeck_strip (hwm : w ≤ m) {Q : ℕ}
    (hQ : ∀ j, s.prime j ≤ Q)
    (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.slotDeck c hwm)
    (v : SharedCoordinates.Ambient s.layout) (hv : v ∈ F) :
    TestSupportAt 35 (fun _ => slotRadius Q m) v.1 := by
  apply s.slotDeck_strip_of c hwm (fun j _ => (markerArithmeticRadii_le j).trans (le_max_left ..)) _ F hF v hv
  intro g d S hS v hv
  have := shiftCount_neZero (selected_nonempty hwm hS)
  exact strip_mono (le_max_right ..) (s.mask_strip hQ g d S v hv)

theorem slotDeck_strip_refined (hwm : w ≤ m)
    (hD : ∀ i, s.slotOffsetFactor i ≤ slotSlopeFactorCap k m i.1)
    (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.slotDeck c hwm)
    (v : SharedCoordinates.Ambient s.layout) (hv : v ∈ F) :
    TestSupportAt 35 (fun j => (slotAssemblyRadii k m w).getD j 0) v.1 := by
  apply s.slotDeck_strip_of c hwm (fun _ hj => slotAssemblyRadii_arithmetic_le hj) _ F hF v hv
  intro g d S hS v hv
  have := shiftCount_neZero (selected_nonempty hwm hS)
  by_cases h : k = 2 ∧ m = 1 ∧ w = 1
  · obtain ⟨rfl,rfl,rfl⟩ := h
    have hs : S.card = 1 := by simpa using hS
    obtain ⟨hd,hline⟩ := s.mask_on_slope g d S v hv
    have hcap : s.offsetOrder g d S ≤ twoDigitOffsetCap g := by
      rw [s.offsetOrder_factors]
      have hp := Finset.prod_le_prod (s := Finset.univ)
        (g := fun _ : SelectedSlot S => slotSlopeFactorCap 2 1 g)
        (fun i _ => hD (g,d,i))
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,hs,pow_one] at hp
      simpa [slotSlopeFactorCap] using hp
    refine Or.inr ⟨if g then 0 else 2,by cases g <;> decide,hd.trans (hcap.trans ?_),?_⟩
    · cases g <;> decide
    · cases g <;> exact hline
  · have hcard := Finset.card_le_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    apply strip_mono_at _ (s.mask_strip_factors (fun i => (hD i).trans (slotSlopeFactorCap_le k m i.1)) g d S v hv)
    intro j hj
    rw [slotAssemblyRadii_getD h hj]
    exact (Nat.pow_le_pow_right (slotOffsetFactorCap_pos k m) (le_min hcard hS.le)).trans (le_max_right ..)

private def fixedPicker : ArithmeticMarkers.CommonEight.Picker := fun i _ =>
  ⟨0,by rw [ArithmeticMarkers.CommonEight.labels_length]; split <;> decide⟩

theorem slotDeck_has_mass (hwm : w ≤ m)
    (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ s.slotDeck c hwm) :
    ∃ o : SharedCoordinates.Outputs s.layout, Tiles F (Set.range (SharedCoordinates.point s.layout o)) := by
  let old := ArithmeticMarkers.CommonEight.board fixedPicker
  let pick : SlotPicker k m := fun _ _ => some 0
  let o := s.slotModel old pick
  have h := s.model_dependencies fixedPicker pick
  rcases (s.slotDeck_membership c hwm F).mp hF with
    rfl | ha | hb | ⟨i,j,hj⟩ | ⟨g,i,hi⟩ | ⟨g,d,S,hS,rfl⟩ | ⟨seed,rfl⟩ | ⟨p,hp,rfl⟩
  · exact ⟨o,(productKernel_iff s.layout _).mpr ⟨o,rfl⟩⟩
  · exact ⟨o,h.1 F ha⟩
  · exact ⟨o,h.2.1 F hb⟩
  · exact ⟨o,h.2.2 i j F hj⟩
  · exact ⟨o,s.model_fallbackTests old pick g i F hi⟩
  · refine ⟨o,?_⟩
    have := shiftCount_neZero (selected_nonempty hwm hS)
    change Tiles (s.mask g d S) _
    apply s.model_mask
    intro _
    obtain ⟨i,hi⟩ := selected_nonempty hwm hS
    exact ⟨⟨i,hi⟩,by simp [stateAt,pick]⟩
  · exact (s.exists_seedMask c seed).choose_spec.2.1
  · exact (s.exists_guardMask c p hp).choose_spec.2.1

/-- The constant-weight simulation and the geometric assembly agree on
the same ordinary positive masks. -/
theorem slot_polycube (hwm : w ≤ m) {P Q : ℕ}
    (hPr : PrimeBound (order s.layout) P) (hP : 3 < P) (hQ : ∀ j, s.prime j ≤ Q) :
    ∃ U : Tile 3, U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      U.length ≤ reservedVolumeCap 35 (fun _ => slotRadius Q m) s.period (order s.layout / s.period)
        (reservedCap (stackTestCap P (s.slotDeck c hwm).length) P) := by
  let Fs := (s.slotDeck c hwm).tail
  have hmem (F : Finset (SharedCoordinates.Ambient s.layout)) (hF : F ∈ Fs) :
      F ∈ s.slotDeck c hwm := List.mem_of_mem_tail hF
  obtain ⟨U,hU,hcon,he,hsize⟩ := s.slot_assembly Fs hPr hP
    (fun F hF => s.slotDeck_strip c hwm hQ F (hmem F hF))
    (fun F hF => s.slotDeck_has_mass c hwm F (hmem F hF))
  refine ⟨U,hU,hcon,(s.slotDeck_iff c hwm).trans ?_,?_⟩
  · exact he
  · exact hsize

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
