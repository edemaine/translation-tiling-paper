import TranslationTiling.FiniteCompiler.Effective.RankedAxisStrip

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler Compiler.Size Compiler.Effective Compiler.StripLift
open FiniteCompiler.Effective PairSmall GuardedCompiler RankedAxis
open scoped Classical
noncomputable section
local instance rankedAxisDeckAssemblyFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet} (s : RankedAxisParameters k m)
variable (c : Code T ((radix m w)^k)) (hw : w ≤ 3*m)
local instance rankedAxisDeckAssemblyAlphabet : AlphabetFamily (system c) := GuardedCompiler.alphabet c
local instance rankedAxisDeckAssemblyDecEq : DecidableEq (SharedCoordinates.Ambient s.layout) :=
  fun a b => Classical.propDecidable (a = b)

abbrev DeckMask := Finset (SharedCoordinates.Ambient s.layout)

structure DeckMembers (F : List CyclicTile) : Prop where
  arithmetic : ∀ A : DeckMask s, A ∈ s.arithmeticTiles → ∃ G ∈ F,
    G.toFinset.image (decodePoint s.layout) = A
  anchors : ∀ A : DeckMask s, A ∈ s.anchorTests → ∃ G ∈ F,
    G.toFinset.image (decodePoint s.layout) = A
  markers : ∀ row j A, A ∈ s.dependenceTests (s.observeMarker row j) row.1 (markerControls row j) →
    ∃ G ∈ F, G.toFinset.image (decodePoint s.layout) = A
  fallback : ∀ g i a A, A ∈ s.dependenceTests (s.observeFallback (g,i,a,false)) g (fallbackControls g i a) →
    ∃ G ∈ F, G.toFinset.image (decodePoint s.layout) = A
  activation : ∀ g d v (hv : capWeight v < w), ∃ G ∈ F,
    G.toFinset.image (decodePoint s.layout) = @mask k m s g d v (count_neZero hv hw)
  seed : ∀ t i a, ¬ LetterSeedSet (system c) t (arithmeticColumn i) a → ∃ G ∈ F,
    G.toFinset.image (decodePoint s.layout) = s.guardMask (s.blocksOfRoles (seedCycle c t i a))
  patterns : ∀ p ∈ patterns c, ∀ v : WangSlot k m → Bool,
    ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport c p), ∃ G ∈ F,
      G.toFinset.image (decodePoint s.layout) =
        s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e))

inductive DeckKind : DeckMask s → Prop
  | arithmetic {A} : A ∈ s.arithmeticTiles → DeckKind A
  | anchor {A} : A ∈ s.anchorTests → DeckKind A
  | marker {A} (row j) :
    A ∈ s.dependenceTests (s.observeMarker row j) row.1 (markerControls row j) → DeckKind A
  | fallback {A} (g i a) :
    A ∈ s.dependenceTests (s.observeFallback (g,i,a,false)) g (fallbackControls g i a) → DeckKind A
  | activation (g d v) (hv : capWeight v < w) :
    DeckKind (@mask k m s g d v (count_neZero hv hw))
  | seed (t i a) :
    ¬ LetterSeedSet (system c) t (arithmeticColumn i) a →
      DeckKind (s.guardMask (s.blocksOfRoles (seedCycle c t i a)))
  | pattern (p) (hp : p ∈ patterns c) (v : WangSlot k m → Bool)
      (t : ℕ) [NeZero t] (e : ZMod t ≃ PatternSupport c p) :
    DeckKind (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))

private theorem deck_mask_strip {P : ℕ} (hP : ∀ i, s.prime i ≤ P)
    {A : DeckMask s} (hA : s.DeckKind c hw A)
    (x : SharedCoordinates.Ambient s.layout) (hx : x ∈ A) :
    TestSupportAt 35 (fun _ => rankedRadius P m) x.1 := by
  have hrad : 1 ≤ rankedRadius P m :=
    ((by decide : 1 ≤ arithmeticStripRadii.getD 0 0).trans (SlotParameters.arithmeticStripRadii_le 0)).trans
      (le_max_left ..)
  cases hA with
  | arithmetic h => exact s.arithmetic_strip (fun j _ => (SlotParameters.arithmeticStripRadii_le j).trans (le_max_left ..)) _ h x hx
  | anchor h => exact s.anchor_strip _ _ h x hx
  | marker row j h => exact s.dependence_strip hrad _ _ _ _ h x hx
  | fallback g i a h => exact s.dependence_strip hrad _ _ _ _ h x hx
  | activation g d v hv =>
    haveI := count_neZero hv hw
    exact s.activation_strip hP g d v x hx
  | seed t i a _ =>
    simp only [guardMask,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and] at hx
    obtain ⟨⟨f,hf⟩,_⟩ := hx
    rw [show x.1 = 0 from (congrArg Prod.fst hf).symm]
    exact Or.inl (by simp)
  | pattern p _ v t e =>
    simp only [guardMask,Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and] at hx
    obtain ⟨⟨f,hf⟩,_⟩ := hx
    rw [show x.1 = 0 from (congrArg Prod.fst hf).symm]
    exact Or.inl (by simp)

private theorem deck_mask_mass (W : WordArray (system c)) {A : DeckMask s}
    (hA : s.DeckKind c hw A) :
    ∃ o : SharedCoordinates.Outputs s.layout, Tiles A (Set.range (SharedCoordinates.point s.layout o)) := by
  let o := s.sudokuModel c W
  have hd := s.sudoku_model_dependencies c W
  have hf := s.model_fallbackDepends (fourValueModel (arithmeticPicker c W)) (wordPicker c W)
  cases hA with
  | arithmetic h => exact ⟨o,hd.1 _ h⟩
  | anchor h => exact ⟨o,hd.2.1 _ h⟩
  | marker row j h => exact ⟨o,hd.2.2 row j _ h⟩
  | fallback g i a h => exact ⟨o,hf g i a _ h⟩
  | activation g d v hv => exact ⟨o,s.sudoku_model_activations c W hw g d v hv⟩
  | seed t i a _ => exact s.guard_satisfiable _ (s.role_distinct _ (seedCycle_distinct c t i a))
  | pattern p _ v t e =>
    exact s.guard_satisfiable _ (s.role_distinct _ ((patternRole_injective c p v).comp e.injective))

private theorem deck_mask_complete {o : SharedCoordinates.Outputs s.layout}
    (hd : s.GuardDependencies o) (hf : s.FallbackDepends o)
    (ha : s.ActivationHolds o hw) (hs : s.SeedTestsHold c o)
    (hg : ∀ p ∈ patterns c, ∀ v : WangSlot k m → Bool,
      ∀ (t : ℕ) [NeZero t] (e : ZMod t ≃ PatternSupport c p),
        Tiles (s.guardMask (s.blocksOfRoles (patternRole c p v ∘ e)))
          (Set.range (SharedCoordinates.point s.layout o))) :
    ∀ A, s.DeckKind c hw A → Tiles A (Set.range (SharedCoordinates.point s.layout o)) := by
  intro A hA
  cases hA with
  | arithmetic h => exact hd.1 _ h
  | anchor h => exact hd.2.1 _ h
  | marker row j h => exact hd.2.2 row j _ h
  | fallback g i a h => exact hf g i a _ h
  | activation g d v hv => exact ha g d v hv
  | seed t i a h => exact hs t i a h
  | pattern p hp v t e => exact hg p hp v t e

theorem ranked_polycube_decoded (W : WordArray (system c))
    {P : ℕ} (hPrime : PrimeBound (order s.layout) P) (hP : 3 < P) (hbound : ∀ i, s.prime i ≤ P)
    (K : CyclicTile) (Fs : List CyclicTile) (hK : K.toFinset.image (decodePoint s.layout) = productKernel s.layout)
    (hmem : s.DeckMembers c hw Fs)
    (hall : ∀ F ∈ Fs, s.DeckKind c hw (F.toFinset.image (decodePoint s.layout))) :
    let H := rankedRadius P m
    let X := SlotParameters.stackTestCap P (K::Fs).length
    let U := guardedAssembly (((order s.layout,P,X),s.period,H),K::Fs)
    U ≠ [] ∧ FaceConnected U ∧ (LeanWang.TilesPlane T ↔ TranslationTiling.Tiles U) ∧
      U.length ≤ reservedVolumeCap 35 (fun _ => H) s.period (order s.layout/s.period) (reservedCap X P) := by
  let ds (F : CyclicTile) := F.toFinset.image (decodePoint s.layout)
  obtain ⟨hne,hconn,hiff,hsize⟩ := s.slot_assembly_decoded K Fs hPrime hP hK
    (fun F hF x hx => s.deck_mask_strip c hw hbound (hall F hF) x hx)
    (fun F hF => s.deck_mask_mass c hw W (hall F hF))
  refine ⟨hne,hconn,?_ ,hsize⟩
  refine Iff.trans ?_ hiff
  constructor
  · intro hT
    obtain ⟨o,hd,hf,ha,hs,hg⟩ := s.ranked_constraints_complete c hw hT
    refine ⟨Set.range (SharedCoordinates.point s.layout o),?_⟩
    intro F hF
    rcases List.mem_cons.mp hF with rfl | he
    · rw [hK]
      exact (productKernel_iff s.layout _).mpr ⟨o,rfl⟩
    · exact s.deck_mask_complete c hw hd hf ha hs hg _ (hall F he)
  · rintro ⟨A,hA⟩
    have hk : Tiles (productKernel s.layout) A := by rw [←hK]; exact hA K (List.mem_cons_self ..)
    obtain ⟨o,rfl⟩ := (productKernel_iff s.layout A).mp hk
    have ht (F : DeckMask s) (hF : ∃ G ∈ Fs, ds G = F) :
        Tiles F (Set.range (SharedCoordinates.point s.layout o)) := by
      obtain ⟨G,hG,rfl⟩ := hF
      exact hA G (List.mem_cons_of_mem _ hG)
    refine s.ranked_constraints_sound c o hw ⟨?_,?_,?_⟩ ?_ ?_ ?_ ?_
    · intro F hF; exact ht _ (hmem.arithmetic F hF)
    · intro F hF; exact ht _ (hmem.anchors F hF)
    · intro row j F hF; exact ht _ (hmem.markers row j F hF)
    · intro g i a F hF; exact ht _ (hmem.fallback g i a F hF)
    · intro g d v hv; exact ht _ (hmem.activation g d v hv)
    · intro t i a ha; exact ht _ (hmem.seed t i a ha)
    · intro p hp v
      obtain ⟨t,inst,e,h⟩ := hmem.patterns p hp v
      exact ⟨t,inst,e,ht _ h⟩

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
