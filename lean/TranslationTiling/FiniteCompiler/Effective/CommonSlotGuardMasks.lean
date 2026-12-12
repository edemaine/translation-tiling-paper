import TranslationTiling.FiniteCompiler.Effective.CommonSlotSeedTemplates

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall SharedCoordinates Effective Packed
open scoped Classical
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance slotGuardMasksFrame : SeedFrame := compactSeedFrame
set_option maxRecDepth 5000

variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance slotGuardMasksAlphabet : AlphabetFamily (system c) := EightSmall.family c

private abbrev APart (p : PartialTest (system c)) :=
  {i : Fin 16 // arithmeticColumn i ∈ p.columns}

abbrev WColumn (p : PartialTest (system c)) := {g : Bool // wangColumn g ∈ p.columns}

def patternDigit (p : PartialTest (system c)) (g : WColumn c p) (d : Fin k) :
    SlotWords.Word m w 3 :=
  wangLetterEquiv c g.val (p.label ⟨wangColumn g.val,g.property⟩) d

private abbrev WPart (p : PartialTest (system c)) :=
  Σ g : WColumn c p, Σ d : Fin k, ↥(patternDigit c p g d).1.val

abbrev Support (p : PartialTest (system c)) := APart c p ⊕ WPart c p

def patternRow (p : PartialTest (system c)) : Support c p → SlotRow k m
  | .inl i => .inl (arithmeticRow i.val)
  | .inr ⟨g,d,i⟩ => wangRow (g.val,d,i.val)

theorem patternRow_inj (p : PartialTest (system c)) :
    Function.Injective (patternRow c p) := by
  rintro (i | ⟨g,d,i⟩) (j | ⟨h,e,j⟩) he
  · apply congrArg Sum.inl
    apply Subtype.ext
    have hh : arithmeticRow i.val = arithmeticRow j.val := Sum.inl.inj he
    exact Fin.ext (congrArg (fun a : ArithmeticMarkers.CommonEight.Row => a.val) hh)
  · cases he
  · cases he
  · have hs : (g.val,d,i.val) = ((h.val,e,j.val) : WangSlot k m) :=
      Sum.inl.inj (Sum.inr.inj he)
    have hg : g = h := Subtype.ext (congrArg Prod.fst hs)
    subst h
    have hd : d = e := congrArg (fun v : WangSlot k m => v.2.1) hs
    subst e
    have hi : i = j := Subtype.ext (congrArg (fun v : WangSlot k m => v.2.2) hs)
    subst j
    rfl

private theorem common_arithmetic_storage : ∀ i j : Fin 16,
    ArithmeticMarkers.CommonEight.storage (arithmeticRow i) = ArithmeticMarkers.CommonEight.storage (arithmeticRow j) →
    i = j ∨ ∃ u v : Fin 8, Sudoku.EightArithmetic.position 5 u = Sudoku.EightArithmetic.position 7 v ∧
      ((arithmeticColumn i = atP u ∧ arithmeticColumn j = atQ v) ∨
       (arithmeticColumn j = atP u ∧ arithmeticColumn i = atQ v)) := by decide +kernel

theorem patternOwner_inj (p : PartialTest (system c)) (hp : p ∈ patterns c) :
    Function.Injective (cycleOwner ∘ patternRow c p) := by
  rintro (i | i) (j | j) h
  · obtain he | ⟨u,v,hv,⟨hi,hj⟩|⟨hj,hi⟩⟩ := common_arithmetic_storage i.val j.val (Sum.inl.inj h)
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (patterns_disjoint c p hp u v (hi ▸ i.property) (hj ▸ j.property) hv).elim
    · exact (patterns_disjoint c p hp u v (hj ▸ j.property) (hi ▸ i.property) hv).elim
  · cases h
  · cases h
  · exact patternRow_inj c p h

def patternLabel (p : PartialTest (system c)) (i : Support c p) :
    RowLabel (patternRow c p i) :=
  match i with
  | .inl i => arithmeticLetterEquiv c i.val (p.label ⟨arithmeticColumn i.val,i.property⟩)
  | .inr ⟨g,d,i⟩ => (patternDigit c p g d).2 i

theorem support_nonempty (p : PartialTest (system c)) (hp : p ∈ patterns c) :
    Nonempty (Support c p) := by
  obtain ⟨i,hi,hm⟩ := patterns_has_arithmetic c p hp
  exact ⟨.inl ⟨⟨i.val,hi⟩,hm⟩⟩

variable (s : SlotParameters k m)

theorem patternActive_iff (p : PartialTest (system c))
    (o : SharedCoordinates.Outputs s.layout) (x : Plane) (u : ∀ i, SharedCoordinates.Low s.layout i) :
    (∀ a : Support c p, s.labelActiveOn o x u (patternRow c p a) (patternLabel c p a)) ↔
      ∀ i (hi : columnIndex i ∈ p.columns),
        s.letterActiveOn c o x u i (p.label ⟨columnIndex i,hi⟩) := by
  constructor
  · intro h i hi
    rcases i with i | g
    · exact h (.inl ⟨i,hi⟩)
    · intro d j
      exact (s.labelActive_wang o x (g,d,j.val) _).mp (h (.inr ⟨⟨g,hi⟩,d,j⟩))
  · intro h i
    rcases i with i | ⟨g,d,j⟩
    · exact h (.inl i.val) i.property
    · exact (s.labelActive_wang o x (g.val,d,j.val) _).mpr (h (.inr g.val) g.property d j)

theorem exists_guardMask (p : PartialTest (system c)) (hp : p ∈ patterns c) :
    ∃ F : Finset (SharedCoordinates.Ambient s.layout),
      (∀ x ∈ F, x.1 = 0) ∧
      (∃ o : SharedCoordinates.Outputs s.layout, Tiles F (Set.range (SharedCoordinates.point s.layout o))) ∧
      ∀ (o : SharedCoordinates.Outputs s.layout), s.cycleDependencies o →
        (Tiles F (Set.range (SharedCoordinates.point s.layout o)) ↔
          ∀ x u, ¬ (∀ i (hi : columnIndex i ∈ p.columns),
            s.letterActiveOn c o x u i (p.label ⟨columnIndex i,hi⟩))) := by
  have := support_nonempty c p hp
  let rows : Support c p ↪ SlotRow k m := ⟨patternRow c p,patternRow_inj c p⟩
  obtain ⟨F,hF,hmass,h⟩ := s.exists_pattern_mask rows (patternLabel c p) (patternOwner_inj c p hp)
  refine ⟨F,hF,hmass,fun o ho => ?_⟩
  rw [h o ho]
  simp only [← s.patternActive_iff c p o,not_forall]
  rfl

open ArithmeticMarkers.CommonVerticalSeed

def seedCyclePasses (o : SharedCoordinates.Outputs s.layout) (g : Guard) :=
  ∀ x u, ∃ j, ¬ s.labelActiveOn o x u (seedRows g j) (seedLabels c g j)

theorem exists_seedMask (g : Guard) :
    ∃ F : Finset (SharedCoordinates.Ambient s.layout),
      (∀ x ∈ F, x.1 = 0) ∧
      (∃ o : SharedCoordinates.Outputs s.layout, Tiles F (Set.range (SharedCoordinates.point s.layout o))) ∧
      ∀ (o : SharedCoordinates.Outputs s.layout), s.cycleDependencies o →
        (Tiles F (Set.range (SharedCoordinates.point s.layout o)) ↔ s.seedCyclePasses c o g) :=
  s.exists_pattern_mask (seedRowsEmbedding g) (seedLabels c g) (seedOwners_distinct g)

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
