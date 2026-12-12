import TranslationTiling.FiniteCompiler.Effective.CommonVerticalSeedGuards
import TranslationTiling.FiniteCompiler.Effective.CommonSlotWordCoordinates

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters

open EightSmall SharedCoordinates ArithmeticMarkers.CommonVerticalSeed Packed
open scoped Classical
open PairSmall (Code pEquiv qEquiv)
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : SeedFrame := compactSeedFrame
variable {k m w : ℕ} {T : LeanWang.TileSet} (c : Code T ((slotRadix m w)^k))
local instance : AlphabetFamily (system c) := EightSmall.family c
set_option maxRecDepth 5000

def seedSize : Guard → ℕ := Sum.elim size size

def seedColumn : (g : Guard) → Fin (seedSize g) → Fin 16
  | .inl h, j => ⟨sampleIndex h j,by have := sampleIndex_lt h j; omega⟩
  | .inr h, j => ⟨8+sampleIndex h j,by have := sampleIndex_lt h j; omega⟩

def seedValue : (g : Guard) → Fin (seedSize g) → ℕ
  | .inl h, j => (pEquiv (letter (Or.inl rfl) h j)).val
  | .inr h, j => (qEquiv (letter (Or.inr rfl) h j)).val

theorem seedAssignments_eq (g : Guard) : assignments g =
    (List.finRange (seedSize g)).map fun j => ((seedColumn g j).val,seedValue g j) := by
  cases g <;> rfl

def seedLetter (g : Guard) (j : Fin (seedSize g)) :
    Letter (system c) (arithmeticColumn (seedColumn g j)) := by
  refine ⟨seedValue g j,?_⟩
  cases g with
  | inl h =>
    have hl := sampleIndex_lt h j
    have he : ∀ i : Fin 16, i.val < 8 → ∀ D, EightSmall.arity D (arithmeticColumn i) = 4 := by
      intro i hi D
      rw [← arithmetic_arity]
      simp [ArithmeticMarkers.CommonEight.cycleArity,arithmeticRow,hi]
    change _ < EightSmall.arity ((slotRadix m w)^k) (arithmeticColumn _)
    rw [he _ (by change sampleIndex h j < 8; omega)]
    exact (pEquiv _).isLt
  | inr h =>
    have he : ∀ i : Fin 16, 8 ≤ i.val → ∀ D, EightSmall.arity D (arithmeticColumn i) = 6 := by
      intro i hi D
      rw [← arithmetic_arity]
      simp [ArithmeticMarkers.CommonEight.cycleArity,arithmeticRow,Nat.not_lt.mpr hi,i.isLt]
    change _ < EightSmall.arity ((slotRadix m w)^k) (arithmeticColumn _)
    rw [he _ (by change 8 ≤ 8 + _; omega)]
    exact (qEquiv _).isLt

def seedRows (g : Guard) : Option (Fin (seedSize g)) → SlotRow k m
  | none => .inl (ArithmeticMarkers.CommonEight.seedRow (seedTag g))
  | some j => .inl (arithmeticRow (seedColumn g j))

private theorem seedStorage_injective (g : Guard) :
    Function.Injective (fun b : Option (Fin (seedSize g)) =>
      ArithmeticMarkers.CommonEight.storage (b.elim (ArithmeticMarkers.CommonEight.seedRow (seedTag g))
        (fun j => arithmeticRow (seedColumn g j)))) := by
  cases g with
  | inl h =>
    rcases h with ⟨b,v⟩
    cases b
    · generalize seedTag (.inl (false,v)) = t
      exact (by decide +kernel : ∀ t : Fin 2, Function.Injective (fun b : Option (Fin 1) =>
        ArithmeticMarkers.CommonEight.storage (b.elim (ArithmeticMarkers.CommonEight.seedRow t) (fun _ => arithmeticRow 0)))) t
    · exact (by decide +kernel : Function.Injective (fun b : Option (Fin 3) =>
        ArithmeticMarkers.CommonEight.storage (b.elim (ArithmeticMarkers.CommonEight.seedRow 0) (fun j => arithmeticRow ⟨j.val+1,by omega⟩))))
  | inr h =>
    rcases h with ⟨b,v⟩
    cases b
    · generalize seedTag (.inr (false,v)) = t
      exact (by decide +kernel : ∀ t : Fin 2, Function.Injective (fun b : Option (Fin 1) =>
        ArithmeticMarkers.CommonEight.storage (b.elim (ArithmeticMarkers.CommonEight.seedRow t) (fun _ => arithmeticRow 8)))) t
    · exact (by decide +kernel : Function.Injective (fun b : Option (Fin 3) =>
        ArithmeticMarkers.CommonEight.storage (b.elim (ArithmeticMarkers.CommonEight.seedRow 0) (fun j => arithmeticRow ⟨8+(j.val+1),by omega⟩))))

theorem seedOwners_distinct (g : Guard) : Function.Injective (@cycleOwner k m ∘ seedRows g) := by
  intro a b h
  apply seedStorage_injective g
  cases a <;> cases b <;> exact Sum.inl.inj h

def seedRowsEmbedding (g : Guard) : Option (Fin (seedSize g)) ↪ SlotRow k m :=
  ⟨seedRows g, fun _ _ he => seedOwners_distinct g (congrArg cycleOwner he)⟩

def seedLabels (g : Guard) :
    (i : Option (Fin (seedSize g))) → RowLabel (seedRows (k := k) (m := m) g i)
  | none => seedLabel (seedTag g)
  | some j => arithmeticLetterEquiv c _ (seedLetter c g j)

/-- The first assignment queries the seed and the others query the arithmetic board. -/
def seedAssignments (g : Guard) := (16+(seedTag g).val,0) :: assignments g

def verticalSeedTests := templates.map fun (t,xs) => (16+t.val,0) :: xs

theorem verticalSeedTests_mem (xs : List (ℕ × ℕ)) :
    xs ∈ verticalSeedTests ↔ ∃ g : Guard, seedAssignments g = xs := by
  rw [verticalSeedTests,List.mem_map]
  constructor
  · rintro ⟨ts,ht,rfl⟩
    obtain ⟨g,rfl⟩ := (mem_templates ts).mp ht
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨(seedTag g,assignments g),(mem_templates _).mpr ⟨g,rfl⟩,rfl⟩

theorem seedAssignments_nodup (g : Guard) : ((seedAssignments g).map Prod.fst).Nodup := by
  simp only [seedAssignments,List.map_cons,List.nodup_cons,assignment_rows_nodup,and_true]
  rw [seedAssignments_eq]
  simp only [List.map_map,List.mem_map,List.mem_finRange,true_and,not_exists]
  intro j he
  have := (seedColumn g j).isLt
  change (seedColumn g j).val = 16 + _ at he
  omega

theorem verticalSeedTests_index {xs : List (ℕ × ℕ)} (hs : xs ∈ verticalSeedTests)
    {p : ℕ × ℕ} (hp : p ∈ xs) : p.1 < 18 := by
  obtain ⟨g,rfl⟩ := (verticalSeedTests_mem _).mp hs
  rcases List.mem_cons.mp hp with rfl | ha
  · have := (seedTag g).isLt; dsimp; omega
  · rw [seedAssignments_eq] at ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact (seedColumn g j).isLt.trans (by decide)

theorem seed_matches_word (W : WordArray (system c)) (x : Plane) (g : Guard) :
    (∀ p ∈ assignments g, digitAt c W x p.1 = p.2) ↔
    ∀ j, seedLetter c g j = W (arithmeticColumn (seedColumn g j))
      (lineValue (system c) (arithmeticColumn (seedColumn g j)) x) := by
  rw [seedAssignments_eq]
  simp only [List.mem_map,List.mem_finRange,true_and,forall_exists_index,forall_apply_eq_imp_iff]
  apply forall_congr'
  intro j
  have h := (seedColumn g j).isLt
  rw [digitAt,dite_eq_left (show (seedColumn g j).val < 18 by omega)]
  have hc : (⟨(seedColumn g j).val,by omega⟩ : Fin 18) = arithmeticColumn (seedColumn g j) :=
    Fin.ext rfl
  rw [hc]
  exact ⟨fun he => Fin.ext he.symm,fun he => (congrArg Fin.val he).symm⟩

end
end TranslationTiling.FiniteCompiler.Packed.CommonEight.SlotParameters
