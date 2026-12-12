import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticDependence
import TranslationTiling.FiniteCompiler.Effective.SharedKernel
import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticCRT
import TranslationTiling.FiniteCompiler.Effective.MaskTranslations

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open Compiler Compiler.Effective Packed SharedCoordinates
open scoped Classical
noncomputable section

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option allowUnsafeReducibility true
attribute [local reducible] baseFrame Frame.current

def boardHolds (o : Board) (A : CyclicTile) : Prop :=
  Tiles (A.toFinset.image (SharedCoordinates.decodePoint layout))
    (Set.range (SharedCoordinates.point layout o))

theorem shifted_iff (o : Board) (d : Plane) (A : CyclicTile) :
    boardHolds o (shiftCyclicMask d A) ↔ boardHolds o A := by
  let e := Equiv.addRight ((d,0) : SharedCoordinates.Ambient layout)
  let F := A.toFinset.image (SharedCoordinates.decodePoint layout)
  let G := Set.range (SharedCoordinates.point layout o)
  have hpoint (f : CyclicPoint) : SharedCoordinates.decodePoint layout (f.1+d,f.2) =
      e (SharedCoordinates.decodePoint layout f) := Prod.ext rfl (add_zero _).symm
  have h : (shiftCyclicMask d A).toFinset.image (SharedCoordinates.decodePoint layout) =
      F.image e := by
    ext w
    simp only [F,shiftCyclicMask,Finset.mem_image,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
      exact ⟨_,⟨f,hf,rfl⟩,(hpoint f).symm⟩
    · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
      exact ⟨_,⟨f,hf,rfl⟩,hpoint f⟩
  unfold boardHolds
  have he : F.map e.toEmbedding = F.image e := Finset.map_eq_image _ _
  rw [h,← he]
  let E := (F.equivMap e.toEmbedding).prodCongr (Equiv.refl G)
  change Function.Bijective (fun p : ↥(F.map e.toEmbedding) × G => p.1.val + p.2.val) ↔
    Function.Bijective (fun p : ↥F × G => p.1.val + p.2.val)
  have hm : (fun p : ↥(F.map e.toEmbedding) × G => p.1.val + p.2.val) ∘ E =
      e ∘ (fun p : ↥F × G => p.1.val + p.2.val) := by
    funext p
    change p.1.val + (d,0) + p.2.val = p.1.val + p.2.val + (d,0)
    exact add_right_comm _ _ _
  exact (Function.Bijective.of_comp_iff _ E.bijective).symm.trans
    (hm.symm ▸ e.bijective.of_comp_iff' _)

def lowVector (j : Option Row) : ∀ i, SharedCoordinates.Low layout i :=
  fun i => if j = some i then 1 else 0

def lowCodes (j : Option Row) : CongruenceList :=
  (List.finRange 20).map fun i => (layout.lowSize i,(lowVector j i).val)

theorem lowCodes_spec (j : Option Row) (c : ℕ × ℕ) :
    c ∈ lowCodes j ↔ ∃ i, (layout.lowSize i,(lowVector j i).val) = c := by
  simp [lowCodes]

theorem lowVector_none : lowVector none = 0 := by
  funext i
  simp [lowVector]

theorem lowVector_some (j : Row) :
    lowVector (some j) = Function.update (0 : ∀ i, SharedCoordinates.Low layout i) j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    simp [lowVector]
  · simp [lowVector,Function.update_of_ne h,h,Ne.symm h]


def ownCode (i : Row) (h : Plane) (j : Option Row) : CyclicTile :=
  invarianceCodes (order layout) lowList (layout.firstSize (storage i))
    (layout.secondSize (storage i)) h (lowCodes j)

theorem ownCode_iff (o : Board) (i : Row) (h : Plane) (j : Option Row) :
    boardHolds o (ownCode i h j) ↔
      ∀ x : BoardBase, baseFrame.owned o i (x-(h,lowVector j)) = baseFrame.owned o i x :=
  by
    let ψ := privateUseful layout (storage i)
    apply tiles_invariance_iff (baseProjection layout) (ψ.comp (AddMonoidHom.snd Plane (Factor layout)))
      (SharedCoordinates.point layout o) (baseProjection_point layout o) (h,lowVector j)
    exact mem_decoded_invariance layout crt ψ (privateUseful_decode layout (storage i))
      lowList lowList_mem (lowCodes j) h (lowVector j) (lowCodes_spec j)

def lineCode (i : Ordinary) : CyclicTile := ownCode (ordinaryRow i) (1,-(slope i : ℤ)) none

theorem lineCode_iff (o : Board) (i : Ordinary) : boardHolds o (lineCode i) ↔
    ∀ x : BoardBase, baseFrame.owned o (ordinaryRow i) (x-(((1,-(slope i : ℤ)) : Plane),0)) =
      baseFrame.owned o (ordinaryRow i) x := by
  rw [lineCode,ownCode_iff,lowVector_none]

def rowActivation (i : Ordinary) : CyclicTile :=
  numericalSlotActivation (order layout,slope i,[low i],otherLows (ordinaryRow i),
    (baseFrame.read i).moduliList,[])

theorem rowActivation_eq (i : Ordinary) :
    (rowActivation i).toFinset = ((baseFrame.read i).codes (slope i)).toFinset := by
  unfold rowActivation
  rw [← low_ordinary i]
  exact (baseFrame.read i).numerical_eq _ _ (fun r =>
    (otherLows_mem _ r).trans (exists_congr fun j => and_congr_right fun _ => eq_comm))

def center (i : Ordinary) : Plane :=
  let H : ℤ := ((baseFrame.read i).modulus / 2 : ℕ)
  (-H,(slope i : ℤ)*H)


def lowMasks : List CyclicTile :=
  (List.finRange 20).flatMap fun i => ((List.finRange 20).filter (fun j => storage j != storage i)).map
    fun j => ownCode i 0 (some j)

def seedMasks : List CyclicTile :=
  (List.finRange 2).flatMap fun t =>
    [ownCode (seedRow t) (1,0) none,ownCode (seedRow t) (0,35) none]

def dependenceMasks := lowMasks ++ (List.finRange 18).map lineCode ++ seedMasks

/-- The two seed activation masks are supplied by the seed frame. -/
def baselineWith (seed : Fin 2 → CyclicTile) :=
  dependenceMasks ++ (List.finRange 18).map (fun i => shiftCyclicMask (center i) (rowActivation i)) ++
    (List.finRange 2).map seed

theorem baselineWith_length (seed : Fin 2 → CyclicTile) : (baselineWith seed).length ≤ 422 := by
  have hl : lowMasks.length = 368 := by decide +kernel
  simp only [baselineWith,dependenceMasks,List.length_append,List.length_map,List.length_finRange,hl]
  decide

theorem group_mem (i j : Row) : j ∈ baseFrame.group i ↔ storage j = storage i := by
  change (∃ k : Row, storage k = storage i ∧ k = j) ↔ _
  simp

set_option allowUnsafeReducibility true in
attribute [local irreducible] ownCode lineCode in
theorem dependence_iff (o : Board) :
    (∀ A ∈ dependenceMasks, boardHolds o A) ↔ baseFrame.Dependence o := by
  have hl (i j : Row) :
      boardHolds o (ownCode i 0 (some j)) ↔ ∀ x : BoardBase,
        baseFrame.owned o i (x-lowStep layout j) = baseFrame.owned o i x := by
    rw [ownCode_iff,lowVector_some]; rfl
  have hs (i : Row) (d : Plane) :
      boardHolds o (ownCode i d none) ↔ ∀ x : BoardBase,
        baseFrame.owned o i (x-(d,0)) = baseFrame.owned o i x := by
    rw [ownCode_iff,lowVector_none]
  simp only [dependenceMasks,List.mem_append,or_imp,forall_and]
  constructor
  · rintro ⟨⟨h,l⟩,s⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hj
      have hn : storage j ≠ storage i := fun he => hj ((group_mem i j).mpr he)
      apply (hl i j).mp
      exact h _ (List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp [hn],rfl⟩⟩)
    · intro i
      exact (lineCode_iff o i).mp (l _ (List.mem_map.mpr ⟨i,by simp,rfl⟩))
    · intro t
      exact (hs (seedRow t) (1,0)).mp (s _ (List.mem_flatMap.mpr ⟨t,by simp,List.mem_cons_self ..⟩))
    · intro t
      exact (hs (seedRow t) (0,35)).mp (s _ (List.mem_flatMap.mpr
        ⟨t,by simp,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))
  · intro H
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro A h
      obtain ⟨i,_,h'⟩ := List.mem_flatMap.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
      exact (hl i j).mpr (H.1 i j (fun he => (by simpa using hj : storage j ≠ storage i) ((group_mem i j).mp he)))
    · intro A h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (lineCode_iff o i).mpr (H.2.1 i)
    · intro A h
      obtain ⟨t,_,ha⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact (hs (seedRow t) (1,0)).mpr (H.2.2.1 t)
      · exact (hs (seedRow t) (0,35)).mpr (H.2.2.2 t)

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
