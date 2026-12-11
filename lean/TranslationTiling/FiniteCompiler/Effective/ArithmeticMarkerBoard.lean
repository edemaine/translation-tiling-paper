import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerCRT
import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerModel

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 3000000


theorem seed_index_lt (i : Row) (hi : ¬ i.val < 18) : i.val-18 < 2 := by
  have := i.isLt
  omega

def toSeed (i : Row) (hi : ¬ i.val < 18) : Fin 2 := ⟨i.val-18,seed_index_lt i hi⟩

theorem seed_toSeed (i : Row) (hi : ¬ i.val < 18) :
    seedRow (toSeed i hi) = i := Fin.ext (by
  change 18+(i.val-18) = i.val
  omega)

set_option allowUnsafeReducibility true in
attribute [local reducible] baseFrame Frame.current Frame.anchor ordinaryRow seedRow boardSeeds

def boardPair (pick : Picker) (x : BoardBase) (i : Row) :
    ZMod (layout.firstSize i) × ZMod (layout.secondSize i) :=
  if hi : i.val < 18 then
    let j : Ordinary := ⟨i.val,hi⟩
    ((if h : owner j = j then
      (ZMod.ringEquivCongr (by
        have hh := first_owner j
        rw [h,ordinary_toOrdinary i hi] at hh
        exact hh)).symm (baseFrame.sharedSum pick j x)
      else 0),
      (ZMod.ringEquivCongr (congrArg layout.secondSize (ordinary_toOrdinary i hi)))
        (((baseFrame.valuesEquiv j).symm (baseFrame.modelValues pick j x)).2))
  else
    let t := toSeed i hi
    ((ZMod.ringEquivCongr (congrArg layout.firstSize (seed_toSeed i hi))).prodCongr
      (ZMod.ringEquivCongr (congrArg layout.secondSize (seed_toSeed i hi))))
      (boardSeeds.seedPair t x)

def boardHigh (pick : Picker) (x : BoardBase) (i : Row) : SharedCoordinates.Low layout i :=
  if hi : i.val < 18 then
    (ZMod.ringEquivCongr (congrArg layout.lowSize (ordinary_toOrdinary i hi)))
      (baseFrame.rowHigh pick ⟨i.val,hi⟩ x)
  else
    (ZMod.ringEquivCongr (congrArg layout.lowSize (seed_toSeed i hi)))
      (boardSeeds.seedHigh (toSeed i hi) x)

def board (pick : Picker) : Board :=
  ⟨fun x => ((boardSeeds.seedZ x,0),0), boardPair pick, boardHigh pick⟩

theorem sharedSum_owner (pick : Picker) (i : Ordinary) (x : BoardBase) :
    ZMod.ringEquivCongr (owner_shared i) (baseFrame.sharedSum pick (owner i) x) =
      baseFrame.sharedSum pick i x := by
  simp only [Frame.sharedSum,map_sum,owner_idempotent]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [ZMod.ringEquivCongr_ringEquivCongr_apply]
  · exact map_zero _

theorem board_first (pick : Picker) (i : Ordinary) (x : BoardBase) :
    baseFrame.sharedProjection i (SharedCoordinates.point layout (board pick) x).2 =
      baseFrame.sharedSum pick i x := by
  have hi : (ordinaryRow (owner i)).val < 18 := (owner i).isLt
  change ZMod.ringEquivCongr (baseFrame.anchor_first i) (boardPair pick x (ordinaryRow (owner i))).1 = _
  unfold boardPair
  rw [dif_pos hi]
  have ho : (⟨(ordinaryRow (owner i)).val,hi⟩ : Ordinary) = owner i := Fin.ext rfl
  simp only [ho,dite_eq_left (owner_idempotent i)]
  rw [← sharedSum_owner pick i x]
  have hf : layout.firstSize (ordinaryRow (owner i)) = shared (owner i) := by
    simpa only [owner_idempotent] using first_owner (owner i)
  change ZMod.ringEquivCongr (first_owner i)
      ((ZMod.ringEquivCongr hf).symm (baseFrame.sharedSum pick (owner i) x)) =
    ZMod.ringEquivCongr (owner_shared i) (baseFrame.sharedSum pick (owner i) x)
  rw [ZMod.ringEquivCongr_symm,ZMod.ringEquivCongr_ringEquivCongr_apply]

theorem board_second (pick : Picker) (i : Ordinary) (x : BoardBase) :
    (boardPair pick x (ordinaryRow i)).2 =
      ((baseFrame.valuesEquiv i).symm (baseFrame.modelValues pick i x)).2 := by
  unfold boardPair
  rw [dite_eq_left (show (ordinaryRow i).val < 18 from i.isLt)]
  exact ZMod.ringEquivCongr_refl_apply _

theorem board_observe (pick : Picker) (i : Ordinary) (x : BoardBase) :
    baseFrame.observe i (SharedCoordinates.point layout (board pick) x).2 =
      baseFrame.modelValues pick i x := by
  let v := (baseFrame.valuesEquiv i).symm (baseFrame.modelValues pick i x)
  have he : (baseFrame.valuesEquiv i) v = baseFrame.modelValues pick i x :=
    (baseFrame.valuesEquiv i).apply_symm_apply _
  change baseFrame.valuesEquiv i (baseFrame.pair i (SharedCoordinates.point layout (board pick) x).2) = _
  rw [← he]
  congr 1
  apply Prod.ext
  · apply (ZMod.ringEquivCongr (baseFrame.anchor_first i)).injective
    change baseFrame.sharedProjection i (SharedCoordinates.point layout (board pick) x).2 =
      ZMod.ringEquivCongr (baseFrame.anchor_first i) v.1
    obtain ⟨n,hn⟩ := baseFrame.valuesEquiv_of_pair i v
    rw [board_first,← baseFrame.modelValues_zero,← he,hn,baseFrame.valuesEquiv_diag,map_natCast,map_natCast]
  · exact board_second pick i x

theorem board_high (pick : Picker) (i : Ordinary) (x : BoardBase) :
    (board pick).high x (baseFrame.current i) = baseFrame.rowHigh pick i x := by
  change boardHigh pick x (ordinaryRow i) = _
  unfold boardHigh
  rw [dite_eq_left (show (ordinaryRow i).val < 18 from i.isLt)]
  exact ZMod.ringEquivCongr_refl_apply _

theorem board_seed (pick : Picker) (t : Fin 2) (x : BoardBase) :
    (board pick).privateOutput x (boardSeeds.row t) = boardSeeds.seedPair t x := by
  fin_cases t <;> rfl

theorem board_seed_high (pick : Picker) (t : Fin 2) (x : BoardBase) :
    (board pick).high x (boardSeeds.row t) = boardSeeds.seedHigh t x := by
  fin_cases t <;> rfl

theorem board_second_congr (pick : Picker) (i : Ordinary) {x y : BoardBase}
    (hl : line i x.1 = line i y.1)
    (hu : x.2 (ordinaryRow i) = y.2 (ordinaryRow i)) :
    (boardPair pick x (ordinaryRow i)).2 = (boardPair pick y (ordinaryRow i)).2 := by
  rw [board_second,board_second]
  apply baseFrame.valuesEquiv_second_congr
  intro j
  rw [Frame.modelValues_marker,Frame.modelValues_marker,baseFrame.contribution_eq pick i x y hl hu]

theorem sharedSum_line (pick : Picker) (i : Ordinary) {x y : BoardBase}
    (hl : line i x.1 = line i y.1) (hu : x.2 = y.2) :
    baseFrame.sharedSum pick i x = baseFrame.sharedSum pick i y := by
  unfold Frame.sharedSum
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i h
    have he := (owner_eq_iff j i).mp h
    rw [baseFrame.contribution_eq pick j x y (by simpa only [line,he] using hl)
      (congrFun hu (ordinaryRow j))]
  · rfl

open Packed in
local instance boardSeedFrame : SeedFrame := compactSeedFrame

open Packed in
theorem seed_pair_congr (t : Fin 2) {x y : BoardBase}
    (hd : SharedSeed.residue seedModel.system x.1 = SharedSeed.residue seedModel.system y.1)
    (hl : x.2 (seedRow t) = y.2 (seedRow t)) :
    boardSeeds.seedPair t x = boardSeeds.seedPair t y := by
  unfold SeedRows.seedPair
  rw [hd]
  exact congrArg (fun z => (boardSeeds.seedPairToModel t).symm
    (seedUseful modelE t (SharedSeed.residue seedModel.system y.1) (boardSeeds.seedLowToModel t z))) hl

theorem board_dependence (pick : Picker) : baseFrame.Dependence (board pick) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hj x
    let y := x - lowStep layout j
    have hp : y.1 = x.1 := sub_zero _
    have hu : y.2 i = x.2 i := by
      change x.2 i - Function.update (0 : ∀ i, SharedCoordinates.Low layout i) j 1 i = x.2 i
      rw [Function.update_of_ne (show i ≠ j from Ne.symm hj)]
      exact sub_zero _
    by_cases hi : i.val < 18
    · obtain ⟨k,rfl⟩ : ∃ k : Ordinary, ordinaryRow k = i := ⟨_,ordinary_toOrdinary i hi⟩
      change baseFrame.owned _ (ordinaryRow k) y = _
      apply Prod.ext
      · have h1 : baseFrame.ownFirst (ordinaryRow k) = 1 := by exact if_pos k.isLt
        exact (ZMod.ringEquivCongr h1).injective (Subsingleton.elim _ _)
      · exact board_second_congr pick k (congrArg (line k) hp) hu
    · obtain ⟨t,rfl⟩ : ∃ t : Fin 2, seedRow t = i := ⟨_,seed_toSeed i hi⟩
      have he : (board pick).privateOutput y (boardSeeds.row t) = (board pick).privateOutput x (boardSeeds.row t) := by
        rw [board_seed,board_seed]
        exact seed_pair_congr t (congrArg _ hp) hu
      exact congrArg
        (fun z => (ZMod.castHom (baseFrame.ownFirst_dvd (seedRow t)) (ZMod (baseFrame.ownFirst (seedRow t))) z.1,z.2)) he
  · intro i x
    let y := x - (((1,-(slope i : ℤ)) : Plane),0)
    have hl : line i y.1 = line i x.1 := by
      change x.1.2 - (-(slope i : ℤ)) + (slope i : ℤ)*(x.1.1-1) = _
      unfold line
      ring
    have hu : y.2 = x.2 := sub_zero _
    apply Prod.ext
    · apply (ZMod.ringEquivCongr (baseFrame.anchor_first i)).injective
      change baseFrame.sharedProjection i (SharedCoordinates.point layout (board pick) y).2 =
        baseFrame.sharedProjection i (SharedCoordinates.point layout (board pick) x).2
      rw [board_first,board_first]
      exact sharedSum_line pick i hl hu
    · exact board_second_congr pick i hl (congrFun hu _)
  · intro t x
    let y := x - (((35,0) : Plane),0)
    have he : (board pick).privateOutput y (boardSeeds.row t) = (board pick).privateOutput x (boardSeeds.row t) := by
      rw [board_seed,board_seed]
      apply seed_pair_congr
      · change (((x.1.1-35 : ℤ) : ZMod residueModulus),((x.1.2-0 : ℤ) : ZMod residueModulus)) =
          ((x.1.1 : ZMod residueModulus),(x.1.2 : ZMod residueModulus))
        have hr : residueModulus = 35 := by norm_num [residueModulus_value,compactSeedFrame]
        have hz : ((35 : ℤ) : ZMod residueModulus) = 0 := by rw [hr]; decide
        simp only [Int.cast_sub,Int.cast_zero,hz,sub_zero]
      · exact congrFun (sub_zero x.2) _
    exact congrArg
      (fun z => (ZMod.castHom (baseFrame.ownFirst_dvd (seedRow t)) (ZMod (baseFrame.ownFirst (seedRow t))) z.1,z.2)) he
  · intro t x
    let y := x - (((0,35) : Plane),0)
    have he : (board pick).privateOutput y (boardSeeds.row t) = (board pick).privateOutput x (boardSeeds.row t) := by
      rw [board_seed,board_seed]
      apply seed_pair_congr
      · change (((x.1.1-0 : ℤ) : ZMod residueModulus),((x.1.2-35 : ℤ) : ZMod residueModulus)) =
          ((x.1.1 : ZMod residueModulus),(x.1.2 : ZMod residueModulus))
        have hr : residueModulus = 35 := by norm_num [residueModulus_value,compactSeedFrame]
        have hz : ((35 : ℤ) : ZMod residueModulus) = 0 := by rw [hr]; decide
        simp only [Int.cast_sub,Int.cast_zero,hz,sub_zero]
      · exact congrFun (sub_zero x.2) _
    exact congrArg
      (fun z => (ZMod.castHom (baseFrame.ownFirst_dvd (seedRow t)) (ZMod (baseFrame.ownFirst (seedRow t))) z.1,z.2)) he

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
