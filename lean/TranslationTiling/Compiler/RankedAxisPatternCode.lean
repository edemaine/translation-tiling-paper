import TranslationTiling.Compiler.RankedAxisDeckCode
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalRoles
import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardedDeck
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalActivationProof

namespace TranslationTiling.Compiler.Size

open FiniteCompiler FiniteCompiler.Effective FiniteCompiler.Packed
open FiniteCompiler.Packed.RankedAxisParameters FiniteCompiler.SharedCoordinates Compiler.Effective
open PairSmall GuardedCompiler RankedAxis
open scoped Classical
noncomputable section
local instance rankedAxisPatternCodeFrame : SeedFrame := compactSeedFrame

variable {k m w : ℕ} {T : LeanWang.TileSet} (C : Code T ((radix m w)^k))
local instance rankedAxisPatternCodeDecEq : DecidableEq (SharedCoordinates.Ambient (parameters k m).layout) :=
  fun a b => Classical.propDecidable (a = b)
attribute [local irreducible] RankedAxisParameters.parameters RankedAxis.radix RankedAxis.numericalWord
local instance rankedAxisPatternCodeAlphabet {D : ℕ} {U : LeanWang.TileSet} (C : Code U D) :
    AlphabetFamily (system C) := GuardedCompiler.alphabet C
variable (p : PartialTest (system C))

private def arithPart (i : Fin 18) : Option (PatternSupport C p) :=
  if h : arithmeticColumn i ∈ p.columns then some (.inl ⟨i,h⟩) else none

private def wangPart (g : WPart C p) (d : Fin k) (i : Fin m) : Option (PatternSupport C p) :=
  if h : ((patternWord C p g d).val i).val ≠ 0 then some (.inr ⟨g,d,i,h⟩) else none

private def wangSupport (g : Bool) : List (PatternSupport C p) :=
  if h : wangColumn g ∈ p.columns then
    (List.finRange k).flatMap fun d => (List.finRange m).filterMap (wangPart C p ⟨g,h⟩ d)
  else []

def orderedSupport : List (PatternSupport C p) :=
  (List.finRange 18).filterMap (arithPart C p) ++ [false,true].flatMap (wangSupport C p)

private theorem arithPart_some (i : Fin 18) (r : PatternSupport C p) :
    r ∈ arithPart C p i ↔ ∃ h, r = .inl ⟨i,h⟩ := by
  unfold arithPart
  by_cases h : arithmeticColumn i ∈ p.columns
  · simp [h,eq_comm]
  · simp [h]

private theorem wangPart_some (g : WPart C p) (d : Fin k) (i : Fin m) (r : PatternSupport C p) :
    r ∈ wangPart C p g d i ↔ ∃ h, r = .inr ⟨g,d,i,h⟩ := by
  unfold wangPart
  by_cases h : ((patternWord C p g d).val i).val ≠ 0
  · rw [dif_pos h,Option.mem_some]
    exact ⟨fun he => ⟨h,he.symm⟩,fun ⟨_,he⟩ => he.symm⟩
  · rw [dif_neg h]
    exact ⟨fun hm => (Option.not_mem_none _ hm).elim,fun ⟨h',_⟩ => (h h').elim⟩

private theorem wangSupport_mem (g : Bool) (r : PatternSupport C p) :
    r ∈ wangSupport C p g ↔ ∃ (hg : wangColumn g ∈ p.columns)
      (d : Fin k) (i : Fin m) (h : ((patternWord C p ⟨g,hg⟩ d).val i).val ≠ 0), r = .inr ⟨⟨g,hg⟩,d,i,h⟩ := by
  unfold wangSupport
  by_cases h : wangColumn g ∈ p.columns
  · rw [dif_pos h]
    simp only [List.mem_flatMap,List.mem_filterMap,List.mem_finRange,true_and]
    constructor
    · rintro ⟨d,i,he⟩
      obtain ⟨hq,hr⟩ := (wangPart_some C p ⟨g,h⟩ d i r).mp he
      exact ⟨h,d,i,hq,hr⟩
    · rintro ⟨hg,d,i,hq,hr⟩
      exact ⟨d,i,(wangPart_some C p ⟨g,h⟩ d i r).mpr ⟨hq,hr⟩⟩
  · rw [dif_neg h]
    exact ⟨fun he => (List.not_mem_nil he).elim,fun ⟨hg,_,_,_,_⟩ => (h hg).elim⟩

theorem orderedSupport_mem (r : PatternSupport C p) : r ∈ orderedSupport C p := by
  rcases r with ⟨i,h⟩ | ⟨⟨g,hg⟩,d,i,hi⟩
  · exact List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨i,List.mem_finRange _,(arithPart_some C p _ _).mpr ⟨h,rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨g,by cases g <;> decide,(wangSupport_mem C p _ _).mpr ⟨hg,d,i,hi,rfl⟩⟩)

theorem orderedSupport_nodup : (orderedSupport C p).Nodup := by
  apply List.nodup_append'.mpr
  refine ⟨?_,?_,?_⟩
  · apply (List.nodup_finRange 18).filterMap
    intro i j r hi hj
    obtain ⟨_,rfl⟩ := (arithPart_some C p _ _).mp hi
    obtain ⟨_,h⟩ := (arithPart_some C p _ _).mp hj
    exact congrArg Subtype.val (Sum.inl.inj h)
  · apply List.nodup_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro g _
      unfold wangSupport
      split
      · rename_i hg
        apply List.nodup_flatMap.mpr
        refine ⟨?_,?_⟩
        · intro d _
          apply (List.nodup_finRange m).filterMap
          intro i j r hi hj
          obtain ⟨_,rfl⟩ := (wangPart_some C p _ _ _ _).mp hi
          obtain ⟨_,h⟩ := (wangPart_some C p _ _ _ _).mp hj
          cases h
          rfl
        · apply (List.nodup_finRange k).imp
          intro a b hne
          apply List.disjoint_left.mpr
          intro x hx hy
          obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hx
          obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hy
          obtain ⟨_,rfl⟩ := (wangPart_some C p _ _ _ _).mp hi
          obtain ⟨_,he⟩ := (wangPart_some C p _ _ _ _).mp hj
          cases he
          exact hne rfl
      · simp
    · apply (show ([false,true] : List Bool).Nodup by decide).imp
      intro a b hne
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨_,_,_,_,rfl⟩ := (wangSupport_mem C p _ _).mp hx
      obtain ⟨_,_,_,_,he⟩ := (wangSupport_mem C p _ _).mp hy
      cases he
      exact hne rfl
  · apply List.disjoint_left.mpr
    intro r hr hs
    obtain ⟨i,_,h⟩ := List.mem_filterMap.mp hr
    obtain ⟨_,rfl⟩ := (arithPart_some C p _ _).mp h
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hs
    obtain ⟨_,_,_,_,he⟩ := (wangSupport_mem C p _ _).mp hg
    cases he

def patternIndex : Fin (orderedSupport C p).length ≃ PatternSupport C p :=
  Equiv.ofBijective (orderedSupport C p).get
    ⟨(List.nodup_iff_injective_get.mp (orderedSupport_nodup C p)),
      fun x => List.mem_iff_get.mp (orderedSupport_mem C p x)⟩

def bitVariant (v : ℕ) (i : WangSlot k m) : Bool :=
  decide (v/2^(SlotParameters.wangCode k m i.1 i.2.1 i.2.2)%2 = 1)

private theorem wang_read_eq (v : ℕ) (g : WPart C p) (d : Fin k) (i : Fin m) :
    (let a := (p.label ⟨wangColumn g.val,g.property⟩).val
     let row := SlotParameters.wangCode k m g.val d i
     let state := numericalWord m w (a/(radix m w)^d.val%radix m w) i
     wangReadCodes k m row state (decide (v/2^row%2 = 1))) =
      ((wangPart C p g d i).map (roleCode ∘ patternRole C p (bitVariant v))).toList := by
  let a : Fin ((radix m w)^k) := ⟨(p.label ⟨wangColumn g.val,g.property⟩).val,by
    have har (g : Bool) : PairSmall.arity ((radix m w)^k) (wangColumn g) = (radix m w)^k := by
      cases g <;> rfl
    have h := (p.label ⟨wangColumn g.val,g.property⟩).isLt
    exact h.trans_le (har g.val).le⟩
  have hword : ((patternWord C p g d).val i).val =
      numericalWord m w (a.val/(radix m w)^d.val%radix m w) i := codeWord_value k m w a d i
  dsimp only
  change wangReadCodes k m (SlotParameters.wangCode k m g.val d i)
    (numericalWord m w (a.val/(radix m w)^d.val%radix m w) i)
    (bitVariant v (g.val,d,i)) = _
  rw [← hword,wangReadCodes_eq (g.val,d,i)]
  by_cases h : ((patternWord C p g d).val i).val = 0
  · simp [wangPart,h]
  · simp [wangPart,h,patternRole,roleCode]

private theorem arith_read_eq (i : Fin 18) (v : ℕ) :
    ((testMask C p).getD i.val none).map (arithmeticReadCode i) =
      (arithPart C p i).map (roleCode ∘ patternRole C p (bitVariant v)) := by
  rw [show i.val = (arithmeticColumn i).val from rfl,testMask_get]
  unfold arithPart
  split <;> rfl

theorem rankedReadCodes_eq (v : ℕ) :
    rankedReadCodes k m w (testMask C p) v =
      (orderedSupport C p).map (roleCode ∘ patternRole C p (bitVariant v)) := by
  unfold rankedReadCodes orderedSupport
  rw [List.map_append]
  congr 1
  · unfold AxisParameters.indexedLabels
    rw [range_eq_finRange_values,List.filterMap_map,List.map_filterMap,List.map_filterMap]
    apply filterMap_eq_of_mem
    intro i _
    simp only [Function.comp_apply,Option.map_map]
    exact arith_read_eq C p i v
  · rw [List.map_flatMap]
    apply flatMap_eq_of_mem
    intro g _
    rw [show (if g then 18 else 19) = (wangColumn g).val by cases g <;> rfl,testMask_get]
    unfold wangSupport
    by_cases h : wangColumn g ∈ p.columns
    · rw [dif_pos h,dif_pos h]
      dsimp only
      rw [range_eq_finRange_values k,List.flatMap_map,List.map_flatMap]
      apply flatMap_eq_of_mem
      intro d _
      rw [range_eq_finRange_values m,List.flatMap_map,List.map_filterMap]
      rw [filterMap_eq_flatMap_option]
      apply flatMap_eq_of_mem
      intro i _
      simpa only [Function.comp_def] using wang_read_eq C p v ⟨g,h⟩ d i
    · rw [dif_neg h,dif_neg h]
      rfl

theorem bitVariant_all (v : WangSlot k m → Bool) :
    ∃ j < 2^(2*k*m), bitVariant j = v := by
  let f : Fin (2*k*m) → Fin 2 := finTwoEquiv.symm ∘ v ∘ (AxisParameters.axisSlotRank k m).symm
  let j : Fin (2^(2*k*m)) := finFunctionFinEquiv f
  have h (i : Fin (2*k*m)) : (f i).val = j.val/2^i.val%2 := by
    have he := finFunctionFinEquiv.symm_apply_apply f
    exact congrArg (fun x : Fin (2*k*m) → Fin 2 => (x i).val) he |>.symm
  refine ⟨j.val,j.isLt,funext fun r => ?_⟩
  have hx := h (AxisParameters.axisSlotRank k m r)
  rw [AxisParameters.axisSlotRank_val] at hx
  rw [bitVariant,←hx]
  change decide ((finTwoEquiv.symm (v ((AxisParameters.axisSlotRank k m).symm
    (AxisParameters.axisSlotRank k m r)))).val = 1) = v r
  rw [Equiv.symm_apply_apply]
  cases v r <;> rfl

theorem rankedPatternMask_of_support (hp : Nonempty (PatternSupport C p)) (v : ℕ) :
    ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p),
      (numericalGuard k m (rankedReadCodes k m w (testMask C p) v)).toFinset.image
        (decodePoint (parameters k m).layout) =
        (parameters k m).guardMask ((parameters k m).blocksOfRoles
          (patternRole C p (bitVariant v) ∘ e)) := by
  let t := (orderedSupport C p).length
  have ht : 0 < t := List.length_pos_iff.mpr fun hz =>
    let ⟨r⟩ := hp
    List.not_mem_nil (hz ▸ orderedSupport_mem C p r)
  letI : NeZero t := ⟨ht.ne'⟩
  let e := (ZMod.finEquiv t).symm.toEquiv.trans (patternIndex C p)
  refine ⟨t,inferInstance,e,?_⟩
  let R := patternRole C p (bitVariant v) ∘ e
  have he : rankedReadCodes k m w (testMask C p) v = roleCycleCodes R := by
    rw [rankedReadCodes_eq C p]
    apply List.ext_getElem
    · simp [roleCycleCodes,t]
    · intro i hi hj
      have hlt : i < t := by simpa only [List.length_map] using hi
      have hfin' {q : ℕ} [NeZero q] (j : Fin q) :
          (ZMod.finEquiv q).symm (j.val : ZMod q) = j := by
        cases q with
        | zero => exact Fin.elim0 j
        | succ q =>
          apply Fin.ext
          change (j.val : ZMod (q+1)).val = j.val
          rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
      have hfin : (ZMod.finEquiv t).symm.toEquiv (i : ZMod t) = ⟨i,hlt⟩ :=
        hfin' ⟨i,hlt⟩
      simp only [List.getElem_map,roleCycleCodes,List.getElem_ofFn,Function.comp_apply,R,e,
        Equiv.trans_apply,hfin,patternIndex]
      rfl
  rw [he]
  exact numericalGuard_correct _ _ (roleMoves_match R ((patternRole_injective C p _).comp e.injective))


theorem rankedPatternMask_correct (hp : p ∈ patterns C) (v : ℕ) :
    ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p),
      (numericalGuard k m (rankedReadCodes k m w (testMask C p) v)).toFinset.image
        (decodePoint (parameters k m).layout) =
        (parameters k m).guardMask ((parameters k m).blocksOfRoles
          (patternRole C p (bitVariant v) ∘ e)) :=
  rankedPatternMask_of_support C p (support_nonempty C p hp) v


private theorem arithmetic_masks_tail (p : RawMask) (hp : p ∈ arithmeticMasks) :
    p.getD 18 none = none ∧ p.getD 19 none = none := by
  simp only [arithmeticMasks,List.mem_append,List.mem_map] at hp
  rcases hp with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩ <;> constructor <;> rfl

private theorem arithmetic_read_variant (p : RawMask) (hp : p ∈ arithmeticMasks) (v : ℕ) :
    rankedReadCodes k m w p v = rankedReadCodes k m w p 0 := by
  obtain ⟨h₁,h₂⟩ := arithmetic_masks_tail p hp
  unfold rankedReadCodes
  simp only [List.flatMap_cons,List.flatMap_nil,ite_true,Bool.false_eq_true,ite_false,h₁,h₂]


theorem rankedGuardCodesFor_of_pattern (queries : List RawMask)
    (hraw : testMask C p ∈ arithmeticMasks ++ queries)
    (hp : Nonempty (PatternSupport C p)) (v : WangSlot k m → Bool) :
    ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p),
      ∃ G ∈ rankedGuardCodesFor queries k m w,
        G.toFinset.image (decodePoint (parameters k m).layout) =
          (parameters k m).guardMask ((parameters k m).blocksOfRoles (patternRole C p v ∘ e)) := by
  obtain ⟨j,hj,rfl⟩ := bitVariant_all v
  obtain ⟨t,inst,e,h⟩ := rankedPatternMask_of_support C p hp j
  refine ⟨t,inst,e,numericalGuard k m (rankedReadCodes k m w (testMask C p) j),?_,h⟩
  rcases List.mem_append.mp hraw with ha | hq
  · rw [arithmetic_read_variant _ ha j]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ha,rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,hq,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩)

theorem rankedGuardCodesFor_sound (queries : List RawMask)
    (tests : List (PartialTest (system C)))
    (hraw : ∀ raw ∈ arithmeticMasks ++ queries, ∃ p ∈ tests, testMask C p = raw)
    (hpos : ∀ p ∈ tests, Nonempty (PatternSupport C p))
    (G : CyclicTile) (hG : G ∈ rankedGuardCodesFor queries k m w) :
    ∃ (p : PartialTest (system C)) (_ : p ∈ tests) (v : WangSlot k m → Bool)
      (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p),
        G.toFinset.image (decodePoint (parameters k m).layout) =
          (parameters k m).guardMask ((parameters k m).blocksOfRoles
            (patternRole C p v ∘ e)) := by
  have hex : ∃ raw ∈ arithmeticMasks ++ queries, ∃ j,
      G = numericalGuard k m (rankedReadCodes k m w raw j) := by
    unfold rankedGuardCodesFor at hG
    rcases List.mem_append.mp hG with h | h
    · obtain ⟨raw,hm,rfl⟩ := List.mem_map.mp h
      exact ⟨raw,List.mem_append_left _ hm,0,rfl⟩
    · obtain ⟨raw,hm,h⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact ⟨raw,List.mem_append_right _ hm,j,rfl⟩
  obtain ⟨raw,hm,j,rfl⟩ := hex
  obtain ⟨p,hp,rfl⟩ := hraw raw hm
  obtain ⟨t,inst,e,h⟩ := rankedPatternMask_of_support C p (hpos p hp) j
  exact ⟨p,hp,bitVariant j,t,inst,e,h⟩

theorem rankedGuardCodes_of_pattern {T : LeanWang.TileSet}
    (hn : 0 < T.length) (hc : T.length ≤ (radix m w)^k)
    (p : PartialTest (system (Packed.code T _ hn hc)))
    (hp : p ∈ patterns (Packed.code T _ hn hc)) (v : WangSlot k m → Bool) :
    ∃ (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport (Packed.code T _ hn hc) p),
      ∃ G ∈ rankedGuardCodes T k m w, G.toFinset.image (decodePoint (parameters k m).layout) =
        (parameters k m).guardMask ((parameters k m).blocksOfRoles (patternRole (Packed.code T _ hn hc) p v ∘ e)) := by
  let C := Packed.code T ((radix m w)^k) hn hc
  let raw := testMask C p
  have hraw : raw ∈ rawGuardedMasks T ((radix m w)^k) :=
    (rawMask_membership hn hc raw).mpr ⟨p,hp,rfl⟩
  obtain ⟨j,hj,rfl⟩ := bitVariant_all v
  obtain ⟨t,inst,e,h⟩ := rankedPatternMask_correct C p hp j
  refine ⟨t,inst,e,numericalGuard k m (rankedReadCodes k m w raw j),?_,h⟩
  unfold rankedGuardCodes
  by_cases hr : raw ∈ arithmeticMasks
  · rw [arithmetic_read_variant raw hr j]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨raw,hr,rfl⟩)
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨raw,?_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    unfold rawGuardedMasks at hraw ⊢
    rw [List.drop_left]
    exact (List.mem_append.mp hraw).resolve_left hr

theorem rankedGuardCodes_sound {T : LeanWang.TileSet}
    (hn : 0 < T.length) (hc : T.length ≤ (radix m w)^k)
    (G : CyclicTile) (hG : G ∈ rankedGuardCodes T k m w) :
    let C := Packed.code T ((radix m w)^k) hn hc
    ∃ (p : PartialTest (system C)) (_ : p ∈ patterns C) (v : WangSlot k m → Bool)
      (t : ℕ) (_ : NeZero t) (e : ZMod t ≃ PatternSupport C p),
        G.toFinset.image (decodePoint (parameters k m).layout) =
          (parameters k m).guardMask ((parameters k m).blocksOfRoles (patternRole C p v ∘ e)) := by
  let C := Packed.code T ((radix m w)^k) hn hc
  have hex : ∃ raw ∈ rawGuardedMasks T ((radix m w)^k), ∃ j,
      G = numericalGuard k m (rankedReadCodes k m w raw j) := by
    unfold rankedGuardCodes at hG
    rcases List.mem_append.mp hG with h | h
    · obtain ⟨raw,hm,rfl⟩ := List.mem_map.mp h
      exact ⟨raw,List.mem_append_left _ hm,0,rfl⟩
    · obtain ⟨raw,hm,h⟩ := List.mem_flatMap.mp h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact ⟨raw,List.mem_of_mem_drop hm,j,rfl⟩
  obtain ⟨raw,hm,j,rfl⟩ := hex
  obtain ⟨p,hp,rfl⟩ := (rawMask_membership hn hc raw).mp hm
  obtain ⟨t,inst,e,h⟩ := rankedPatternMask_correct C p hp j
  exact ⟨p,hp,bitVariant j,t,inst,e,h⟩


end
end TranslationTiling.Compiler.Size
