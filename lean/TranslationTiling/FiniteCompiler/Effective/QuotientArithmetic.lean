import TranslationTiling.FiniteCompiler.Effective.QuotientMaskCodes
import TranslationTiling.FiniteCompiler.Effective.FourValueStrip
import TranslationTiling.FiniteCompiler.Effective.SlotNumericalLift

namespace TranslationTiling.FiniteCompiler.Packed

open Compiler Compiler.Effective FiniteCompiler.Effective SharedCoordinates
open scoped Classical
noncomputable section

set_option maxRecDepth 3000
set_option maxHeartbeats 400000
attribute [local irreducible] sharedInvariance compactCodes seedCodes

abbrev arithmeticRows := fourValueRows 0
abbrev arithmeticOrder := sharedOrder arithmeticRows
abbrev smallArithmeticOrder := reducedOrder arithmeticOrder

theorem arithmeticOrder_factor : arithmeticOrder = smallArithmeticOrder * discardedOrder := by
  decide +kernel

theorem arithmeticOrder_discarded : discardedOrder ∣ arithmeticOrder :=
  ⟨smallArithmeticOrder,arithmeticOrder_factor.trans (Nat.mul_comm ..)⟩

theorem smallArithmeticOrder_pos : 0 < smallArithmeticOrder := by decide +kernel

theorem smallArithmeticOrder_coprime : smallArithmeticOrder.Coprime discardedOrder := by
  decide +kernel

def arithmeticDependencePrefix : List CyclicTile :=
  let rs := arithmeticRows
  let own := fun i => sharedInvariance rs (sharedObservedA rs i) (rowB rs i)
  (List.range rs.length).flatMap (fun i =>
    ((List.range rs.length).filter (fun j => decide (j ≠ i))).map
      (fun j => own i 0 (some j))) ++
  ((List.range (rs.length - 2)).map fun i => own i (1,-((tailSlopes 0).getD i 0 : ℤ)) none) ++
  (List.range 2).flatMap (fun t =>
    [own (rs.length-2+t) (35,0) none, own (rs.length-2+t) (0,35) none])

def discardedArithmeticMask (g : Bool) : CyclicTile :=
  if g then sharedInvariance arithmeticRows 199 1 (1,0) none
  else sharedInvariance arithmeticRows 163 1 (1,-2) none

private theorem arithmeticDependence_split :
    sharedDependence arithmeticRows (tailSlopes 0) =
      arithmeticDependencePrefix ++ [discardedArithmeticMask true,discardedArithmeticMask false] := by
  rw [show discardedArithmeticMask true = sharedInvariance arithmeticRows 199 1 (1,0) none by rfl,
    show discardedArithmeticMask false = sharedInvariance arithmeticRows 163 1 (1,-2) none by rfl]
  rfl

theorem arithmeticDependencePrefix_length : arithmeticDependencePrefix.length = 402 := by
  have hfilter : ∀ i : Fin 20, ((List.range 20).filter fun j => decide (j ≠ i.val)).length = 19 := by
    decide
  have hmap : ((List.range 20).map fun i =>
      ((List.range 20).filter fun j => decide (j ≠ i)).length) = List.replicate 20 19 := by
    calc
      _ = (List.range 20).map (fun _ => (19 : ℕ)) := by
        apply List.map_congr_left
        intro i hi
        exact hfilter ⟨i,List.mem_range.mp hi⟩
      _ = _ := by simp only [List.map_const',List.length_range]
  simp only [arithmeticDependencePrefix,fourValueRows_length,Nat.mul_zero,add_zero,
    List.length_append,List.length_flatMap,List.length_map,List.length_range,hmap,
    List.sum_replicate,List.map_const',Nat.nsmul_eq_mul]
  decide

private def compactArithmeticMasks : List CyclicTile :=
  (List.range 18).map fun i => shiftCyclicMask (compactCenter i)
    (compactCodes (sharedEnvironment arithmeticRows i) ((tailSlopes 0).getD i 0))

def keptArithmeticSuffix : List CyclicTile := compactArithmeticMasks ++ seedActivationMasks 0

theorem arithmeticBaseline_split :
    arithmeticBaseline =
      arithmeticDependencePrefix ++
        discardedArithmeticMask true :: discardedArithmeticMask false :: keptArithmeticSuffix := by
  have hz (F : CyclicTile) : shiftCyclicMask 0 F = F := by
    simp only [shiftCyclicMask,add_zero,Prod.eta,List.map_id_fun',id_eq]
  have he : arithmeticBaseline =
      sharedDependence arithmeticRows (tailSlopes 0) ++ keptArithmeticSuffix := by
    unfold arithmeticBaseline arithmeticMaskRecords keptArithmeticSuffix compactArithmeticMasks
    simp only [List.map_append,List.map_map,Function.comp_def,hz,List.map_id_fun',id_eq,List.append_assoc]
  rw [he,arithmeticDependence_split,List.append_assoc]
  rfl

private theorem arithmetic_lows_dvd :
    ∀ r ∈ guardedModuli arithmeticRows, r ∣ smallArithmeticOrder := by
  decide +kernel

private theorem arithmetic_other_dvd :
    ∀ i : Fin 20, ∀ r ∈ guardedOther arithmeticRows i.val, r ∣ smallArithmeticOrder := by
  decide +kernel

private theorem arithmetic_row_dvd :
    ∀ i : Fin 20, rowR arithmeticRows i.val ^ 2 ∣ smallArithmeticOrder ∧
      rowA arithmeticRows i.val ∣ smallArithmeticOrder ∧ rowB arithmeticRows i.val ∣ smallArithmeticOrder := by
  decide +kernel

private theorem arithmetic_invariance_full {i : ℕ} (hi : i < 20) (x : Plane) (g : Option ℕ) :
    FullFibres (reducedOrder_dvd arithmeticOrder arithmeticOrder_discarded)
      (sharedInvariance arithmeticRows (sharedObservedA arithmeticRows i) (rowB arithmeticRows i) x g) := by
  letI : NeZero arithmeticOrder := ⟨(show 0 < arithmeticOrder from arithmeticOrder_factor.symm ▸ Nat.mul_pos smallArithmeticOrder_pos discardedOrder_pos).ne'⟩
  letI : NeZero smallArithmeticOrder := ⟨smallArithmeticOrder_pos.ne'⟩
  obtain ⟨hR,hA,hB⟩ := arithmetic_row_dvd ⟨i,hi⟩
  have ha : sharedObservedA arithmeticRows i = rowA arithmeticRows i := by
    unfold sharedObservedA
    rw [fourValueRows_length]
    simp
  rw [ha,sharedInvariance]
  apply fullFibres_invarianceCodes _ arithmetic_lows_dvd hA hB
  rintro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
  have hj' : j < 20 := by simpa only [List.mem_range,fourValueRows_length,Nat.mul_zero,add_zero] using hj
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (arithmetic_row_dvd ⟨j,hj'⟩).1

theorem keptArithmetic_full :
    ∀ F ∈ arithmeticDependencePrefix ++ keptArithmeticSuffix,
      FullFibres (reducedOrder_dvd arithmeticOrder arithmeticOrder_discarded) F := by
  letI : NeZero arithmeticOrder := ⟨(show 0 < arithmeticOrder from arithmeticOrder_factor.symm ▸ Nat.mul_pos smallArithmeticOrder_pos discardedOrder_pos).ne'⟩
  letI : NeZero smallArithmeticOrder := ⟨smallArithmeticOrder_pos.ne'⟩
  intro F hF
  rcases List.mem_append.mp hF with hF|hF
  · simp only [arithmeticDependencePrefix,List.mem_append,List.mem_flatMap,List.mem_map,
      List.mem_range,fourValueRows_length,Nat.mul_zero,add_zero] at hF
    rcases hF with (⟨i,hi,j,_,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨t,ht,hF⟩
    · exact arithmetic_invariance_full hi _ _
    · exact arithmetic_invariance_full (by omega) _ _
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hF
      rcases hF with rfl | rfl <;> exact arithmetic_invariance_full (by omega) _ _
  · rcases List.mem_append.mp hF with hF|hF
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hF
      have h : i<20 := (List.mem_range.mp hi).trans (by decide)
      obtain ⟨hr,ha,hb⟩ := arithmetic_row_dvd ⟨i,h⟩
      apply fullFibres_shift _
      unfold compactCodes
      apply fullFibres_flatMap
      intro j _
      unfold compactBatch
      dsimp only
      refine fullFibres_activationBatchCodes _ rfl ?_ ?_ ?_ ?_ ?_
      · exact hr
      · exact ha
      · exact hb
      · exact arithmetic_other_dvd ⟨i,h⟩
      · change 1225 ∣ smallArithmeticOrder
        decide +kernel
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hF
      have h : arithmeticRows.length-2+t < 20 := by
        simp only [fourValueRows_length,Nat.mul_zero,add_zero]
        exact Nat.add_lt_add_left (List.mem_range.mp ht) 18
      obtain ⟨hr,ha,hb⟩ := arithmetic_row_dvd ⟨_,h⟩
      unfold seedCodes
      apply fullFibres_flatMap
      intro j _
      unfold seedBatchCodes
      dsimp only
      refine fullFibres_activationBatchCodes _ rfl ?_ ?_ ?_ ?_ ?_
      · exact hr
      · exact ha
      · exact hb
      · exact arithmetic_other_dvd ⟨_,h⟩
      · change 1225 ∣ smallArithmeticOrder
        decide +kernel

theorem fullFibres_arithmeticLiftWith {N M A B : ℕ} [NeZero N] [NeZero M] [NeZero A] [NeZero B]
    (h : M ∣ N) (hBA : B ∣ A)
    (hm : B ∣ M) {lows : List ℕ} (hlows : ∀ r ∈ lows, r ∣ M)
    {F : CyclicTile} (hF : FullFibres hBA F) :
    FullFibres h (SlotParameters.numericalArithmeticLift N A lows F) := by
  have mem (x : Plane) {n : ℕ} (hn : n < N) :
      (x,n) ∈ SlotParameters.numericalArithmeticLift N A lows F ↔
        cyclicPoint A (x,n) ∈ cyclicTileSet A F ∧ KernelTest lows n := by
    rw [mem_cyclicTileSet_at]
    simp only [SlotParameters.numericalArithmeticLift,List.mem_flatMap,List.mem_map,List.mem_filter,
      List.mem_range,decide_eq_true_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨p,hp,r,⟨_,he,hk⟩,rfl,rfl⟩
      exact ⟨⟨p,hp,rfl,he.symm⟩,hk⟩
    · rintro ⟨⟨p,hp,hx,he⟩,hk⟩
      exact ⟨p,hp,n,⟨hn,he.symm,hk⟩,hx,rfl⟩
  apply fullFibres_congr h
  · rintro ⟨x,n⟩ hu
    obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hu
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    have he' : j = n := congrArg Prod.snd he
    exact he' ▸ List.mem_range.mp (List.mem_filter.mp hj).1
  · intro x a b ha hb he
    rw [mem x ha,mem x hb,hF,hF,quotientMap_point,quotientMap_point]
    refine and_congr ?_ (kernelTest_congr hlows he)
    have hab : (a : ZMod B) = b := (ZMod.val_injective _)
      (by simpa only [ZMod.val_natCast] using eq_mod_of_eq_mod hm he)
    change (x,(a : ZMod B)) ∈ _ ↔ (x,(b : ZMod B)) ∈ _
    rw [hab]

theorem fullFibres_arithmeticLift {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N)
    (hm : smallArithmeticOrder ∣ M) {lows : List ℕ} (hlows : ∀ r ∈ lows, r ∣ M)
    {F : CyclicTile} (hF : FullFibres (reducedOrder_dvd arithmeticOrder arithmeticOrder_discarded) F) :
    FullFibres h (SlotParameters.numericalArithmeticLift N arithmeticOrder lows F) := by
  letI : NeZero arithmeticOrder := ⟨(show 0 < arithmeticOrder from
    arithmeticOrder_factor.symm ▸ Nat.mul_pos smallArithmeticOrder_pos discardedOrder_pos).ne'⟩
  letI : NeZero smallArithmeticOrder := ⟨smallArithmeticOrder_pos.ne'⟩
  exact fullFibres_arithmeticLiftWith h _ hm hlows hF

end
end TranslationTiling.FiniteCompiler.Packed
