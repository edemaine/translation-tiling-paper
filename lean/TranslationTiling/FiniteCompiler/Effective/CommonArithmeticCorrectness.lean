import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticBoard
import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticStrip
import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticObservations
import TranslationTiling.FiniteCompiler.Effective.CommonVerticalSeedMask

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open Compiler Compiler.StripLift SharedCoordinates Packed
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def boardSeeds : CommonVerticalSeed.Rows layout where
  row := seedRow 0
  low_eq := rfl
  first_eq := rfl
  second_eq := rfl
  otherLows := otherLows (seedRow 0)
  other_mem := otherLows_mem (seedRow 0)

def seedRaw (t : Fin 2) := CommonVerticalSeed.raw (order layout) (otherLows (seedRow t)) t

def baseline := baselineWith seedRaw

theorem baseline_length : baseline.length ≤ 422 := baselineWith_length seedRaw

theorem baseline_strip : ∀ A ∈ baseline, ∀ f ∈ A, TestSupportAt 35 (fun j => radii.getD j 0) f.1 := by
  apply baselineWith_strip
  intro t f hf
  have hb := CommonVerticalSeed.raw_bounds _ _ t _ hf
  exact Or.inl ⟨hb.1.trans (by decide),hb.2.le⟩

theorem baseline_dependence (o : Board) (h : ∀ A ∈ baseline, boardHolds o A) :
    baseFrame.Dependence o :=
  (dependence_iff o).mp (fun A hA => h A (List.mem_append_left _ (List.mem_append_left _ hA)))

theorem baseline_active (o : Board) (h : ∀ A ∈ baseline, boardHolds o A) (i : Ordinary) (x : Plane) :
    ∃ j : Label i, DigitActive (fun l : SharedCoordinates.Low layout (ordinaryRow i) =>
      baseFrame.markerProjection i j (SharedCoordinates.point layout o (x,Function.update 0 (ordinaryRow i) l)).2) ⊤ := by
  apply baseFrame.exists_marker_active crt (baseline_dependence o h) i x
  have ht := h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)))
  have hc := (shifted_iff o (center i) (rowActivation i)).mp ht
  unfold boardHolds at hc
  rwa [rowActivation_eq] at hc

def seedBoard : Board := boardSeeds.model

def board (pick : Picker) := boardWithSeed seedBoard pick

private theorem seed_local (t : Fin 2) (x y : BoardBase) (h : (x.1.2 : ZMod 35) = y.1.2)
    (hu : x.2 (seedRow t) = y.2 (seedRow t)) :
    seedBoard.privateOutput x (seedRow t) = seedBoard.privateOutput y (seedRow t) := by
  change boardSeeds.model.privateOutput x boardSeeds.row = boardSeeds.model.privateOutput y boardSeeds.row
  rw [boardSeeds.model_private,boardSeeds.model_private]
  unfold CommonVerticalSeed.Rows.seedPair
  change boardSeeds.pack (CommonVerticalSeed.useful 0 x.1.2 (boardSeeds.lowEquiv 0 (x.2 (seedRow t))))
    (CommonVerticalSeed.useful 1 x.1.2 (boardSeeds.lowEquiv 0 (x.2 (seedRow t)))) = _
  rw [h,hu]
  rfl

theorem board_dependence (pick : Picker) : baseFrame.Dependence (board pick) :=
  boardWithSeed_dependence seedBoard pick seed_local

theorem board_baseline (pick : Picker) : ∀ A ∈ baseline, boardHolds (board pick) A := by
  intro A h
  simp only [baseline,baselineWith,List.mem_append,List.mem_map,List.mem_finRange,true_and] at h
  rcases h with (hd|⟨i,rfl⟩)|⟨t,rfl⟩
  · exact (dependence_iff _).mpr (board_dependence pick) _ hd
  · apply (shifted_iff _ _ _).mpr
    unfold boardHolds
    rw [rowActivation_eq]
    exact boardWithSeed_activation seedBoard pick i
  · apply boardSeeds.complete crt t _
    · intro x
      change (boardWithSeed _ _).privateOutput x (seedRow t) = _
      rw [boardWithSeed_seed]; exact boardSeeds.model_private x
    · intro x
      change (boardWithSeed _ _).high x (seedRow t) = _
      rw [boardWithSeed_seed_high]; exact boardSeeds.model_high x
    · intro x
      exact boardSeeds.model_common x

theorem board_label_active (pick : Picker) (i : Ordinary) (a : CycleLabel (ordinaryRow i))
    (x : Plane) (u : ∀ j, SharedCoordinates.Low layout j) :
    DigitActive (baseFrame.rowFunction (board pick) x u (ordinaryRow i) a) ⊤ ↔ ordinaryLabel i a = pick i (line i x) := by
  rw [baseFrame.cycle_active_ordinary crt]
  exact boardWithSeed_letters seedBoard pick i x u _

private def seedReadEquiv (t : Fin 2) :
    baseFrame.CycleObserved (seedRow t) (seedCycleLabel t) ≃+* ZMod (CommonVerticalSeed.a t) × ZMod 1 :=
  (ZMod.ringEquivCongr (congrArg Prod.fst (baseFrame.cycleModuli_seed t))).prodCongr
    (ZMod.ringEquivCongr (congrArg Prod.snd (baseFrame.cycleModuli_seed t)))

private theorem seed_read_eq (t : Fin 2) (v : Factor layout) :
    seedReadEquiv t (baseFrame.cycleRead (seedRow t) (seedCycleLabel t) v) =
        ((boardSeeds.observe t v).1,0) := by
  obtain ⟨n,_,hn⟩ := decode_bounded_surjective layout crt v
  rw [← hn,baseFrame.cycleRead_decode,boardSeeds.observe_decode]
  exact (map_natCast (seedReadEquiv t) n).trans (Prod.ext rfl (Subsingleton.elim ..))

theorem seed_active_iff (o : Board) (t : Fin 2) (x : Plane)
    (u : ∀ j, SharedCoordinates.Low layout j) :
    DigitActive (baseFrame.rowFunction o x u (seedRow t) (seedCycleLabel t)) ⊤ ↔
      DigitActive (fun l => (boardSeeds.usefulRead t
        (o.privateOutput (x,Function.update u (seedRow t) l) (seedRow t))).1) ⊤ := by
  let e := seedReadEquiv t
  have he (l : SharedCoordinates.Low layout (seedRow t)) :
      e (baseFrame.rowFunction o x u (seedRow t) (seedCycleLabel t) l) =
        ((boardSeeds.usefulRead t (o.privateOutput (x,Function.update u (seedRow t) l) (seedRow t))).1,0) :=
    seed_read_eq t _
  constructor
  · rintro ⟨p,q,h,hne⟩
    exact ⟨p,q,h,fun hp => hne (e.injective ((he p).trans ((congrArg (fun v => (v,(0 : ZMod 1))) hp).trans (he q).symm)))⟩
  · rintro ⟨p,q,h,hne⟩
    exact ⟨p,q,h,fun hp => hne (congrArg (fun v : ZMod (CommonVerticalSeed.a t) × ZMod 1 => v.1) ((he p).symm.trans ((congrArg e hp).trans (he q))))⟩

theorem board_seed_active (pick : Picker) (t : Fin 2)
    (x : Plane) (u : ∀ j, SharedCoordinates.Low layout j) :
    DigitActive (baseFrame.rowFunction (board pick) x u (seedRow t) (seedCycleLabel t)) ⊤ ↔
      CommonVerticalSeed.active t x.2 := by
  rw [seed_active_iff,← CommonVerticalSeed.useful_active]
  let e := boardSeeds.lowEquiv t
  have hp (l : SharedCoordinates.Low layout (seedRow t)) :
      (boardSeeds.usefulRead t ((board pick).privateOutput (x,Function.update u (seedRow t) l) (seedRow t))).1 =
        (CommonVerticalSeed.useful t x.2 (e l)).1 := by
    rw [board,boardWithSeed_seed]
    change (boardSeeds.usefulRead t (boardSeeds.model.privateOutput _ boardSeeds.row)).1 = _
    rw [boardSeeds.model_private,boardSeeds.seedPair_read]
    change (CommonVerticalSeed.useful t x.2 (e (Function.update u (seedRow t) l (seedRow t)))).1 = _
    rw [Function.update_self]
  constructor
  · rintro ⟨p,q,_,hn⟩
    exact ⟨e p,e q,fun he => hn ((hp p).trans (he.trans (hp q).symm))⟩
  · rintro ⟨p,q,hn⟩
    refine ⟨e.symm p,e.symm q,AddSubgroup.mem_top _,?_⟩
    intro he
    have hpair := (hp (e.symm p)).symm.trans (he.trans (hp (e.symm q)))
    exact hn (by simpa only [RingEquiv.apply_symm_apply] using hpair)

private def seedFunction (o : Board) (t : Fin 2) (y : ZMod 35) (u : SharedCoordinates.Low layout (seedRow t)) :=
  o.privateOutput (((0,y.val) : Plane),Function.update 0 (seedRow t) u) (seedRow t)

private theorem seed_factors (o : Board) (h : baseFrame.Dependence o) (t : Fin 2) (x : BoardBase) :
    o.privateOutput x (seedRow t) = seedFunction o t x.1.2 (x.2 (seedRow t)) := by
  let f (v : BoardBase) := o.privateOutput v (seedRow t)
  have howned (v w : BoardBase) :
      baseFrame.owned o (seedRow t) v = baseFrame.owned o (seedRow t) w ↔ f v = f w :=
    baseFrame.owned_eq_at (seedRow t) (seedRow t) (storage_seed t) v w
  let u := Function.update (0 : ∀ j, SharedCoordinates.Low layout j) (seedRow t) (x.2 (seedRow t))
  have hu : f x = f (x.1,u) := by
    apply (howned _ _).mp
    apply baseFrame.owned_factors h
    intro j hj
    have he := (group_mem _ _).mp hj
    rw [storage_seed] at he
    obtain rfl := eq_of_storage_seed j t he
    exact (Function.update_self ..).symm
  let A : BoardBase := ((1,0),0)
  let B : BoardBase := ((0,35),0)
  have h₁ : Function.Periodic f A := fun z => by
    have hp := (howned _ _).mp (h.2.2.1 t (z+A))
    simpa only [A,add_sub_cancel_right] using hp.symm
  have h₂ : Function.Periodic f B := fun z => by
    have hp := (howned _ _).mp (h.2.2.2 t (z+B))
    simpa only [B,add_sub_cancel_right] using hp.symm
  let y : ZMod 35 := x.1.2
  obtain ⟨d,hd⟩ := (ZMod.intCast_eq_iff 35 x.1.2 y).mp rfl
  have hdisp : (x.1,u) - x.1.1 • A - d • B = (((0,y.val) : Plane),u) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [A,B]
    · change x.1.2 - x.1.1 • (0 : ℤ) - d • (35 : ℤ) = (y.val : ℤ)
      simp only [Int.zsmul_eq_mul,mul_zero,sub_zero]; omega
    · simp [A,B]
  change f x = f (((0,y.val) : Plane),u)
  rw [← hdisp,h₂.sub_zsmul_eq,h₁.sub_zsmul_eq,hu]

theorem baseline_seed_active (o : Board) (h : ∀ A ∈ baseline, boardHolds o A) (t : Fin 2) :
    ∃ x : Plane, DigitActive (baseFrame.rowFunction o (6*x.1,6*x.2) 0 (seedRow t) (seedCycleLabel t)) ⊤ := by
  have ht : boardHolds o (seedRaw t) := h _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,by simp,rfl⟩))
  let e := boardSeeds.usefulRead t
  obtain ⟨x,hx⟩ := boardSeeds.active_somewhere crt t o (fun y l => e (seedFunction o t y l))
    (fun x => congrArg e (seed_factors o (baseline_dependence o h) t x)) ht
  obtain ⟨p,q,hpq,hne⟩ := hx
  let y : ℤ := 6*(x.2 : ZMod 35).val
  have hy : ((6*y : ℤ) : ZMod 35) = (x.2 : ZMod 35) := by
    simp only [y,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [← mul_assoc,show (6:ZMod 35)*6=1 by decide,one_mul]
  refine ⟨(0,y),(seed_active_iff o t _ 0).mpr ⟨p,q,hpq,?_⟩⟩
  dsimp only
  rw [seed_factors o (baseline_dependence o h) t,seed_factors o (baseline_dependence o h) t]
  simp only [hy,Function.update_self]
  exact hne

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
