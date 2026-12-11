import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerBoard
import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerStrip
import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerCycle

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Compiler Packed SharedCoordinates
open scoped Classical
noncomputable section

set_option maxHeartbeats 3500000
set_option allowUnsafeReducibility true
attribute [local reducible] baseFrame Frame.current boardSeeds ordinaryRow seedRow
local instance : SeedFrame := compactSeedFrame
attribute [local instance] ColumnRefinement.family

theorem baseline_dependence (o : Board) (h : ∀ A ∈ baseline, boardHolds o A) :
    baseFrame.Dependence o :=
  (dependence_iff o).mp (fun A hA => h A (List.mem_append_left _
    (List.mem_append_left _ hA)))

theorem baseline_active (o : Board) (h : ∀ A ∈ baseline, boardHolds o A)
    (i : Ordinary) (x : Plane) :
    ∃ j : Label i, DigitActive
      (fun l : SharedCoordinates.Low layout (ordinaryRow i) => baseFrame.markerProjection i j
        (SharedCoordinates.point layout o (x,Function.update 0 (ordinaryRow i) l)).2) ⊤ := by
  apply baseFrame.exists_marker_active crt (baseline_dependence o h) i x
  have ht := h _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i,by simp,rfl⟩)))
  have hc := (shifted_iff o (center i) (rowActivation i)).mp ht
  unfold boardHolds at hc
  rwa [rowActivation_eq] at hc

theorem seed_ownFirst (t : Fin 2) :
    baseFrame.ownFirst (seedRow t) = layout.firstSize (seedRow t) := by
  have ht : ¬ (seedRow t).val < 18 := by change ¬ 18+t.val < 18; omega
  simp [Frame.ownFirst,ht]

theorem seed_owned (o : Board) (t : Fin 2) (x : BoardBase) :
    (ZMod.ringEquivCongr (seed_ownFirst t)) (baseFrame.owned o (seedRow t) x).1 =
      (o.privateOutput x (seedRow t)).1 := by
  let z := (o.privateOutput x (seedRow t)).1
  haveI : NeZero (layout.firstSize (seedRow t)) := ⟨(first_pos _).ne'⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (n : ZMod (layout.firstSize (seedRow t))) = z :=
    ⟨z.val,ZMod.natCast_zmod_val z⟩
  let e := ZMod.castHom (baseFrame.ownFirst_dvd (seedRow t)) (ZMod (baseFrame.ownFirst (seedRow t)))
  let r := ZMod.ringEquivCongr (seed_ownFirst t)
  have h₁ : e (n : ZMod (layout.firstSize (baseFrame.row (seedRow t)))) = n := map_natCast e n
  have h₂ : r (n : ZMod (baseFrame.ownFirst (seedRow t))) = n := map_natCast r n
  calc
    _ = r (e z) := rfl
    _ = r (e (n : ZMod (layout.firstSize (baseFrame.row (seedRow t))))) :=
      congrArg (fun v : ZMod (layout.firstSize (baseFrame.row (seedRow t))) => r (e v)) hn.symm
    _ = _ := (congrArg r h₁).trans (h₂.trans hn)

private theorem seed_owned_congr (o : Board) (t : Fin 2) {x y : BoardBase}
    (h : baseFrame.owned o (seedRow t) x = baseFrame.owned o (seedRow t) y) :
    o.privateOutput x (seedRow t) = o.privateOutput y (seedRow t) := by
  apply Prod.ext
  · rw [← seed_owned o t x,← seed_owned o t y,h]
  · exact congrArg (fun p : ZMod (baseFrame.ownFirst (seedRow t)) ×
      ZMod (layout.secondSize (seedRow t)) => p.2) h

private def residueRep (s : ModelResidue) : Plane := (s.1.val,s.2.val)

theorem seed_residue_factors (o : Board) (h : baseFrame.Dependence o) (t : Fin 2)
    (x : BoardBase) :
    o.privateOutput x (seedRow t) =
      o.privateOutput (residueRep (SharedSeed.residue seedModel.system x.1),
        Function.update 0 (seedRow t) (x.2 (seedRow t))) (seedRow t) := by
  let f (z : BoardBase) := o.privateOutput z (seedRow t)
  let u := Function.update (0 : ∀ i, SharedCoordinates.Low layout i) (seedRow t) (x.2 (seedRow t))
  let A : BoardBase := ((35,0),0)
  let B : BoardBase := ((0,35),0)
  have h₁ : Function.Periodic f A := by
    intro z
    have hp := (seed_owned_congr o t (h.2.2.1 t (z+A))).symm
    simpa [A,f] using hp
  have h₂ : Function.Periodic f B := by
    intro z
    have hp := (seed_owned_congr o t (h.2.2.2 t (z+B))).symm
    simpa [B,f] using hp
  have hr : residueModulus = 35 := by norm_num [residueModulus_value,compactSeedFrame]
  let s := SharedSeed.residue seedModel.system x.1
  have hsa : ((x.1.1 : ℤ) : ZMod residueModulus) = (s.1.val : ℤ) := by
    change s.1 = ((s.1.val : ℤ) : ZMod residueModulus)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hsb : ((x.1.2 : ℤ) : ZMod residueModulus) = (s.2.val : ℤ) := by
    change s.2 = ((s.2.val : ℤ) : ZMod residueModulus)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨a,ha⟩ := (ZMod.intCast_eq_iff residueModulus x.1.1 (s.1.val : ℤ)).mp hsa
  obtain ⟨b,hb⟩ := (ZMod.intCast_eq_iff residueModulus x.1.2 (s.2.val : ℤ)).mp hsb
  have ha' : x.1.1 = (s.1.val : ℤ) + (35 : ℤ)*a := by
    have he : (residueModulus : ℤ) = 35 := congrArg Int.ofNat hr
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,he] using ha
  have hb' : x.1.2 = (s.2.val : ℤ) + (35 : ℤ)*b := by
    have he : (residueModulus : ℤ) = 35 := congrArg Int.ofNat hr
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,he] using hb
  have he : (x.1,u) - a • A - b • B = (residueRep s,u) := by
    apply Prod.ext
    · apply Prod.ext
      · change x.1.1 - a • (35 : ℤ) - b • (0 : ℤ) = (s.1.val : ℤ)
        simp only [Int.zsmul_eq_mul,mul_zero,sub_zero]
        rw [ha']
        ring
      · change x.1.2 - a • (0 : ℤ) - b • (35 : ℤ) = (s.2.val : ℤ)
        simp only [Int.zsmul_eq_mul,mul_zero,sub_zero]
        rw [hb']
        ring
    · simp [A,B]
  change f x = f (residueRep s,u)
  rw [← he,h₂.sub_zsmul_eq,h₁.sub_zsmul_eq]
  exact seed_owned_congr o t (baseFrame.owned_factors h (seedRow t) x)

theorem baseline_seed_active (o : Board) (h : ∀ A ∈ baseline, boardHolds o A) (t : Fin 2) :
    ∃ x : Plane, DigitActive
      (fun l : SharedCoordinates.Low layout (seedRow t) =>
        o.privateOutput (x,Function.update 0 (seedRow t) l) (seedRow t)) ⊤ := by
  have ht : boardHolds o (boardSeeds.seedRaw t) :=
    h _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,by simp,rfl⟩))
  obtain ⟨x,hx⟩ := boardSeeds.seed_active crt t o
    (fun s l => o.privateOutput (residueRep s,Function.update 0 (seedRow t) l) (seedRow t))
    (seed_residue_factors o (baseline_dependence o h) t) ht
  exact ⟨residueRep (SharedSeed.residue seedModel.system x),hx⟩

theorem board_baseline (pick : Picker) : ∀ A ∈ baseline, boardHolds (board pick) A := by
  intro A h
  simp only [baseline,List.mem_append,List.mem_map,List.mem_finRange,true_and] at h
  rcases h with (hd|⟨i,rfl⟩)|⟨t,rfl⟩
  · exact (dependence_iff _).mpr (board_dependence pick) _ hd
  · apply (shifted_iff _ _ _).mpr
    unfold boardHolds
    rw [rowActivation_eq]
    exact baseFrame.model_activation crt pick i _ (board_observe pick i) (board_high pick i)
  · exact boardSeeds.seedRaw_complete crt t _ (board_seed pick t) (board_seed_high pick t) (fun _ => rfl)

theorem board_seed_active (pick : Picker) (t : Fin 2) (a : FourValueLabel (k := 0) (seedRow t)) (x : Plane) :
    DigitActive (baseFrame.rowFunction (board pick) x (seedRow t) a) ⊤ ↔
      SharedSeed.residue seedModel.system x ∈ seedActiveRegion seedModel.system t := by
  rw [baseFrame.cycle_active_seed]
  let e := boardSeeds.seedLowToModel t
  let f := boardSeeds.seedPairToModel t
  let R := SharedSeed.residue seedModel.system x
  let g (u : SharedCoordinates.Low layout (boardSeeds.row t)) :=
    (board pick).privateOutput (x,Function.update 0 (boardSeeds.row t) u) (boardSeeds.row t)
  change DigitActive g ⊤ ↔ _
  have hPair (u : SharedCoordinates.Low layout (boardSeeds.row t)) :
      g u = f.symm (seedUseful modelE t R (e u)) := by
    unfold g
    rw [board_seed]
    simp only [SeedRows.seedPair,SeedRows.seedInput,Function.update_self,e,f,R]
  rw [← seedUseful_active_iff modelE t]
  have hu (z : K modelE (.inr t)) : z ∈ digitSubgroup modelE (.inr t) () :=
    fun j hj => (hj (by change j = (() : Unit); cases j; rfl)).elim
  constructor
  · rintro ⟨a,b,_,hn⟩
    refine ⟨e a,e b,hu _,?_⟩
    intro h
    exact hn (by rw [hPair,hPair,h])
  · rintro ⟨a,b,_,hn⟩
    refine ⟨e.symm a,e.symm b,AddSubgroup.mem_top _,?_⟩
    rw [hPair,hPair,e.apply_symm_apply,e.apply_symm_apply]
    exact fun he => hn (f.symm.injective he)

theorem board_label_active (pick : Picker) (i : Ordinary) (a : FourValueLabel (k := 0) (ordinaryRow i)) (x : Plane) :
    DigitActive (baseFrame.rowFunction (board pick) x (ordinaryRow i) a) ⊤ ↔
      ofLegacy i a = pick i (line i x) := by
  rw [baseFrame.cycle_active_ordinary]
  exact baseFrame.model_marker_active pick (board pick) i x (ofLegacy i a) (board_observe pick i)


end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
