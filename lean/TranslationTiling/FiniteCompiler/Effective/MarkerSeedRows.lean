import TranslationTiling.FiniteCompiler.Effective.FourValueSeeds

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Compiler.Effective Packed SharedCoordinates
open scoped Classical
noncomputable section

local instance : SeedFrame := compactSeedFrame
attribute [local instance] ColumnRefinement.family
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The seed arithmetic reads the same two rows in any extension of the
arithmetic frame. -/
structure SeedRows (L : Layout I) where
  row : Fin 2 ↪ I
  low_eq : ∀ t, L.lowSize (row t) = seedModelEncoding.r (.inr t)
  first_eq : ∀ t, L.firstSize (row t) = seedModelEncoding.a (.inr t)
  second_eq : ∀ t, L.secondSize (row t) = seedModelEncoding.b (.inr t)
  otherLows : Fin 2 → List ℕ
  other_mem : ∀ t r, r ∈ otherLows t ↔ ∃ j, j ≠ row t ∧ L.lowSize j = r

namespace SeedRows

variable {L : Layout I} (S : SeedRows L)

def seedLowToModel (t : Fin 2) :
    SharedCoordinates.Low L (S.row t) ≃+* K seedModelEncoding (.inr t) :=
  ZMod.ringEquivCongr (S.low_eq t)

def seedPairToModel (t : Fin 2) :
    (ZMod (L.firstSize (S.row t)) ×
      ZMod (L.secondSize (S.row t))) ≃+ P seedModelEncoding (.inr t) :=
  ((ZMod.ringEquivCongr (S.first_eq t)).prodCongr
    (ZMod.ringEquivCongr (S.second_eq t))).toAddEquiv

def seedInput (u : SharedCoordinates.Base L) : Input seedModelEncoding :=
  fun j => match j with
    | .inl _ => 0
    | .inr t => S.seedLowToModel t (u.2 (S.row t))

def seedProjection (t : Fin 2) : Factor L →+ P seedModelEncoding (.inr t) :=
  (S.seedPairToModel t).toAddMonoidHom.comp (privateUseful L (S.row t))

theorem seedProjection_decode (t : Fin 2) (n : ℕ) :
    S.seedProjection t (SharedCoordinates.decode L n) =
      ((n : ZMod (seedModelEncoding.a (.inr t))),(n : ZMod (seedModelEncoding.b (.inr t)))) := by
  change (((ZMod.ringEquivCongr (S.first_eq t)) (n : ZMod _)),
    ((ZMod.ringEquivCongr (S.second_eq t)) (n : ZMod _))) = _
  rw [map_natCast,map_natCast]

def seedRaw (t : Fin 2) : Compiler.CyclicTile :=
  seedCodes ((order L,S.otherLows t),
    (L.lowSize (S.row t),L.firstSize (S.row t),L.secondSize (S.row t),1225))
    (L.firstSize (S.row (otherSeed t))) 35

def seedHolds (_ : SeedRows L) (o : SharedCoordinates.Outputs L) (F : Compiler.CyclicTile) : Prop :=
  Tiles (F.toFinset.image (SharedCoordinates.decodePoint L)) (Set.range (SharedCoordinates.point L o))

def seedSource (t : Fin 2) (x : SharedCoordinates.Base L) (j : ModelSeedIndex t) : SharedCoordinates.Base L :=
  SharedCoordinates.activationSource L (S.row t)
    (seedOffset modelE t j) ((seedOffset modelE t j).1 : ℤ) x

theorem seedSource_self (t : Fin 2) (x : SharedCoordinates.Base L) (j : ModelSeedIndex t) :
    S.seedLowToModel t ((S.seedSource t x j).2 (S.row t)) =
      S.seedInput x (.inr t) - j.1.1 := by
  simp only [seedSource,SharedCoordinates.activationSource,Function.update_self,map_sub,seedInput]
  change _ - ZMod.ringEquivCongr (S.low_eq t) _ = _ - _
  rw [map_intCast,seedOffset_low]

theorem seedRaw_iff [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L) (t : Fin 2) (o : SharedCoordinates.Outputs L) :
    S.seedHolds o (S.seedRaw t) ↔ ∀ x : SharedCoordinates.Base L, Function.Bijective (fun j : ModelSeedIndex t =>
      ((S.seedProjection t (SharedCoordinates.point L o (S.seedSource t x j)).2 +
        shift (modelE.a (.inr t)) (modelE.b (.inr t)) j.1.2,
        S.seedLowToModel t (o.high (S.seedSource t x j) (S.row t))),
        (o.fixed (S.seedSource t x j)).1.1)) := by
  let i := S.row t
  let a := modelE.a (.inr t)
  let b := modelE.b (.inr t)
  let ψ := S.seedProjection t
  let A : ActivationEnvironment := ((order L,S.otherLows t),(L.lowSize i,a,b,1225))
  let z (v : SharedCoordinates.Ambient L) := v.2.1.1.1
  let tgt (v : SharedCoordinates.Ambient L) :=
    ((ψ v.2,S.seedLowToModel t (SharedCoordinates.highCoordinate L i v)),z v)
  have hr : residueModulus = 35 := by norm_num [residueModulus_value,compactSeedFrame]
  have hW : S.seedRaw t = seedCodes A (modelE.a (.inr (otherSeed t))) residueModulus := by
    unfold seedRaw A a b i
    rw [S.first_eq t,S.second_eq t,S.first_eq (otherSeed t),hr]
  let e (j : ModelSeedIndex t) := shift a b j.1.2
  let ω := seedOffset modelE t
  have hj (j : ModelSeedIndex t) :
      seedBatchCodes A (modelE.a (.inr (otherSeed t))) residueModulus (FiniteCompiler.Effective.rawSeedIndex modelE t j) =
        activationBatchCodes (A.1,A.2,ω j,((e j).1.val,(e j).2.val),false) := by
    unfold seedBatchCodes
    dsimp only
    have he : numericalSeedFirst
        (((a,b,L.lowSize i),(FiniteCompiler.Effective.rawSeedIndex modelE t j).1),
          (residueModulus,modelE.a (.inr (otherSeed t)),
            (FiniteCompiler.Effective.rawSeedIndex modelE t j).2.1,(FiniteCompiler.Effective.rawSeedIndex modelE t j).2.2)) = (ω j).1 := by
      rw [show L.lowSize i = modelE.r (.inr t) from S.low_eq t]
      exact FiniteCompiler.Effective.numericalSeedFirst_eq modelE t j
    rw [he]
    rfl
  have hmem (v : SharedCoordinates.Ambient L) :
      v ∈ ((S.seedRaw t).toFinset.image (SharedCoordinates.decodePoint L)) ↔
      ∃ j : ModelSeedIndex t, ActivationBatch L i ψ (ω j) (e j) v ∧ z v = 0 := by
    have hbatch (j : ModelSeedIndex t) :
        v ∈ (seedBatchCodes A (modelE.a (.inr (otherSeed t))) residueModulus (FiniteCompiler.Effective.rawSeedIndex modelE t j)).toFinset.image
          (SharedCoordinates.decodePoint L) ↔ ActivationBatch L i ψ (ω j) (e j) v ∧ z v = 0 := by
      rw [hj,mem_decoded_activation_batch L crt ψ (S.seedProjection_decode t)
        i _ (S.other_mem t)]
      simp only [ActivationBatch,z,Bool.false_eq_true,false_or,and_assoc]
    rw [hW]
    have hc (j : SeedCode) : j ∈ seedIndices a b (L.lowSize i) residueModulus ↔
        ∃ u : ModelSeedIndex t, FiniteCompiler.Effective.rawSeedIndex modelE t u = j := by
      rw [show L.lowSize i = modelE.r (.inr t) from S.low_eq t]
      exact FiniteCompiler.Effective.seedIndices_native modelE t j
    simp only [seedCodes,A,List.mem_flatMap,Finset.mem_image,List.mem_toFinset,hc]
    constructor
    · rintro ⟨f,⟨d,⟨j,rfl⟩,hf⟩,hv⟩
      exact ⟨j,(hbatch j).mp (Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hf,hv⟩)⟩
    · rintro ⟨j,h⟩
      obtain ⟨f,hf,hv⟩ := Finset.mem_image.mp ((hbatch j).mpr h)
      exact ⟨f,⟨_,⟨j,rfl⟩,List.mem_toFinset.mp hf⟩,hv⟩
  have hsrc (x : SharedCoordinates.Base L) : Function.Injective (S.seedSource t x) := by
    intro j j' h
    apply seedOffset_injective modelE t
    exact sub_right_inj.mp (congrArg (fun v : SharedCoordinates.Base L => v.1) h)
  have ht (x : SharedCoordinates.Base L) (c : (P modelE (.inr t) × K modelE (.inr t)) × ZMod 1225) :
      ∃ v : SharedCoordinates.Ambient L, SharedCoordinates.baseProjection L v = x ∧ tgt v = c := by
    let o' : SharedCoordinates.Outputs L :=
      ⟨fun _ => ((c.2,0),0),fun _ => Function.update 0 i ((S.seedPairToModel t).symm c.1.1),
        fun _ => Function.update 0 i ((S.seedLowToModel t).symm c.1.2)⟩
    refine ⟨SharedCoordinates.point L o' x,baseProjection_point L _ _,?_⟩
    refine Prod.ext ?_ (show z (SharedCoordinates.point L o' x) = c.2 from rfl)
    apply Prod.ext
    · change S.seedPairToModel t (o'.privateOutput x i) = c.1.1
      simp [o']
    · dsimp only [tgt]
      rw [highCoordinate_point]
      simp [o']
  unfold seedHolds
  apply tiles_indexed_activation_iff _ _ (SharedCoordinates.point_injective L o) (SharedCoordinates.baseProjection L) tgt
    (S.seedSource t) hsrc _ ht
  intro v x
  rw [hmem]
  apply exists_congr
  intro j
  rw [sub_point_activationBatch L i ψ]
  change (S.seedSource t (SharedCoordinates.baseProjection L v) j = x ∧ _ ∧ _) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨rfl,hc,hd⟩,hz⟩
    refine ⟨rfl,Prod.ext (Prod.ext hc (congrArg (S.seedLowToModel t) hd)) ?_⟩
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨rfl,h⟩
    have he := congrArg Prod.fst h
    exact ⟨⟨rfl,congrArg Prod.fst he,(S.seedLowToModel t).injective (congrArg Prod.snd he)⟩,
      sub_eq_zero.mpr (congrArg Prod.snd h).symm⟩

private theorem modelWidth : residueModulus = 35 := by
  norm_num [residueModulus_value,compactSeedFrame]

private def modelResidueTo35 : ModelResidue ≃+ ZMod 35 × ZMod 35 :=
  ((ZMod.ringEquivCongr modelWidth).prodCongr (ZMod.ringEquivCongr modelWidth)).toAddEquiv

private def modelZTo1225 : ZMod (D seedModel.system) ≃+ ZMod 1225 :=
  (ZMod.ringEquivCongr (congrArg (fun n : ℕ => n^2) modelWidth)).toAddEquiv

def seedPair (t : Fin 2) (x : SharedCoordinates.Base L) :
    ZMod (L.firstSize (S.row t)) ×
      ZMod (L.secondSize (S.row t)) :=
  (S.seedPairToModel t).symm
    (seedUseful modelE t (SharedSeed.residue seedModel.system x.1) (S.seedInput x (.inr t)))

def seedHigh (t : Fin 2) (x : SharedCoordinates.Base L) :
    SharedCoordinates.Low L (S.row t) :=
  (S.seedLowToModel t).symm
    (FiniteCompiler.seedHigh modelE t x.1.1 (SharedSeed.residue seedModel.system x.1) (S.seedInput x (.inr t)))

def seedZ (x : SharedCoordinates.Base L) : ZMod 1225 :=
  modelZTo1225 (SharedSeed.commonZ seedModel.system x.1 (S.seedInput x))

theorem seedRaw_complete [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L) (t : Fin 2) (o : SharedCoordinates.Outputs L)
    (hc : ∀ x, o.privateOutput x (S.row t) = S.seedPair t x)
    (hh : ∀ x, o.high x (S.row t) = S.seedHigh t x)
    (hz : ∀ x, (o.fixed x).1.1 = S.seedZ x) :
    S.seedHolds o (S.seedRaw t) := by
  apply (S.seedRaw_iff crt t o).mpr
  intro x
  let e := (Equiv.refl (P modelE (.inr t) × K modelE (.inr t))).prodCongr modelZTo1225.toEquiv
  have he := e.bijective.comp (seedActualForward_bijective modelE t x.1 (S.seedInput x))
  convert he using 2
  rename_i j
  let y := S.seedSource t x j
  change ((S.seedPairToModel t (o.privateOutput y (S.row t)) + _,
    S.seedLowToModel t (o.high y (S.row t))), (o.fixed y).1.1) = _
  rw [hc,hh,hz]
  dsimp only [e,Function.comp_apply,Equiv.prodCongr_apply,Equiv.refl_apply,AddEquiv.coe_toEquiv]
  simp only [seedPair,seedHigh,AddEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
    seedActualForward,seedC,seedBeta,seedSourceInput_same,seedZ]
  have hlow := S.seedSource_self t x j
  change S.seedInput y (.inr t) = _ at hlow
  rw [hlow]
  rfl


theorem seed_active [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    (t : Fin 2) (o : SharedCoordinates.Outputs L)
    (f : ModelResidue → SharedCoordinates.Low L (S.row t) →
      ZMod (L.firstSize (S.row t)) × ZMod (L.secondSize (S.row t)))
    (hf : ∀ x, o.privateOutput x (S.row t) = f (SharedSeed.residue seedModel.system x.1)
      (x.2 (S.row t)))
    (h : S.seedHolds o (S.seedRaw t)) :
    ∃ x : Plane, DigitActive (f (SharedSeed.residue seedModel.system x)) ⊤ := by
  by_contra! hn
  let x : SharedCoordinates.Base L := 0
  let Q (s : ModelResidue) := S.seedPairToModel t (f (-s) 0)
  have hq (j : ModelSeedIndex t) :
      S.seedProjection t (SharedCoordinates.point L o (S.seedSource t x j)).2 = Q j.2 := by
    let y := S.seedSource t x j
    change S.seedPairToModel t (o.privateOutput y (S.row t)) = _
    rw [hf]
    have he : SharedSeed.residue seedModel.system y.1 = -j.2 := by
      have hres := seedOffset_residue modelE t j
      apply Prod.ext
      · change ((0-(seedOffset modelE t j).1 : ℤ) : ZMod residueModulus) = -j.2.1
        rw [zero_sub,Int.cast_neg]
        exact congrArg (fun r : ModelResidue => -r.1) hres
      · change ((0-(seedOffset modelE t j).2 : ℤ) : ZMod residueModulus) = -j.2.2
        rw [zero_sub,Int.cast_neg]
        exact congrArg (fun r : ModelResidue => -r.2) hres
    have hzero := (not_digitActive_iff _ _).mp (hn y.1) (y.2 (S.row t)) 0 (AddSubgroup.mem_top _)
    rw [hzero]
    change S.seedPairToModel t (f _ 0) = S.seedPairToModel t (f _ 0)
    rw [he]
  have hab : (modelE.a (.inr t) = 2 ∧ modelE.b (.inr t) = 1229) ∨
      (modelE.a (.inr t) = 3 ∧ modelE.b (.inr t) = 773) := by
    fin_cases t
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  exact sharedSeed_not_bijective_of_inactive
    (K := K modelE (.inr t)) (S := ModelResidue)
    (by rw [Fintype.card_congr modelResidueTo35.toEquiv]; simp)
    hab Q _ (fun j => congrArg (fun p => p + shift _ _ j.1.2) (hq j))
    ((S.seedRaw_iff crt t o).mp h x)

end SeedRows
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
