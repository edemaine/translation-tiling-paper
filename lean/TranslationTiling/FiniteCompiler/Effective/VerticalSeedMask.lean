import TranslationTiling.FiniteCompiler.Effective.VerticalSeedModel
import TranslationTiling.FiniteCompiler.Effective.SharedBatchDeck
import TranslationTiling.FiniteCompiler.SharedSeedSoundness

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.VerticalSeed
open Compiler Compiler.Effective SharedCoordinates
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {I : Type*} [Fintype I] [DecidableEq I]

def phase : ZMod 1225 →+* ZMod 35 := ZMod.castHom (by decide) _

private theorem mem_batch (L : Layout I) [NeZero (order L)]
    (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L) {a b : ℕ} [NeZero a] [NeZero b]
    (ψ : SharedCoordinates.Factor L →+ ZMod a × ZMod b)
    (hψ : ∀ n : ℕ, ψ (SharedCoordinates.decode L n) = ((n : ZMod a),(n : ZMod b)))
    (i : I) (rs : List ℕ) (hr : ∀ r, r ∈ rs ↔ ∃ j, j ≠ i ∧ L.lowSize j = r)
    (h : Plane) (v : ZMod a × ZMod b) (freeZ : Bool) (f : SharedCoordinates.Ambient L) :
    f ∈ (activationBatchCodes ((order L,rs),(L.lowSize i,a,b,35),h,(v.1.val,v.2.val),freeZ)).toFinset.image
      (SharedCoordinates.decodePoint L) ↔
    f.1 = h ∧ (f.2.2 i).1.1 = (h.1 : SharedCoordinates.Square L i) ∧ ψ f.2 = v ∧
      (∀ j, j ≠ i → CyclicShear.low (L.lowSize j) (f.2.2 j).1.1 = 0) ∧
      (freeZ = true ∨ phase f.2.1.1.1 = 0) := by
  unfold activationBatchCodes
  dsimp only
  apply SharedCoordinates.decoded_range_filter_iff L crt h _
    (fun y => (y.2 i).1.1 = (h.1 : SharedCoordinates.Square L i) ∧ ψ y = v ∧
      (∀ j, j ≠ i → CyclicShear.low (L.lowSize j) (y.2 j).1.1 = 0) ∧
      (freeZ = true ∨ phase y.1.1.1 = 0))
  intro n
  have hother : KernelTest rs n ↔ ∀ j, j ≠ i → (n : SharedCoordinates.Low L j) = 0 := by
    constructor
    · intro hn j hj
      exact (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.dvd_iff_mod_eq_zero.mpr (hn _ ((hr _).mpr ⟨j,hj,rfl⟩)))
    · intro hn r hur
      obtain ⟨j,hji,rfl⟩ := (hr _).mp hur
      exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp (hn j hji))
  simp only [decide_eq_true_eq,hψ]
  have hc : phase ((SharedCoordinates.decode L n).1.1.1) = (n : ZMod 35) := map_natCast phase n
  rw [hc]
  change ActivationBatchTest _ n ↔
    (n : SharedCoordinates.Square L i) = (h.1 : SharedCoordinates.Square L i) ∧
      (((n : ZMod a),(n : ZMod b)) = v) ∧
      (∀ j, j ≠ i → CyclicShear.low (L.lowSize j) (n : SharedCoordinates.Square L j) = 0) ∧
      (freeZ = true ∨ (n : ZMod 35) = 0)
  simp only [CyclicShear.low_natCast, ← hother, Prod.ext_iff,
    ← (ZMod.val_injective ((L.lowSize i)^2)).eq_iff, ← (ZMod.val_injective a).eq_iff,
    ← (ZMod.val_injective b).eq_iff, ← (ZMod.val_injective 35).eq_iff,
    ZMod.val_natCast, ZMod.val_zero]
  have hval : (h.1 : SharedCoordinates.Square L i).val = (h.1 % ((L.lowSize i)^2 : ℕ)).toNat := by
    simpa only [Int.toNat_natCast] using
      congrArg Int.toNat (ZMod.val_intCast (n := (L.lowSize i)^2) h.1)
  unfold ActivationBatchTest
  dsimp only
  rw [hval,Nat.mod_eq_of_lt (ZMod.val_lt v.1),Nat.mod_eq_of_lt (ZMod.val_lt v.2)]
  tauto

/-- The two seed rows have private low and useful coordinates. -/
structure Rows (L : Layout I) where
  row : Fin 2 ↪ I
  low_eq : ∀ t, L.lowSize (row t) = low t
  first_eq : ∀ t, L.firstSize (row t) = a t
  second_eq : ∀ t, L.secondSize (row t) = b t
  otherLows : Fin 2 → List ℕ
  other_mem : ∀ t r, r ∈ otherLows t ↔ ∃ j, j ≠ row t ∧ L.lowSize j = r

abbrev Record := Plane × (ℕ × ℕ)

def records (t : Fin 2) : List Record :=
  (Finset.univ : Finset (Index t)).toList.map fun j =>
    let e := (shifts t).e j.1.2
    (offset t j,e.1.val,e.2.val)

def raw (N : ℕ) (rs : List ℕ) (t : Fin 2) : CyclicTile :=
  (records t).flatMap fun p =>
    activationBatchCodes ((N,rs),(low t,a t,b t,35),p.1,p.2,false)

theorem raw_primrec (t : Fin 2) : Primrec (fun x : ℕ × List ℕ => raw x.1 x.2 t) := by
  unfold raw
  apply flatMapList (Primrec.const _)
  apply activationBatchCodes_primrec.comp
  fun_prop

theorem raw_bounds (N : ℕ) (rs : List ℕ) (t : Fin 2) (p : NumericalPoint) (hp : p ∈ raw N rs t) :
    p.1.1.natAbs ≤ 2^53 ∧ p.1.2.natAbs < 35 := by
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp ht
  exact offset_bounds t j

namespace Rows
variable {L : Layout I} (S : Rows L)

def lowEquiv (t : Fin 2) : SharedCoordinates.Low L (S.row t) ≃+* ZMod (low t) :=
  ZMod.ringEquivCongr (S.low_eq t)

def usefulEquiv (t : Fin 2) :
    (ZMod (L.firstSize (S.row t)) × ZMod (L.secondSize (S.row t))) ≃+ Pair t :=
  ((ZMod.ringEquivCongr (S.first_eq t)).prodCongr (ZMod.ringEquivCongr (S.second_eq t))).toAddEquiv

def observe (t : Fin 2) : SharedCoordinates.Factor L →+ Pair t :=
  (S.usefulEquiv t).toAddMonoidHom.comp (SharedCoordinates.privateUseful L (S.row t))

theorem observe_decode (t : Fin 2) (n : ℕ) : S.observe t (SharedCoordinates.decode L n) =
    ((n : ZMod (a t)),(n : ZMod (b t))) := by
  change ((ZMod.ringEquivCongr (S.first_eq t)) (n : ZMod _),
    (ZMod.ringEquivCongr (S.second_eq t)) (n : ZMod _)) = _
  rw [map_natCast,map_natCast]

def src (t : Fin 2) (x : SharedCoordinates.Base L) (j : Index t) :=
  SharedCoordinates.activationSource L (S.row t) (offset t j) ((offset t j).1 : SharedCoordinates.Low L (S.row t)) x

theorem src_plane (t : Fin 2) (x : SharedCoordinates.Base L) (j : Index t) :
    (S.src t x j).1 = x.1-offset t j := rfl

theorem src_self (t : Fin 2) (x : SharedCoordinates.Base L) (j : Index t) :
    S.lowEquiv t ((S.src t x j).2 (S.row t)) = S.lowEquiv t (x.2 (S.row t))-j.1.1 := by
  simp only [src,SharedCoordinates.activationSource,Function.update_self,map_sub,lowEquiv,map_intCast]
  change _ - (first t j.1 : ZMod (low t)) = _
  rw [show (first t j.1 : ZMod (low t)) = j.1.1 from
    congrArg (fun v => v.1.1.1) (first_residues t j.1)]

def holds (t : Fin 2) (o : SharedCoordinates.Outputs L) : Prop :=
  Tiles ((raw (order L) (S.otherLows t) t).toFinset.image (SharedCoordinates.decodePoint L)) (Set.range (SharedCoordinates.point L o))

theorem raw_iff [NeZero (order L)] (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L) (t : Fin 2)
    (o : SharedCoordinates.Outputs L) : S.holds t o ↔ ∀ x : SharedCoordinates.Base L, Function.Bijective (fun j : Index t =>
      let y := S.src t x j
      ((S.usefulEquiv t (o.privateOutput y (S.row t)) + (shifts t).e j.1.2,
        S.lowEquiv t (o.high y (S.row t))),phase (o.fixed y).1.1)) := by
  let i := S.row t
  let z (v : SharedCoordinates.Ambient L) := phase v.2.1.1.1
  let tgt (v : SharedCoordinates.Ambient L) := ((S.observe t v.2,S.lowEquiv t (SharedCoordinates.highCoordinate L i v)),z v)
  have hs (x : SharedCoordinates.Base L) : Function.Injective (S.src t x) := by
    intro j j' h
    exact offset_injective t (sub_right_inj.mp (congrArg (fun v : SharedCoordinates.Base L => v.1) h))
  have ht (x : SharedCoordinates.Base L) (c : (Pair t × ZMod (low t)) × ZMod 35) :
      ∃ v : SharedCoordinates.Ambient L, SharedCoordinates.baseProjection L v = x ∧ tgt v = c := by
    let o' : SharedCoordinates.Outputs L :=
      ⟨fun _ => (((c.2.val:ℕ),0),0),fun _ => Function.update 0 i ((S.usefulEquiv t).symm c.1.1),
        fun _ => Function.update 0 i ((S.lowEquiv t).symm c.1.2)⟩
    refine ⟨SharedCoordinates.point L o' x,SharedCoordinates.baseProjection_point L _ _,Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · change S.usefulEquiv t (o'.privateOutput x i) = c.1.1
      simp [o']
    · change S.lowEquiv t (SharedCoordinates.highCoordinate L i (SharedCoordinates.point L o' x)) = c.1.2
      rw [SharedCoordinates.highCoordinate_point]
      simp [o']
    · change phase ((c.2.val : ℕ) : ZMod 1225) = c.2
      rw [map_natCast,ZMod.natCast_zmod_val]
  unfold holds
  apply tiles_indexed_activation_iff _ _ (SharedCoordinates.point_injective L o) (SharedCoordinates.baseProjection L) tgt (S.src t) hs _ ht
  intro v x
  let w := v-SharedCoordinates.point L o x
  have hb (j : Index t) : w ∈ (activationBatchCodes ((order L,S.otherLows t),(low t,a t,b t,35),
      offset t j,(((shifts t).e j.1.2).1.val,((shifts t).e j.1.2).2.val),false)).toFinset.image
      (SharedCoordinates.decodePoint L) ↔ SharedCoordinates.ActivationBatch L i (S.observe t) (offset t j) ((shifts t).e j.1.2) w ∧ z w = 0 := by
    let E (r : ℕ) := w ∈ (activationBatchCodes ((order L,S.otherLows t),(r,a t,b t,35),offset t j,
      (((shifts t).e j.1.2).1.val,((shifts t).e j.1.2).2.val),false)).toFinset.image (SharedCoordinates.decodePoint L)
    apply (congrArg E (S.low_eq t).symm).to_iff.trans
    unfold E
    rw [mem_batch L crt _ (S.observe_decode t) _ _ (S.other_mem t)]
    simp only [SharedCoordinates.ActivationBatch,z,i,Bool.false_eq_true,false_or,and_assoc]
  have hm : w ∈ (raw (order L) (S.otherLows t) t).toFinset.image (SharedCoordinates.decodePoint L) ↔
      ∃ j : Index t, SharedCoordinates.ActivationBatch L i (S.observe t) (offset t j) ((shifts t).e j.1.2) w ∧ z w = 0 := by
    simp only [raw,records,List.flatMap_map,Function.comp_apply,Finset.mem_image,
      List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨f,⟨j,hf⟩,hw⟩
      exact ⟨j,(hb j).mp (Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hf,hw⟩)⟩
    · rintro ⟨j,hj⟩
      obtain ⟨f,hf,hw⟩ := Finset.mem_image.mp ((hb j).mpr hj)
      exact ⟨f,⟨j,List.mem_toFinset.mp hf⟩,hw⟩
  rw [hm]
  apply exists_congr
  intro j
  change (SharedCoordinates.ActivationBatch L i (S.observe t) _ _ (v-SharedCoordinates.point L o x) ∧ z (v-SharedCoordinates.point L o x)=0) ↔ _
  rw [SharedCoordinates.sub_point_activationBatch L i (S.observe t)]
  change (S.src t (SharedCoordinates.baseProjection L v) j = x ∧ _ ∧ _) ∧ _ ↔ _
  have hz : z (v-SharedCoordinates.point L o x) = z v - phase (o.fixed x).1.1 := phase.map_sub _ _
  rw [hz,sub_eq_zero]
  constructor
  · rintro ⟨⟨rfl,hc,hd⟩,hz⟩
    exact ⟨rfl,Prod.ext (Prod.ext hc (congrArg (S.lowEquiv t) hd)) hz.symm⟩
  · rintro ⟨rfl,h⟩
    have he := congrArg Prod.fst h
    exact ⟨⟨rfl,congrArg Prod.fst he,(S.lowEquiv t).injective (congrArg Prod.snd he)⟩,(congrArg Prod.snd h).symm⟩

def seedPair (t : Fin 2) (x : SharedCoordinates.Base L) :=
  (S.usefulEquiv t).symm (useful t x.1.2 (S.lowEquiv t (x.2 (S.row t))))

def seedHigh (t : Fin 2) (x : SharedCoordinates.Base L) :=
  (S.lowEquiv t).symm (high t x.1 (S.lowEquiv t (x.2 (S.row t))))

theorem complete [NeZero (order L)] (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L) (t : Fin 2) (o : SharedCoordinates.Outputs L)
    (hc : ∀ x, o.privateOutput x (S.row t) = S.seedPair t x)
    (hh : ∀ x, o.high x (S.row t) = S.seedHigh t x)
    (hz : ∀ x, phase (o.fixed x).1.1 = common x.1) : S.holds t o := by
  apply (S.raw_iff crt t o).mpr
  intro x
  simpa only [hc,hh,hz,seedPair,seedHigh,AddEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,src_self,src_plane]
    using forward_bijective t x.1 (S.lowEquiv t (x.2 (S.row t)))

private def extend (E : I → Type*) [∀ i, Zero (E i)] (f : ∀ t, E (S.row t)) : ∀ i, E i :=
  Function.update (Function.update 0 (S.row 0) (f 0)) (S.row 1) (f 1)

private theorem extend_at (E : I → Type*) [∀ i, Zero (E i)] (f : ∀ t, E (S.row t)) (t : Fin 2) :
    S.extend E f (S.row t) = f t := by
  have he : S.row 0 ≠ S.row 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (S.row.injective h)
  fin_cases t
  · simp [extend,he]
  · simp [extend]

def model : SharedCoordinates.Outputs L where
  fixed x := (((common x.1).val,0),0)
  privateOutput x := S.extend _ (fun t => S.seedPair t x)
  high x := S.extend _ (fun t => S.seedHigh t x)

theorem model_private (t : Fin 2) (x : SharedCoordinates.Base L) : S.model.privateOutput x (S.row t) = S.seedPair t x :=
  S.extend_at (fun i => ZMod (L.firstSize i) × ZMod (L.secondSize i)) (fun v => S.seedPair v x) t

theorem model_high (t : Fin 2) (x : SharedCoordinates.Base L) : S.model.high x (S.row t) = S.seedHigh t x :=
  S.extend_at _ (fun v => S.seedHigh v x) t

theorem model_common (x : SharedCoordinates.Base L) : phase (S.model.fixed x).1.1 = common x.1 := by
  change phase (((common x.1).val:ℕ):ZMod 1225) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem model_activity (t : Fin 2) (x : Plane) :
    DigitActive (fun u : SharedCoordinates.Low L (S.row t) => S.model.privateOutput
      (x,Function.update 0 (S.row t) u) (S.row t)) ⊤ ↔ active t x.2 := by
  rw [← useful_active]
  simp only [DigitActive,AddSubgroup.mem_top,true_and,model_private,seedPair,Function.update_self]
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨_,_,fun he => h (congrArg (S.usefulEquiv t).symm he)⟩
  · rintro ⟨u,v,h⟩
    refine ⟨(S.lowEquiv t).symm u,(S.lowEquiv t).symm v,?_⟩
    simp only [RingEquiv.apply_symm_apply]
    exact fun he => h ((S.usefulEquiv t).symm.injective he)

theorem active_somewhere [NeZero (order L)] (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L)
    (t : Fin 2) (o : SharedCoordinates.Outputs L)
    (f : ZMod 35 → SharedCoordinates.Low L (S.row t) → Pair t)
    (hf : ∀ x, S.usefulEquiv t (o.privateOutput x (S.row t)) = f x.1.2 (x.2 (S.row t)))
    (h : S.holds t o) : ∃ x : Plane, DigitActive (f x.2) ⊤ := by
  by_contra! hn
  let x : SharedCoordinates.Base L := 0
  let Q (s : ZMod 35) := f (-s) 0
  have hq (j : Index t) : S.usefulEquiv t (o.privateOutput (S.src t x j) (S.row t)) = Q j.2 := by
    rw [hf]
    let y := S.src t x j
    have he : ((y.1.2:ℤ):ZMod 35) = -j.2 := by
      change ((0-(j.2.val:ℤ):ℤ):ZMod 35) = _
      simp
    have hzero := (not_digitActive_iff _ _).mp (hn y.1) (y.2 (S.row t)) 0 (AddSubgroup.mem_top _)
    exact hzero.trans (congrArg (fun z => f z 0) he)
  apply sharedSeed_not_bijective_of_inactive_of_mass (K := ZMod (low t)) (S := ZMod 35)
    (ZMod.card _) (by fin_cases t <;> decide) (by fin_cases t <;> decide) _ Q _
    (fun j => congrArg (fun p => p + (shifts t).e j.1.2) (hq j)) ((S.raw_iff crt t o).mp h x)
  rintro ⟨u,v,he⟩
  fin_cases t <;> norm_num [a,b] at he <;> omega

end Rows
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.VerticalSeed
