import TranslationTiling.FiniteCompiler.Effective.CommonVerticalSeedModel
import TranslationTiling.FiniteCompiler.Effective.SharedBatchDeck
import TranslationTiling.FiniteCompiler.Effective.CommonSeedHistogram

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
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

/-- The seed tests share both digits and a marker, with separate small useful factors. -/
structure Rows (L : Layout I) where
  row : I
  low_eq : L.lowSize row = 47
  first_eq : L.firstSize row = 2*3
  second_eq : L.secondSize row = 41
  otherLows : List ℕ
  other_mem : ∀ r, r ∈ otherLows ↔ ∃ j, j ≠ row ∧ L.lowSize j = r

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
    p.1.1.natAbs ≤ 2^28 ∧ p.1.2.natAbs < 35 := by
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp ht
  exact offset_bounds t j

namespace Rows
variable {L : Layout I} (S : Rows L)

def lowEquiv (t : Fin 2) : SharedCoordinates.Low L S.row ≃+* ZMod (low t) :=
  ZMod.ringEquivCongr S.low_eq

def firstDivisor (t : Fin 2) : a t ∣ L.firstSize S.row := by
  rw [S.first_eq]
  fin_cases t <;> decide

def secondDivisor (t : Fin 2) : b t ∣ L.secondSize S.row := by
  rw [S.second_eq]

def usefulRead (t : Fin 2) :
    (ZMod (L.firstSize S.row) × ZMod (L.secondSize S.row)) →+ Pair t :=
  (ZMod.castHom (S.firstDivisor t) _).toAddMonoidHom.prodMap
    (ZMod.castHom (S.secondDivisor t) _).toAddMonoidHom

def observe (t : Fin 2) : SharedCoordinates.Factor L →+ Pair t :=
  (S.usefulRead t).comp (SharedCoordinates.privateUseful L S.row)

theorem observe_decode (t : Fin 2) (n : ℕ) : S.observe t (SharedCoordinates.decode L n) =
    ((n : ZMod (a t)),(n : ZMod (b t))) := by
  change ((ZMod.castHom (S.firstDivisor t) _) (n : ZMod _),
    (ZMod.castHom (S.secondDivisor t) _) (n : ZMod _)) = _
  rw [map_natCast,map_natCast]

private def firstCRT : ZMod (L.firstSize S.row) ≃+* ZMod 2 × ZMod 3 :=
  (ZMod.ringEquivCongr S.first_eq).trans (ZMod.chineseRemainder (by decide))

private def secondCRT : ZMod (L.secondSize S.row) ≃+* ZMod 41 :=
  ZMod.ringEquivCongr S.second_eq

def pack (u : Pair 0) (v : Pair 1) :
    ZMod (L.firstSize S.row) × ZMod (L.secondSize S.row) :=
  (S.firstCRT.symm (u.1,v.1),S.secondCRT.symm u.2)

private theorem usefulRead_apply_zero (z : ZMod (L.firstSize S.row) × ZMod (L.secondSize S.row)) :
    S.usefulRead 0 z = ((S.firstCRT z.1).1,S.secondCRT z.2) := by
  letI : NeZero (L.firstSize S.row) := ⟨by rw [S.first_eq]; decide⟩
  letI : NeZero (L.secondSize S.row) := ⟨by rw [S.second_eq]; decide⟩
  rcases z with ⟨x,y⟩
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective y
  change (ZMod.castHom (S.firstDivisor 0) _ (i : ZMod (L.firstSize S.row)),
    ZMod.castHom (S.secondDivisor 0) _ (j : ZMod (L.secondSize S.row))) = _
  rw [map_natCast,map_natCast,map_natCast,map_natCast] <;> rfl

private theorem usefulRead_apply_one (z : ZMod (L.firstSize S.row) × ZMod (L.secondSize S.row)) :
    S.usefulRead 1 z = ((S.firstCRT z.1).2,S.secondCRT z.2) := by
  letI : NeZero (L.firstSize S.row) := ⟨by rw [S.first_eq]; decide⟩
  letI : NeZero (L.secondSize S.row) := ⟨by rw [S.second_eq]; decide⟩
  rcases z with ⟨x,y⟩
  obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective y
  change (ZMod.castHom (S.firstDivisor 1) _ (i : ZMod (L.firstSize S.row)),
    ZMod.castHom (S.secondDivisor 1) _ (j : ZMod (L.secondSize S.row))) = _
  rw [map_natCast,map_natCast,map_natCast,map_natCast] <;> rfl

@[simp] theorem usefulRead_pack_zero (u : Pair 0) (v : Pair 1) :
    S.usefulRead 0 (S.pack u v) = u := by
  rw [S.usefulRead_apply_zero]
  simp [pack]

@[simp] theorem usefulRead_pack_one (u : Pair 0) (v : Pair 1) :
    S.usefulRead 1 (S.pack u v) = (v.1,u.2) := by
  rw [S.usefulRead_apply_one]
  simp [pack]

private theorem usefulRead_surj (t : Fin 2) : Function.Surjective (S.usefulRead t) := by
  intro v
  fin_cases t
  · exact ⟨S.pack v 0, S.usefulRead_pack_zero v 0⟩
  · exact ⟨S.pack (0,v.2) v, S.usefulRead_pack_one _ v⟩

def src (t : Fin 2) (x : SharedCoordinates.Base L) (j : Index t) :=
  SharedCoordinates.activationSource L S.row (offset t j) ((offset t j).1 : SharedCoordinates.Low L S.row) x

theorem src_plane (t : Fin 2) (x : SharedCoordinates.Base L) (j : Index t) :
    (S.src t x j).1 = x.1-offset t j := rfl

theorem src_self (t : Fin 2) (x : SharedCoordinates.Base L) (j : Index t) :
    S.lowEquiv t ((S.src t x j).2 S.row) = S.lowEquiv t (x.2 S.row)-j.1.1 := by
  simp only [src,SharedCoordinates.activationSource,Function.update_self,map_sub,lowEquiv,map_intCast]
  change _ - (first t j.1 : ZMod (low t)) = _
  rw [show (first t j.1 : ZMod (low t)) = j.1.1 from
    congrArg (fun v => v.1.1.1) (first_residues t j.1)]

def holds (t : Fin 2) (o : SharedCoordinates.Outputs L) : Prop :=
  Tiles ((raw (order L) S.otherLows t).toFinset.image (SharedCoordinates.decodePoint L)) (Set.range (SharedCoordinates.point L o))

theorem raw_iff [NeZero (order L)] (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L) (t : Fin 2)
    (o : SharedCoordinates.Outputs L) : S.holds t o ↔ ∀ x : SharedCoordinates.Base L, Function.Bijective (fun j : Index t =>
      let y := S.src t x j
      ((S.usefulRead t (o.privateOutput y S.row) + (shifts t).e j.1.2,
        S.lowEquiv t (o.high y S.row)),phase (o.fixed y).1.1)) := by
  let i := S.row
  let z (v : SharedCoordinates.Ambient L) := phase v.2.1.1.1
  let tgt (v : SharedCoordinates.Ambient L) := ((S.observe t v.2,S.lowEquiv t (SharedCoordinates.highCoordinate L i v)),z v)
  have hs (x : SharedCoordinates.Base L) : Function.Injective (S.src t x) := by
    intro j j' h
    exact offset_injective t (sub_right_inj.mp (congrArg (fun v : SharedCoordinates.Base L => v.1) h))
  have ht (x : SharedCoordinates.Base L) (c : (Pair t × ZMod (low t)) × ZMod 35) :
      ∃ v : SharedCoordinates.Ambient L, SharedCoordinates.baseProjection L v = x ∧ tgt v = c := by
    obtain ⟨u,hu⟩ := S.usefulRead_surj t c.1.1
    let o' : SharedCoordinates.Outputs L :=
      ⟨fun _ => (((c.2.val:ℕ),0),0),fun _ => Function.update 0 i u,
        fun _ => Function.update 0 i ((S.lowEquiv t).symm c.1.2)⟩
    refine ⟨SharedCoordinates.point L o' x,SharedCoordinates.baseProjection_point L _ _,Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · change S.usefulRead t (o'.privateOutput x i) = c.1.1
      simpa [o'] using hu
    · change S.lowEquiv t (SharedCoordinates.highCoordinate L i (SharedCoordinates.point L o' x)) = c.1.2
      rw [SharedCoordinates.highCoordinate_point]
      simp [o']
    · change phase ((c.2.val : ℕ) : ZMod 1225) = c.2
      rw [map_natCast,ZMod.natCast_zmod_val]
  unfold holds
  apply tiles_indexed_activation_iff _ _ (SharedCoordinates.point_injective L o) (SharedCoordinates.baseProjection L) tgt (S.src t) hs _ ht
  intro v x
  let w := v-SharedCoordinates.point L o x
  have hb (j : Index t) : w ∈ (activationBatchCodes ((order L,S.otherLows),(low t,a t,b t,35),
      offset t j,(((shifts t).e j.1.2).1.val,((shifts t).e j.1.2).2.val),false)).toFinset.image
      (SharedCoordinates.decodePoint L) ↔ SharedCoordinates.ActivationBatch L i (S.observe t) (offset t j) ((shifts t).e j.1.2) w ∧ z w = 0 := by
    let E (r : ℕ) := w ∈ (activationBatchCodes ((order L,S.otherLows),(r,a t,b t,35),offset t j,
      (((shifts t).e j.1.2).1.val,((shifts t).e j.1.2).2.val),false)).toFinset.image (SharedCoordinates.decodePoint L)
    apply (congrArg E S.low_eq.symm).to_iff.trans
    unfold E
    rw [mem_batch L crt _ (S.observe_decode t) _ _ S.other_mem]
    simp only [SharedCoordinates.ActivationBatch,z,i,Bool.false_eq_true,false_or,and_assoc]
  have hm : w ∈ (raw (order L) S.otherLows t).toFinset.image (SharedCoordinates.decodePoint L) ↔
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

def seedPair (x : SharedCoordinates.Base L) :=
  let u := S.lowEquiv 0 (x.2 S.row)
  S.pack (useful 0 x.1.2 u) (useful 1 x.1.2 u)

theorem seedPair_read (t : Fin 2) (x : SharedCoordinates.Base L) :
    S.usefulRead t (S.seedPair x) = useful t x.1.2 (S.lowEquiv t (x.2 S.row)) := by
  fin_cases t
  · exact S.usefulRead_pack_zero _ _
  · exact S.usefulRead_pack_one _ _

def seedHigh (x : SharedCoordinates.Base L) :=
  (S.lowEquiv 0).symm (high 0 x.1 (S.lowEquiv 0 (x.2 S.row)))

theorem complete [NeZero (order L)] (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L) (t : Fin 2)
    (o : SharedCoordinates.Outputs L)
    (hc : ∀ x, o.privateOutput x S.row = S.seedPair x)
    (hh : ∀ x, o.high x S.row = S.seedHigh x)
    (hz : ∀ x, phase (o.fixed x).1.1 = common x.1) : S.holds t o := by
  apply (S.raw_iff crt t o).mpr
  intro x
  have hHigh (y : SharedCoordinates.Base L) :
      S.lowEquiv t (S.seedHigh y) = high t y.1 (S.lowEquiv t (y.2 S.row)) := by
    change S.lowEquiv 0 ((S.lowEquiv 0).symm _) = _
    exact (S.lowEquiv 0).apply_symm_apply _
  simpa only [hc,hh,hz,S.seedPair_read,hHigh,src_self,src_plane]
    using forward_bijective t x.1 (S.lowEquiv t (x.2 S.row))

def model : SharedCoordinates.Outputs L where
  fixed x := (((common x.1).val,0),0)
  privateOutput x := Function.update 0 S.row (S.seedPair x)
  high x := Function.update 0 S.row (S.seedHigh x)

theorem model_private (x : SharedCoordinates.Base L) : S.model.privateOutput x S.row = S.seedPair x :=
  Function.update_self ..

theorem model_high (x : SharedCoordinates.Base L) : S.model.high x S.row = S.seedHigh x :=
  Function.update_self ..

theorem model_common (x : SharedCoordinates.Base L) : phase (S.model.fixed x).1.1 = common x.1 := by
  change phase (((common x.1).val:ℕ):ZMod 1225) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem active_somewhere [NeZero (order L)] (crt : ZMod (order L) ≃+* SharedCoordinates.Factor L)
    (t : Fin 2) (o : SharedCoordinates.Outputs L)
    (f : ZMod 35 → SharedCoordinates.Low L S.row → Pair t)
    (hf : ∀ x, S.usefulRead t (o.privateOutput x S.row) = f x.1.2 (x.2 S.row))
    (h : S.holds t o) : ∃ x : Plane, DigitActive (fun u => (f x.2 u).1) ⊤ := by
  by_contra! hn
  let x : SharedCoordinates.Base L := 0
  let q (l : ZMod 47) (s : ZMod 35) := f (-s) ((S.lowEquiv t).symm (-l))
  apply varying (a:=a t) (by fin_cases t <;> decide) (by fin_cases t <;> decide)
    q _ _ ((S.raw_iff crt t o).mp h x)
  · intro l s
    have he := (not_digitActive_iff _ _).mp (hn (0,(-s).val))
      ((S.lowEquiv t).symm (-l)) ((S.lowEquiv t).symm (-0)) (AddSubgroup.mem_top _)
    simpa only [q,Int.cast_natCast,ZMod.natCast_zmod_val] using he
  · intro j
    have he : (((S.src t x j).1.2:ℤ):ZMod 35) = -j.2 := by
      change ((0-(j.2.val:ℤ):ℤ):ZMod 35) = _
      simp
    have hl : (S.src t x j).2 S.row = (S.lowEquiv t).symm (-j.1.1) := by
      apply (S.lowEquiv t).injective
      rw [RingEquiv.apply_symm_apply,src_self]
      change S.lowEquiv t 0 - _ = _
      rw [map_zero,zero_sub]
    change S.usefulRead t (o.privateOutput (S.src t x j) S.row) + _ = _
    rw [hf,he,hl]
    rfl

end Rows
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
