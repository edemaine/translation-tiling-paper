import TranslationTiling.FiniteCompiler.Effective.RankedAxisDependence
import TranslationTiling.FiniteCompiler.SlotActivation

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m) (g : Bool) (d : Fin k)
variable (c : Fin m → RankedAxis.Cap)

abbrev AxisKey (m : ℕ) := Fin m × Bool
abbrev ObservationKey (m : ℕ) := Fin m × (Bool ⊕ RankedAxis.Marker)

def observes (c : Fin m → RankedAxis.Cap) (j : ObservationKey m) : Bool :=
  match j.2 with
  | .inl a => RankedAxis.selects (c j.1) a
  | .inr b => RankedAxis.readsMarker (c j.1) b

abbrev ActObservation (c : Fin m → RankedAxis.Cap) :=
  {j : ObservationKey m // observes c j = true}

abbrev ActAxis (c : Fin m → RankedAxis.Cap) :=
  {j : AxisKey m // RankedAxis.selects (c j.1) j.2 = true}

def selectedRows : Finset (RankedRow k m) :=
  Finset.univ.image fun a : ActAxis c => axisRow (g,d,a.val.1) a.val.2

def selectedEquiv : ActAxis c ≃ {i // i ∈ selectedRows g d c} :=
  Equiv.ofBijective (fun a => ⟨axisRow (g,d,a.val.1) a.val.2,
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩) ⟨by
      intro a b h
      apply Subtype.ext
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))
      exact Prod.ext (congrArg (fun i : WangSlot k m => i.2.2) h₁) h₂,
    by
      intro i
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp i.property
      exact ⟨a,Subtype.ext ha⟩⟩

def observationTag (g : Bool) (d : Fin k) (j : ObservationKey m) : RankedPrime k m :=
  match j.2 with
  | .inl a => .inr (g,j.1,a,false)
  | .inr b => .inl ((g,d,j.1),.inr b)

def observationSlot (g : Bool) (d : Fin k) (j : ObservationKey m) : Observation k m :=
  match j.2 with
  | .inl a => .inr (.inr (g,j.1,a,false))
  | .inr b => .inr (.inl ((g,d,j.1),b))

theorem observationSlot_injective : Function.Injective (observationSlot g d : ObservationKey m → _) := by
  rintro ⟨i,a | b⟩ ⟨j,e | f⟩ h <;> simp_all [observationSlot]

def observationRank (m : ℕ) : ObservationKey m ≃ Fin (m*7) :=
  (Equiv.prodCongr (.refl _) ((finTwoEquiv.symm.sumCongr (.refl _)).trans
    (finSumFinEquiv (m := 2) (n := 5)))).trans finProdFinEquiv

def observationSet : Finset (Fin (m*7)) :=
  Finset.univ.filter fun i => observes c ((observationRank m).symm i) = true

def observationEquiv : {i // i ∈ observationSet c} ≃ ActObservation c where
  toFun i := ⟨(observationRank m).symm i.val, (Finset.mem_filter.mp i.property).2⟩
  invFun j := ⟨observationRank m j.val, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa only [Equiv.symm_apply_apply] using j.property⟩⟩
  left_inv i := Subtype.ext ((observationRank m).apply_symm_apply i.val)
  right_inv j := Subtype.ext ((observationRank m).symm_apply_apply j.val)

def count (c : Fin m → RankedAxis.Cap) := (observationSet c).card

variable [NeZero (count c)]

def index : ZMod (count c) ≃ ActObservation c :=
  (ZMod.finEquiv _).symm.toEquiv.trans
    (((observationSet c).orderIsoOfFin rfl).toEquiv.trans (observationEquiv c))

def shiftModulus (j : ZMod (count c)) : ℕ :=
  s.prime (observationTag g d ((index c) j).val)

theorem shiftModulus_prime (j : ZMod (count c)) : (s.shiftModulus g d c j).Prime :=
  s.prime_isPrime _

instance shiftModulusNeZero (j : ZMod (count c)) : NeZero (s.shiftModulus g d c j) :=
  ⟨(s.shiftModulus_prime g d c j).ne_zero⟩

abbrev Shift := SlotShift.Shift (s.shiftModulus g d c)
abbrev LowShift := SlotHigh s.layout (selectedRows g d c)

def observationOfKey (j : ObservationKey m) :
    Factor s.layout →+ ZMod (s.prime (observationTag g d j)) :=
  match j with
  | ⟨i,.inl a⟩ => s.observeFallback (g,i,a,false)
  | ⟨i,.inr b⟩ => s.observeMarker (g,d,i) b

def projection : Factor s.layout →+ Shift s g d c :=
  AddMonoidHom.pi fun j => s.observationOfKey g d ((index c) j).val

theorem observeKeyType (j : ObservationKey m) :
    s.Observed (observationSlot g d j) = ZMod (s.prime (observationTag g d j)) := by
  rcases j with ⟨i,a | b⟩ <;> rfl

theorem observationOfKey_apply (j : ObservationKey m) (v : Factor s.layout) :
    s.observationOfKey g d j v =
      cast (s.observeKeyType g d j) (s.observe (observationSlot g d j) v) := by
  rcases j with ⟨i,a | b⟩ <;> rfl

theorem projection_target (x : SharedCoordinates.Base s.layout)
    (y : Shift s g d c × LowShift s g d c) :
    ∃ v : SharedCoordinates.Ambient s.layout, baseProjection s.layout v = x ∧
      (s.projection g d c v.2,fun i : {i // i ∈ selectedRows g d c} =>
        highCoordinate s.layout i v) = y := by
  let obs (j : ZMod (count c)) := observationSlot g d ((index c) j).val
  let ht (j : ZMod (count c)) : s.Observed (obs j) = ZMod (s.shiftModulus g d c j) :=
    s.observeKeyType g d ((index c) j).val
  have ho : Function.Injective obs :=
    (observationSlot_injective g d).comp
      (Subtype.val_injective.comp (index c).injective)
  let O (i : Observation k m) : s.Observed i :=
    if h : ∃ j, obs j = i then cast (congrArg s.Observed h.choose_spec) (cast (ht h.choose).symm (y.1 h.choose))
    else 0
  let H (i : RankedRow k m) : SharedCoordinates.Low s.layout i :=
    if h : i ∈ selectedRows g d c then y.2 ⟨i,h⟩ else 0
  have hO (j : ZMod (count c)) : O (obs j) = cast (ht j).symm (y.1 j) := by
    have hex : ∃ i, obs i = obs j := ⟨j,rfl⟩
    have he : hex.choose = j := ho hex.choose_spec
    unfold O
    rw [dif_pos hex]
    have hcast (i : ZMod (count c)) (hh : obs i = obs j) (he : i = j) :
        cast (congrArg s.Observed hh) (cast (ht i).symm (y.1 i)) = cast (ht j).symm (y.1 j) :=
      by subst i; rfl
    exact hcast _ hex.choose_spec he
  obtain ⟨v,hx,hy,hz⟩ := s.target x O H
  refine ⟨v,hx,Prod.ext (funext fun j => ?_) (funext fun i => ?_)⟩
  · change s.observationOfKey g d ((index c) j).val v.2 = y.1 j
    rw [s.observationOfKey_apply]
    have hh : s.observe (obs j) v.2 = cast (ht j).symm (y.1 j) :=
      (congrFun hy (obs j)).trans (hO j)
    change cast (ht j) (s.observe (obs j) v.2) = _
    rw [hh,cast_cast]
    rfl
  · change highCoordinate s.layout i.val v = y.2 i
    rw [hz]
    exact dif_pos i.property

abbrev LocalPrime (m : ℕ) :=
  (Fin m × (Bool ⊕ RankedAxis.Marker)) ⊕ (Fin m × Bool × Bool)

def localTag : LocalPrime m → RankedPrime k m
  | .inl (i,a) => .inl ((g,d,i),a)
  | .inr (i,a,b) => .inr (g,i,a,b)

def localModulus (j : LocalPrime m) := s.prime (localTag g d j)

def localOrder := ∏ j : LocalPrime m, s.localModulus g d j

instance localOrder_neZero : NeZero (s.localOrder g d) :=
  ⟨(Finset.prod_pos fun _ _ => (s.prime_isPrime _).pos).ne'⟩

def localCRT : ZMod (s.localOrder g d) ≃+* (∀ j : LocalPrime m, ZMod (s.localModulus g d j)) := by
  apply ZMod.prodEquivPi
  intro i j hij
  apply s.prime_coprime
  intro h
  apply hij
  rcases i with ⟨i,a⟩ | ⟨i,a,b⟩ <;> rcases j with ⟨j,a'⟩ | ⟨j,a',b'⟩ <;>
    simp_all [localTag]

def obsLocal (j : ObservationKey m) : LocalPrime m :=
  match j.2 with
  | .inl a => .inr (j.1,a,false)
  | .inr b => .inl (j.1,.inr b)

theorem obsLocal_eq (j : ObservationKey m) :
    localTag g d (obsLocal j) = observationTag g d j := by
  rcases j with ⟨i,a|b⟩ <;> rfl

theorem obsChange_modulus (j : ActObservation c) :
    s.shiftModulus g d c ((index c).symm j) = s.localModulus g d (obsLocal j.val) := by
  simp [shiftModulus,localModulus,obsLocal_eq]

def obsChange (z : Shift s g d c) (j : ActObservation c) :
    ZMod (s.localModulus g d (obsLocal j.val)) :=
  let i := (index c).symm j
  cast (congrArg ZMod (s.obsChange_modulus g d c j)) (z i - SlotShift.shift z i)

abbrev ShiftPair := LowShift s g d c × Shift s g d c

def residues (v : ShiftPair s g d c) : ∀ j : LocalPrime m, ZMod (s.localModulus g d j)
  | .inl (i,.inl a) =>
    if h : RankedAxis.selects (c i) a = true then
      show ZMod (s.low (g,d,i) a) from v.1 (selectedEquiv g d c ⟨(i,a),h⟩)
    else 0
  | .inl (i,.inr j) =>
    if h : observes c (i,.inr j) = true then s.obsChange g d c v.2 ⟨(i,.inr j),h⟩
    else 0
  | .inr (i,a,false) =>
    if h : observes c (i,.inl a) = true then s.obsChange g d c v.2 ⟨(i,.inl a),h⟩
    else 0
  | .inr (_,_,true) => 0

def offset (v : ShiftPair s g d c) : Plane :=
  let h : ℤ := ((s.localCRT g d).symm (s.residues g d c v)).val
  (h,-AxisParameters.slopeNumber g*h)

theorem offset_residue (v : ShiftPair s g d c) (j : LocalPrime m) :
    ((s.offset g d c v).1 : ZMod (s.localModulus g d j)) = s.residues g d c v j := by
  let x := (s.localCRT g d).symm (s.residues g d c v)
  change (((x.val : ℤ) : ZMod (s.localModulus g d j))) = _
  rw [Int.cast_natCast]
  have he := congrFun (map_natCast (s.localCRT g d) x.val) j
  rw [ZMod.natCast_zmod_val,(s.localCRT g d).apply_symm_apply] at he
  exact he.symm

theorem offset_low (v : ShiftPair s g d c) (a : ActAxis c) :
    ((s.offset g d c v).1 : SharedCoordinates.Low s.layout (selectedEquiv g d c a).val) =
      v.1 (selectedEquiv g d c a) := by
  obtain ⟨⟨i,e⟩,h⟩ := a
  change ((s.offset g d c v).1 : ZMod (s.low (g,d,i) e)) = _
  have he := s.offset_residue g d c v (.inl (i,.inl e))
  exact he.trans (dif_pos h)

theorem offset_otherFallback (v : ShiftPair s g d c) (i : Fin m) (a : Bool) :
    ((s.offset g d c v).1 : ZMod (s.fallback (g,i,a,true))) = 0 :=
  s.offset_residue g d c v (.inr (i,a,true))

theorem offset_unobserved (v : ShiftPair s g d c) (i : Fin m) (j : RankedAxis.Marker)
    (h : observes c (i,.inr j) = false) :
    ((s.offset g d c v).1 : ZMod (s.marker (g,d,i) j)) = 0 := by
  have he := s.offset_residue g d c v (.inl (i,.inr j))
  exact he.trans (dif_neg (by rw [h]; decide))

theorem residue_observed (v : ShiftPair s g d c) (j : ActObservation c) :
    s.residues g d c v (obsLocal j.val) = s.obsChange g d c v.2 j := by
  rcases j with ⟨⟨i,a | b⟩,hh⟩ <;> exact dif_pos hh

theorem offset_observed (v : ShiftPair s g d c) (j : ZMod (count c)) :
    ((s.offset g d c v).1 : ZMod (s.shiftModulus g d c j)) = v.2 j-SlotShift.shift v.2 j := by
  let a := (index c) j
  have he := (s.offset_residue g d c v (obsLocal a.val)).trans (s.residue_observed g d c v a)
  have hm : s.localModulus g d (obsLocal a.val) = s.shiftModulus g d c j :=
    congrArg s.prime (obsLocal_eq g d a.val)
  have hh (z : ℕ) (e : z = s.shiftModulus g d c j) :
      cast (congrArg ZMod e) ((s.offset g d c v).1 : ZMod z) =
        ((s.offset g d c v).1 : ZMod (s.shiftModulus g d c j)) := by cases e; rfl
  rw [← hh _ hm,he]
  unfold obsChange
  dsimp only
  have hx (i : ZMod (count c)) (hi : i = j)
      (hmod : s.shiftModulus g d c i = s.localModulus g d (obsLocal a.val)) :
      cast (congrArg ZMod hm) (cast (congrArg ZMod hmod) (v.2 i-SlotShift.shift v.2 i)) =
        v.2 j-SlotShift.shift v.2 j := by
    subst i
    rw [cast_cast]
    rfl
  exact hx _ ((index c).symm_apply_apply j) (s.obsChange_modulus g d c a)

theorem offset_injective :
    Function.Injective (fun v : ShiftPair s g d c => (s.offset g d c v,SlotShift.shift v.2)) := by
  intro u v h
  have he : s.offset g d c u = s.offset g d c v := congrArg Prod.fst h
  have hs : SlotShift.shift u.2 = SlotShift.shift v.2 := congrArg Prod.snd h
  apply Prod.ext
  · funext i
    obtain ⟨a,rfl⟩ := (selectedEquiv g d c).surjective i
    rw [← s.offset_low g d c u a, ← s.offset_low g d c v a,he]
  · funext j
    have hh := (s.offset_observed g d c u j).symm.trans
      ((congrArg (fun p : Plane => (p.1 : ZMod (s.shiftModulus g d c j))) he).trans
        (s.offset_observed g d c v j))
    rw [congrFun hs j] at hh
    exact sub_left_inj.mp hh

def mask : Finset (SharedCoordinates.Ambient s.layout) :=
  selectedSlotTile s.layout (selectedRows g d c) (s.projection g d c) (s.offset g d c)

theorem mask_iff (o : SharedCoordinates.Outputs s.layout) :
    Tiles (s.mask g d c) (Set.range (SharedCoordinates.point s.layout o)) ↔
      ∀ x, Function.Bijective (fun v =>
        let u := slotActivationSource s.layout (selectedRows g d c) (s.offset g d c v) x
        (s.projection g d c (SharedCoordinates.point s.layout o u).2 + SlotShift.shift v.2,
          fun i : {j // j ∈ selectedRows g d c} => o.high u i)) :=
  selectedSlotTile_iff_of_pair s.layout (selectedRows g d c) (s.projection g d c)
    (s.offset g d c) (s.offset_injective g d c) o (s.projection_target g d c)

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
