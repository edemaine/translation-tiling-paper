import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerData
import TranslationTiling.FiniteCompiler.Effective.MarkerActivation
import TranslationTiling.FiniteCompiler.Effective.MarkerSeedRows

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open SharedCoordinates
open scoped Classical BigOperators

noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Other parts of the compiler can append rows while using the same
arithmetic and seed coordinates. -/
structure Frame (L : Layout I) where
  row : Row ↪ I
  low_eq : ∀ i, L.lowSize (row i) = lowSize i
  first_eq : ∀ i, L.firstSize (row i) = firstSize i
  second_eq : ∀ i, L.secondSize (row i) = secondSize i

def baseFrame : Frame layout where
  row := Function.Embedding.refl Row
  low_eq _ := rfl
  first_eq _ := rfl
  second_eq _ := rfl

def outputModuli (i : Ordinary) : List ℕ := shared i :: (blocks i).map Prod.fst

abbrev count (i : Ordinary) := (blocks i).length+1
instance (i : Ordinary) : NeZero (count i) := ⟨Nat.succ_ne_zero _⟩

def moduli (i : Ordinary) (j : ZMod (count i)) : ℕ := (outputModuli i).getD j.val 0

private theorem outputModuli_len (i : Ordinary) : (outputModuli i).length = count i := by
  simp [outputModuli]

private theorem moduli_mem (i : Ordinary) (j : ZMod (count i)) :
    moduli i j ∈ outputModuli i := by
  have h : j.val < (outputModuli i).length := by rw [outputModuli_len]; exact ZMod.val_lt j
  unfold moduli
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem outputModuli_facts (i : Ordinary) :
    (outputModuli i).Nodup ∧
      ∀ p ∈ outputModuli i, p.Prime ∧ ¬ p ∣ low i :=
  (by decide +kernel : ∀ i : Ordinary, (outputModuli i).Nodup ∧
    ∀ p ∈ outputModuli i, p.Prime ∧ ¬ p ∣ low i) i

theorem moduli_prime (i : Ordinary) (j : ZMod (count i)) : (moduli i j).Prime :=
  (outputModuli_facts i).2 _ (moduli_mem i j) |>.1

theorem moduli_coprime_low (i : Ordinary) (j : ZMod (count i)) :
    (low i).Coprime (moduli i j) :=
  ((moduli_prime i j).coprime_iff_not_dvd.mpr ((outputModuli_facts i).2 _ (moduli_mem i j)).2).symm

theorem moduli_pairwise (i : Ordinary) :
    Pairwise fun a b => (moduli i a).Coprime (moduli i b) := by
  intro a b hab
  apply (Nat.coprime_primes (moduli_prime i a) (moduli_prime i b)).mpr
  intro he
  apply hab
  apply ZMod.val_injective
  have ha : a.val < (outputModuli i).length := by rw [outputModuli_len]; exact ZMod.val_lt a
  have hb : b.val < (outputModuli i).length := by rw [outputModuli_len]; exact ZMod.val_lt b
  change (outputModuli i).getD a.val 0 = (outputModuli i).getD b.val 0 at he
  rw [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb] at he
  exact (List.Nodup.getElem_inj_iff (outputModuli_facts i).1).mp he

def labelIndex (i : Ordinary) (j : Label i) : ZMod (count i) := (j.val+1 : ℕ)

theorem labelIndex_val (i : Ordinary) (j : Label i) :
    (labelIndex i j).val = j.val+1 :=
  ZMod.val_natCast_of_lt (Nat.succ_lt_succ j.isLt)

theorem labelIndex_ne_zero (i : Ordinary) (j : Label i) : labelIndex i j ≠ 0 := by
  intro h
  have he := congrArg ZMod.val h
  rw [labelIndex_val,ZMod.val_zero] at he
  omega

theorem moduli_zero (i : Ordinary) : moduli i 0 = shared i := by
  simp [moduli,outputModuli]

theorem moduli_label (i : Ordinary) (j : Label i) :
    moduli i (labelIndex i j) = marker i j := by
  unfold moduli marker outputModuli
  rw [labelIndex_val,List.getD_cons_succ,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
  rw [List.getElem_map]

theorem labelIndex_surj (i : Ordinary) {j : ZMod (count i)} (h : j ≠ 0) :
    ∃ t : Label i, labelIndex i t = j := by
  have hp : j.val ≠ 0 := fun h' => h (ZMod.val_injective _ (h'.trans ZMod.val_zero.symm))
  have hl := ZMod.val_lt j
  change j.val < (blocks i).length+1 at hl
  refine ⟨⟨j.val-1,by omega⟩,ZMod.val_injective _ ?_⟩
  rw [labelIndex_val]
  change j.val-1+1 = j.val
  omega

private theorem moduli_prod (i : Ordinary) :
    (∏ j, moduli i j) = (outputModuli i).prod := by
  rw [← (ZMod.finEquiv (count i)).prod_comp (moduli i),← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp [outputModuli_len]
  · intro j hj hj'
    rw [List.getElem_ofFn]
    change (outputModuli i).getD j 0 = _
    rw [List.getD_eq_getElem _ _ hj']

namespace Frame

variable {L : Layout I} (F : Frame L)

def current (i : Ordinary) : I := F.row (ordinaryRow i)

def anchor (i : Ordinary) : I := F.current (owner i)

theorem current_low (i : Ordinary) : L.lowSize (F.current i) = low i :=
  (F.low_eq _).trans (low_ordinary i)

theorem anchor_first (i : Ordinary) : L.firstSize (F.anchor i) = shared i :=
  (F.first_eq _).trans (first_owner i)

theorem current_second (i : Ordinary) :
    L.secondSize (F.current i) = ((blocks i).map Prod.fst).prod :=
  (F.second_eq _).trans (second_ordinary i)

instance (i : Ordinary) : NeZero (L.firstSize (F.anchor i)) :=
  ⟨by rw [F.anchor_first]; exact (shared_prime i).ne_zero⟩

instance (i : Ordinary) : NeZero (L.secondSize (F.current i)) := ⟨by
  rw [current,F.second_eq _]
  exact (second_pos _).ne'⟩

private theorem pair_coprime (i : Ordinary) :
    (L.firstSize (F.anchor i)).Coprime (L.secondSize (F.current i)) := by
  rw [F.anchor_first,F.current_second]
  exact (by decide +kernel : ∀ i : Ordinary,
    (shared i).Coprime ((blocks i).map Prod.fst).prod) i

def valuesEquiv (i : Ordinary) :
    (ZMod (L.firstSize (F.anchor i)) × ZMod (L.secondSize (F.current i))) ≃+*
      SlotShift.Shift (moduli i) :=
  (ZMod.chineseRemainder (F.pair_coprime i)).symm.trans
    ((ZMod.ringEquivCongr (by rw [moduli_prod,outputModuli,List.prod_cons,
        F.anchor_first,F.current_second])).trans (ZMod.prodEquivPi _ (moduli_pairwise i)))

theorem valuesEquiv_diag (i : Ordinary) (n : ℕ) (j : ZMod (count i)) :
    F.valuesEquiv i (n,n) j = (n : ZMod (moduli i j)) := by
  exact congrFun (map_natCast (F.valuesEquiv i) n) j

def pair (i : Ordinary) : Factor L →+ ZMod (L.firstSize (F.anchor i)) × ZMod (L.secondSize (F.current i)) :=
  ((AddMonoidHom.fst ..).comp (privateUseful L (F.anchor i))).prod
    ((AddMonoidHom.snd ..).comp (privateUseful L (F.current i)))

def observe (i : Ordinary) : Factor L →+ SlotShift.Shift (moduli i) :=
  (F.valuesEquiv i).toAddMonoidHom.comp (F.pair i)

def read (i : Ordinary) : Read L (F.current i) (count i) where
  moduli := moduli i
  one_lt j := (moduli_prime i j).one_lt
  coprime := moduli_pairwise i
  low_coprime j := (F.current_low i).symm ▸ moduli_coprime_low i j
  observe := F.observe i
  decode_observe n j := F.valuesEquiv_diag i n j
  target x y := by
    let a := (F.valuesEquiv i).symm y.1
    let useA (j : I) : ZMod (L.firstSize j) := 0
    let useB (j : I) : ZMod (L.secondSize j) := 0
    let out : SharedCoordinates.Outputs L :=
      ⟨0,fun _ j => (Function.update useA (F.anchor i) a.1 j,
         Function.update useB (F.current i) a.2 j), fun _ => Function.update 0 (F.current i) y.2⟩
    let pt := SharedCoordinates.point L out x
    have hv : F.pair i pt.2 = a := by
      apply Prod.ext
      · exact Function.update_self (F.anchor i) a.1 useA
      · exact Function.update_self (F.current i) a.2 useB
    have ht : F.observe i pt.2 = y.1 :=
      (congrArg (F.valuesEquiv i) hv).trans ((F.valuesEquiv i).apply_symm_apply y.1)
    have hh : highCoordinate L (F.current i) pt = y.2 := by
      unfold pt
      rw [highCoordinate_point]
      exact Function.update_self ..
    exact ⟨pt,baseProjection_point L out x,Prod.ext ht hh⟩

theorem second_eq_prod (i : Ordinary) :
    (∏ j : Label i, marker i j) = L.secondSize (F.current i) := by
  rw [F.current_second,← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [marker]

theorem marker_dvd_second (i : Ordinary) (j : Label i) :
    marker i j ∣ L.secondSize (F.current i) := by
  rw [← F.second_eq_prod i]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

def markerProjection (i : Ordinary) (j : Label i) : Factor L →+ ZMod (marker i j) :=
  (ZMod.castHom (F.marker_dvd_second i j) _).toAddMonoidHom.comp
    ((AddMonoidHom.snd ..).comp (privateUseful L (F.current i)))

def sharedProjection (i : Ordinary) : Factor L →+ ZMod (shared i) :=
  (ZMod.ringEquivCongr (F.anchor_first i)).toAddMonoidHom.comp
    ((AddMonoidHom.fst ..).comp (privateUseful L (F.anchor i)))

theorem markerProjection_decode (i : Ordinary) (j : Label i) (n : ℕ) :
    F.markerProjection i j (SharedCoordinates.decode L n) = n := by
  change ZMod.castHom (F.marker_dvd_second i j) _ (n : ZMod (L.secondSize (F.current i))) = _
  exact map_natCast _ n

theorem sharedProjection_decode (i : Ordinary) (n : ℕ) :
    F.sharedProjection i (SharedCoordinates.decode L n) = n := by
  change ZMod.ringEquivCongr (F.anchor_first i) (n : ZMod (L.firstSize (F.anchor i))) = _
  exact map_natCast _ n

theorem valuesEquiv_of_pair (i : Ordinary) (u :
    ZMod (L.firstSize (F.anchor i)) × ZMod (L.secondSize (F.current i))) :
    ∃ n : ℕ, u = ((n : ZMod (L.firstSize (F.anchor i))),(n : ZMod (L.secondSize (F.current i)))) := by
  let e := ZMod.chineseRemainder (F.pair_coprime i)
  let n := (e.symm u).val
  have hn : e (n : ZMod (L.firstSize (F.anchor i) * L.secondSize (F.current i))) = u := by
    rw [show (n : ZMod (L.firstSize (F.anchor i) * L.secondSize (F.current i))) = e.symm u from
      ZMod.natCast_zmod_val _,e.apply_symm_apply]
  have he : e (n : ZMod (L.firstSize (F.anchor i) * L.secondSize (F.current i))) =
      ((n : ZMod (L.firstSize (F.anchor i))),(n : ZMod (L.secondSize (F.current i)))) :=
    map_natCast e n
  exact ⟨n,hn.symm.trans he⟩

theorem observe_zero (i : Ordinary) (v : Factor L) :
    ZMod.ringEquivCongr (moduli_zero i) (F.observe i v 0) = F.sharedProjection i v := by
  let u := F.pair i v
  obtain ⟨n,hn⟩ := F.valuesEquiv_of_pair i u
  change ZMod.ringEquivCongr (moduli_zero i) (F.valuesEquiv i u 0) =
    ZMod.ringEquivCongr (F.anchor_first i) u.1
  rw [hn,F.valuesEquiv_diag,map_natCast,map_natCast]

theorem observe_marker (i : Ordinary) (j : Label i) (v : Factor L) :
    ZMod.ringEquivCongr (moduli_label i j) (F.observe i v (labelIndex i j)) =
      F.markerProjection i j v := by
  let u := F.pair i v
  obtain ⟨n,hn⟩ := F.valuesEquiv_of_pair i u
  change ZMod.ringEquivCongr (moduli_label i j) (F.valuesEquiv i u (labelIndex i j)) =
    ZMod.castHom (F.marker_dvd_second i j) _ u.2
  rw [hn,F.valuesEquiv_diag,map_natCast,map_natCast]

def markerCRT (i : Ordinary) :
    ZMod (L.secondSize (F.current i)) ≃+* (∀ j : Label i, ZMod (marker i j)) := by
  have hp := F.second_eq_prod i
  have hc : Pairwise fun j k : Label i => (marker i j).Coprime (marker i k) := by
    intro a b h
    rw [← moduli_label i a,← moduli_label i b]
    apply moduli_pairwise
    intro he
    apply h
    apply Fin.ext
    have hh := congrArg ZMod.val he
    rw [labelIndex_val,labelIndex_val] at hh
    omega
  exact (ZMod.ringEquivCongr hp.symm).trans (ZMod.prodEquivPi _ hc)

theorem markerCRT_apply (i : Ordinary) (z : ZMod (L.secondSize (F.current i))) (j : Label i) :
    F.markerCRT i z j = ZMod.castHom (F.marker_dvd_second i j) _ z := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (n : ZMod (L.secondSize (F.current i))) = z :=
    ⟨z.val,ZMod.natCast_zmod_val z⟩
  rw [← hn,map_natCast,map_natCast]
  rfl

theorem marker_cast_jointly_injective (i : Ordinary) :
    Function.Injective (fun z : ZMod (L.secondSize (F.current i)) =>
      fun j : Label i => ZMod.castHom (F.marker_dvd_second i j) (ZMod (marker i j)) z) := by
  intro x y h
  apply (F.markerCRT i).injective
  funext j
  rw [F.markerCRT_apply,F.markerCRT_apply]
  exact congrFun h j

theorem valuesEquiv_second_congr (i : Ordinary) {u v : SlotShift.Shift (moduli i)}
    (h : ∀ j : Label i, u (labelIndex i j) = v (labelIndex i j)) :
    ((F.valuesEquiv i).symm u).2 = ((F.valuesEquiv i).symm v).2 := by
  apply F.marker_cast_jointly_injective i
  funext j
  let E := F.valuesEquiv i
  obtain ⟨a,ha⟩ := F.valuesEquiv_of_pair i (E.symm u)
  obtain ⟨b,hb⟩ := F.valuesEquiv_of_pair i (E.symm v)
  have hua : u (labelIndex i j) = (a : ZMod (moduli i (labelIndex i j))) := by
    rw [← E.apply_symm_apply u,ha,F.valuesEquiv_diag]
  have hvb : v (labelIndex i j) = (b : ZMod (moduli i (labelIndex i j))) := by
    rw [← E.apply_symm_apply v,hb,F.valuesEquiv_diag]
  change ZMod.castHom (F.marker_dvd_second i j) _ (E.symm u).2 =
    ZMod.castHom (F.marker_dvd_second i j) _ (E.symm v).2
  rw [ha,hb,map_natCast,map_natCast]
  simpa only [map_natCast] using congrArg (ZMod.ringEquivCongr (moduli_label i j))
    (hua.symm.trans ((h j).trans hvb))

def seedRows (otherLows : Fin 2 → List ℕ)
    (h : ∀ t r, r ∈ otherLows t ↔ ∃ j, j ≠ F.row (seedRow t) ∧ L.lowSize j = r) :
    SeedRows L where
  row := ⟨fun t => F.row (seedRow t), by
    intro x y he
    have := congrArg Fin.val (F.row.injective he)
    exact Fin.ext (by simpa [seedRow] using this)⟩
  low_eq t := (F.low_eq _).trans (by fin_cases t <;> rfl)
  first_eq t := (F.first_eq _).trans (by fin_cases t <;> rfl)
  second_eq t := (F.second_eq _).trans (by fin_cases t <;> rfl)
  otherLows := otherLows
  other_mem := h

end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
