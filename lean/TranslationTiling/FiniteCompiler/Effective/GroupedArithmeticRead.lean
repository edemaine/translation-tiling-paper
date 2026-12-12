import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticData
import TranslationTiling.FiniteCompiler.Effective.MarkerActivation

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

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

theorem moduli_prod (i : Ordinary) :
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


abbrev Useful (i : Ordinary) := ZMod (L.firstSize (F.anchor i)) × ZMod (L.secondSize (F.anchor i))

theorem moduli_dvd_first (i : Ordinary) :
    moduli i 0 ∣ L.firstSize (F.anchor i) := by rw [moduli_zero,F.anchor_first]

theorem moduli_dvd_second (i : Ordinary) (j : ZMod (count i)) (hj : j ≠ 0) :
    moduli i j ∣ L.secondSize (F.anchor i) := by
  rw [anchor,current,F.second_eq,← show layout.secondSize (ordinaryRow (owner i)) = secondSize (ordinaryRow (owner i)) from rfl,second_owner]
  obtain ⟨b,rfl⟩ := labelIndex_surj i hj
  rw [moduli_label,← owner_marker i b]
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨_,List.getElem_mem (ownerLabel i b).isLt,rfl⟩

def usefulRead (i : Ordinary) : F.Useful i →+ SlotShift.Shift (moduli i) :=
  AddMonoidHom.pi fun j =>
    if h : j = 0 then
      (ZMod.castHom (h.symm ▸ F.moduli_dvd_first i) _).toAddMonoidHom.comp (AddMonoidHom.fst ..)
    else
      (ZMod.castHom (F.moduli_dvd_second i j h) _).toAddMonoidHom.comp (AddMonoidHom.snd ..)

theorem usefulRead_diag (i : Ordinary) (n : ℕ) (j : ZMod (count i)) :
    F.usefulRead i (n,n) j = n := by
  by_cases h : j = 0 <;> simp [usefulRead,h]

def observe (i : Ordinary) : Factor L →+ SlotShift.Shift (moduli i) :=
  (F.usefulRead i).comp (privateUseful L (F.anchor i))

theorem observe_decode (i : Ordinary) (n : ℕ) (j : ZMod (count i)) :
    F.observe i (SharedCoordinates.decode L n) j = n := F.usefulRead_diag i n j

def read (i : Ordinary) : Read L (F.current i) (count i) where
  moduli := moduli i
  one_lt j := (moduli_prime i j).one_lt
  coprime := moduli_pairwise i
  low_coprime j := (F.current_low i).symm ▸ moduli_coprime_low i j
  observe := F.observe i
  decode_observe := F.observe_decode i
  target x y := by
    let E := ZMod.prodEquivPi _ (moduli_pairwise i)
    haveI (j : ZMod (count i)) : NeZero (moduli i j) := ⟨(moduli_prime i j).ne_zero⟩
    haveI : NeZero (∏ j, moduli i j) := ⟨(Finset.prod_pos fun j _ => (moduli_prime i j).pos).ne'⟩
    let n := (E.symm y.1).val
    let o : SharedCoordinates.Outputs L := ⟨0,fun _ _ => (n,n),
      fun _ => Function.update 0 (F.current i) y.2⟩
    refine ⟨SharedCoordinates.point L o x, baseProjection_point L o x,Prod.ext ?_ ?_⟩
    · funext j
      change F.usefulRead i (n,n) j = _
      rw [F.usefulRead_diag]
      have h : E (n : ZMod (∏ j, moduli i j)) = y.1 := by
        rw [show (n : ZMod (∏ j, moduli i j)) = E.symm y.1 from ZMod.natCast_zmod_val _,E.apply_symm_apply]
      exact (congrFun (map_natCast E n) j).symm.trans (congrFun h j)
    · rw [highCoordinate_point]
      exact Function.update_self ..

def markerProjection (i : Ordinary) (j : Label i) : Factor L →+ ZMod (marker i j) :=
  (ZMod.ringEquivCongr (moduli_label i j)).toAddMonoidHom.comp
    ((Pi.evalAddMonoidHom _ (labelIndex i j)).comp (F.observe i))

theorem observe_marker (i : Ordinary) (j : Label i) (v : Factor L) :
    ZMod.ringEquivCongr (moduli_label i j) (F.observe i v (labelIndex i j)) =
      F.markerProjection i j v := rfl

theorem markerProjection_decode (i : Ordinary) (j : Label i) (n : ℕ) :
    F.markerProjection i j (SharedCoordinates.decode L n) = n := by
  rw [← F.observe_marker,F.observe_decode,map_natCast]

end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
