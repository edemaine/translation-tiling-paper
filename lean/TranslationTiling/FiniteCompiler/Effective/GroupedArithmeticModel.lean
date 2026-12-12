import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticDependence

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 3000000

abbrev Picker := ∀ i : Ordinary, ℤ → Label i


namespace Frame

variable {I : Type*} [Fintype I] [DecidableEq I] {L : Layout I}
variable (F : Frame L)

def rowBlocks (i : Ordinary) (j : Label i) :
    LabeledBlocks (SharedCoordinates.Low L (F.current i)) (Fin (counts i j).1)
      (Fin (counts i j).2) (moduli i 0) (moduli i (labelIndex i j)) := by
  haveI (u : ZMod (count i)) : NeZero (moduli i u) := ⟨(moduli_prime i u).ne_zero⟩
  apply LabeledBlocks.digit
  rw [F.current_low,moduli_zero,moduli_label]
  exact (blocks_spec i j).2.2

def rowContribution (i : Ordinary) (j : Label i) (l : SharedCoordinates.Low L (F.current i)) :
    SlotShift.Shift (moduli i) :=
  match (F.rowBlocks i j).decode l with
  | .inl (_,y) => MarkerShift.blockOutput 0 y
  | .inr (_,y) => MarkerShift.blockOutput (labelIndex i j) y

def contribution (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    SlotShift.Shift (moduli i) :=
  F.rowContribution i (pick i (line i x.1)) (x.2 (F.current i))


/-- A simultaneous integer representative for one row's contribution. -/
def contributionCode (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) : ℕ :=
  ((F.read i).outputCRT.symm (F.contribution pick i x)).val

theorem contributionCode_spec (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L)
    (j : ZMod (count i)) :
    ((F.contributionCode pick i x : ℕ) : ZMod (moduli i j)) = F.contribution pick i x j := by
  let E := (F.read i).outputCRT
  have h : E (F.contributionCode pick i x : ZMod (F.read i).moduliList.prod) = F.contribution pick i x := by
    rw [show (F.contributionCode pick i x : ZMod (F.read i).moduliList.prod) =
      E.symm (F.contribution pick i x) from ZMod.natCast_zmod_val _]
    exact E.apply_symm_apply _
  exact (congrFun (map_natCast E _) j).symm.trans (congrFun h j)

/-- Only values modulo a group's physical primes are stored. Different integer lifts of
a mod-5 contribution may affect the two extra mod-7 coordinates by an arbitrary translation. -/
def groupCode (pick : Picker) (a : Row) (x : SharedCoordinates.Base L) : ℕ :=
  ∑ i : Ordinary, if ordinaryRow (owner i) = a then F.contributionCode pick i x else 0

def otherCode (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, if ordinaryRow (owner j) = ordinaryRow (owner i)
    then F.contributionCode pick j x else 0

theorem groupCode_split (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    F.groupCode pick (ordinaryRow (owner i)) x = F.otherCode pick i x + F.contributionCode pick i x := by
  let f (j : Ordinary) := if ordinaryRow (owner j) = ordinaryRow (owner i) then F.contributionCode pick j x else 0
  change (∑ j, f j) = (∑ j ∈ Finset.univ.erase i, f j) + _
  simpa only [f,if_true] using (Finset.sum_erase_add _ f (Finset.mem_univ i)).symm

def modelValues (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) : SlotShift.Shift (moduli i) :=
  fun _ => F.groupCode pick (ordinaryRow (owner i)) x

theorem otherCode_congr (pick : Picker) (i : Ordinary) {x y : SharedCoordinates.Base L}
    (hl : line i x.1 = line i y.1)
    (hu : ∀ j : Ordinary, j ≠ i → owner j = owner i → x.2 (F.current j) = y.2 (F.current j)) :
    F.otherCode pick i x = F.otherCode pick i y := by
  apply Finset.sum_congr rfl
  intro j hj
  split
  · rename_i he
    have ho : owner j = owner i := Fin.ext (congrArg (fun t : Row => t.val) he)
    have hs := (owner_eq_iff j i).mp ho
    have hc : F.contribution pick j x = F.contribution pick j y := by
      apply congrArg₂ (F.rowContribution j)
      · apply congrArg (pick j)
        simpa only [line,hs] using hl
      · exact hu j (Finset.mem_erase.mp hj).1 ho
    exact congrArg (fun v => ((F.read j).outputCRT.symm v).val) hc
  · rfl

theorem current_inj : Function.Injective F.current := fun _ _ e => Fin.ext (congrArg (fun t : Row => t.val) (F.row.injective e))

theorem modelValues_split (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    F.modelValues pick i x = (fun j => (F.otherCode pick i x : ZMod (moduli i j))) + F.contribution pick i x := by
  funext j
  change (F.groupCode pick (ordinaryRow (owner i)) x : ZMod (moduli i j)) = _ + _
  rw [F.groupCode_split,Nat.cast_add,F.contributionCode_spec]

theorem model_observed_source (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    ∃ b : SlotShift.Shift (moduli i), ∀ v : (F.read i).Input,
      F.modelValues pick i ((F.read i).source (slope i) x v) =
        b + F.contribution pick i ((F.read i).source (slope i) x v) := by
  refine ⟨fun _ => F.otherCode pick i x,?_⟩
  intro v
  rw [F.modelValues_split]
  have h := F.otherCode_congr pick i ((F.read i).source_line (slope i) x v)
    (fun j hj _ => Function.update_of_ne (F.current_inj.ne hj) ..)
  rw [h]
def rowHigh (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :=
  (F.rowBlocks i (pick i (line i x.1))).T x.1.1 (x.2 (F.current i))

theorem model_activation [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    (pick : Picker) (i : Ordinary) (o : SharedCoordinates.Outputs L)
    (hc : ∀ x, F.observe i (SharedCoordinates.point L o x).2 = F.modelValues pick i x)
    (hh : ∀ x, o.high x (F.current i) = F.rowHigh pick i x) :
    Tiles (((F.read i).codes (slope i)).toFinset.image (SharedCoordinates.decodePoint L))
      (Set.range (SharedCoordinates.point L o)) := by
  apply (F.read i).codes_of_blocks crt _ o
  intro x
  obtain ⟨b,hb⟩ := F.model_observed_source pick i x
  let j := pick i (line i x.1)
  refine ⟨labelIndex i j,Fin (counts i j).1,Fin (counts i j).2,F.rowBlocks i j,b,?_,?_⟩
  · intro v
    let y := (F.read i).source (slope i) x v
    refine ((hc y).trans (hb v)).trans ?_
    have hl : line i y.1 = line i x.1 := (F.read i).source_line _ x v
    have hlow : y.2 (F.current i) = x.2 (F.current i)-v.1 :=
      Function.update_self ..
    have hc' : F.contribution pick i y = F.rowContribution i j (x.2 (F.current i)-v.1) :=
      congrArg₂ (F.rowContribution i) (congrArg (pick i) hl) hlow
    rw [hc']
    unfold rowContribution
    cases (F.rowBlocks i j).decode (x.2 (F.current i)-v.1) <;> rfl
  · intro v
    let y := (F.read i).source (slope i) x v
    have hl : line i y.1 = line i x.1 := (F.read i).source_line _ x v
    have hlow : y.2 (F.current i) = x.2 (F.current i)-v.1 :=
      Function.update_self ..
    change o.high y (F.current i) = _
    rw [hh,rowHigh,hl,hlow]
    rfl

theorem model_marker_active (pick : Picker) (o : SharedCoordinates.Outputs L)
    (i : Ordinary) (x : Plane) (u₀ : ∀ t, SharedCoordinates.Low L t) (j : Label i)
    (hc : ∀ y, F.observe i (SharedCoordinates.point L o y).2 = F.modelValues pick i y) :
    DigitActive
      (fun l : SharedCoordinates.Low L (F.current i) => F.markerProjection i j
        (SharedCoordinates.point L o (x,Function.update u₀ (F.current i) l)).2) ⊤ ↔
      j = pick i (line i x) := by
  let k := pick i (line i x)
  let D := F.rowBlocks i k
  let e := ZMod.ringEquivCongr (moduli_label i j)
  let c := F.otherCode pick i (x,u₀)
  have hc' (l : SharedCoordinates.Low L (F.current i)) :
      F.otherCode pick i (x,Function.update u₀ (F.current i) l) = c :=
    F.otherCode_congr pick i rfl (fun t ht _ => Function.update_of_ne (F.current_inj.ne ht) ..)
  have he (l : SharedCoordinates.Low L (F.current i)) :
      F.markerProjection i j (SharedCoordinates.point L o (x,Function.update u₀ (F.current i) l)).2 =
        (c : ZMod (marker i j)) + e (match D.decode l with
          | .inl (_,u) => MarkerShift.blockOutput 0 u (labelIndex i j)
          | .inr (_,u) => MarkerShift.blockOutput (labelIndex i k) u (labelIndex i j)) := by
    rw [← F.observe_marker,hc,F.modelValues_split]
    simp only [Pi.add_apply,hc',map_add,map_natCast]
    congr 1
    simp only [contribution,Function.update_self,e,k]
    unfold rowContribution
    cases (F.rowBlocks i (pick i (line i x))).decode l <;> rfl
  have hinj : Function.Injective (labelIndex i) := by
    intro a b hab
    apply Fin.ext
    have hp := congrArg ZMod.val hab
    rw [labelIndex_val,labelIndex_val] at hp
    omega
  constructor
  · rintro ⟨u,v,_,hn⟩
    by_contra hj
    apply hn
    have hidx : labelIndex i j ≠ labelIndex i k := fun h => hj (hinj h)
    have hz (l : SharedCoordinates.Low L (F.current i)) :
        F.markerProjection i j (SharedCoordinates.point L o (x,Function.update u₀ (F.current i) l)).2 = (c : ZMod (marker i j)) := by
      rw [he]
      cases h : D.decode l with
      | inl u => simp [MarkerShift.blockOutput,labelIndex_ne_zero i j]
      | inr u => simp [MarkerShift.blockOutput,hidx]
    exact (hz u).trans (hz v).symm
  · intro hj
    change j = k at hj
    subst j
    let a : Fin (counts i k).2 := ⟨0,(blocks_spec i k).2.1⟩
    refine ⟨D.decode.symm (.inr (a,0)),D.decode.symm (.inr (a,1)),AddSubgroup.mem_top _,?_⟩
    dsimp only
    rw [he,he,D.decode.apply_symm_apply,D.decode.apply_symm_apply]
    simp only [MarkerShift.blockOutput,Function.update_self]
    intro h
    haveI : Fact ((moduli i (labelIndex i k)).Prime) := ⟨moduli_prime _ _⟩
    exact (one_ne_zero (α := ZMod (moduli i (labelIndex i k))))
      ((ZMod.ringEquivCongr (moduli_label i k)).injective (add_left_cancel h)).symm


end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
