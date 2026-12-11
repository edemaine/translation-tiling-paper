import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerDependence

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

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

def sharedSum (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    ZMod (shared i) :=
  ∑ j : Ordinary, if h : owner j = owner i then
      ZMod.ringEquivCongr ((moduli_zero j).trans
        ((owner_shared j).symm.trans ((congrArg shared h).trans (owner_shared i))))
        (F.contribution pick j x 0)
    else 0

def modelValues (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    SlotShift.Shift (moduli i) :=
  Function.update (F.contribution pick i x) 0
    ((ZMod.ringEquivCongr (moduli_zero i)).symm (F.sharedSum pick i x))

theorem modelValues_zero (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    ZMod.ringEquivCongr (moduli_zero i) (F.modelValues pick i x 0) = F.sharedSum pick i x := by
  simp [modelValues]

theorem modelValues_marker (pick : Picker) (i : Ordinary) (j : Label i)
    (x : SharedCoordinates.Base L) :
    F.modelValues pick i x (labelIndex i j) = F.contribution pick i x (labelIndex i j) :=
  Function.update_of_ne (labelIndex_ne_zero i j) ..

/-- The sum has one summand for each arithmetic row on the slope. -/
theorem sharedSum_sub (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    F.sharedSum pick i x =
      (∑ j ∈ Finset.univ.erase i, if h : owner j = owner i then
        ZMod.ringEquivCongr ((moduli_zero j).trans
          ((owner_shared j).symm.trans ((congrArg shared h).trans (owner_shared i))))
          (F.contribution pick j x 0) else 0) +
      ZMod.ringEquivCongr (moduli_zero i) (F.contribution pick i x 0) := by
  let f (j : Ordinary) : ZMod (shared i) :=
    if h : owner j = owner i then
      ZMod.ringEquivCongr ((moduli_zero j).trans
        ((owner_shared j).symm.trans ((congrArg shared h).trans (owner_shared i))))
        (F.contribution pick j x 0) else 0
  have he : f i = ZMod.ringEquivCongr (moduli_zero i) (F.contribution pick i x 0) := by
    simp [f]
  change (∑ j, f j) = (∑ j ∈ Finset.univ.erase i, f j) + _
  rw [← he]
  exact (Finset.sum_erase_add _ f (Finset.mem_univ i)).symm

theorem contribution_eq (pick : Picker) (i : Ordinary) (x y : SharedCoordinates.Base L)
    (hl : line i x.1 = line i y.1) (hu : x.2 (F.current i) = y.2 (F.current i)) :
    F.contribution pick i x = F.contribution pick i y := by
  exact congrArg₂ (F.rowContribution i) (congrArg (pick i) hl) hu

theorem model_observed_source (pick : Picker) (i : Ordinary) (x : SharedCoordinates.Base L) :
    ∃ b : SlotShift.Shift (moduli i), ∀ v : (F.read i).Input,
      F.modelValues pick i ((F.read i).source (slope i) x v) =
        b + F.contribution pick i ((F.read i).source (slope i) x v) := by
  let other : ZMod (shared i) := ∑ j ∈ Finset.univ.erase i, if h : owner j = owner i then
    ZMod.ringEquivCongr ((moduli_zero j).trans
      ((owner_shared j).symm.trans ((congrArg shared h).trans (owner_shared i))))
      (F.contribution pick j x 0) else 0
  refine ⟨MarkerShift.blockOutput 0 ((ZMod.ringEquivCongr (moduli_zero i)).symm other),?_⟩
  intro v
  let y := (F.read i).source (slope i) x v
  have hn (j : Ordinary) (hj : j ≠ i) (he : owner j = owner i) :
      F.contribution pick j y = F.contribution pick j x := by
    have hs : slope j = slope i := (owner_eq_iff j i).mp he
    apply F.contribution_eq
    · have h := (F.read i).source_line (slope i) x v
      simpa only [line,hs] using h
    · have hn : F.current j ≠ F.current i := fun h =>
        hj (Fin.ext (congrArg (fun k : Row => k.val) (F.row.injective h)))
      change Function.update x.2 (F.current i) (x.2 (F.current i)-v.1) (F.current j) = _
      exact Function.update_of_ne hn ..
  funext j
  by_cases hj : j = 0
  · subst j
    apply (ZMod.ringEquivCongr (moduli_zero i)).injective
    rw [F.modelValues_zero,F.sharedSum_sub]
    simp only [Pi.add_apply,MarkerShift.blockOutput,Function.update_self,map_add,RingEquiv.apply_symm_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    split
    · rename_i h
      rw [hn k (Finset.mem_erase.mp hk).1 h]
    · rfl
  · simp only [modelValues,Pi.add_apply,MarkerShift.blockOutput,Function.update_of_ne hj,
      Pi.zero_apply,zero_add]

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
    (i : Ordinary) (x : Plane) (j : Label i)
    (hc : ∀ y, F.observe i (SharedCoordinates.point L o y).2 = F.modelValues pick i y) :
    DigitActive
      (fun l : SharedCoordinates.Low L (F.current i) => F.markerProjection i j
        (SharedCoordinates.point L o (x,Function.update 0 (F.current i) l)).2) ⊤ ↔
      j = pick i (line i x) := by
  let k := pick i (line i x)
  let D := F.rowBlocks i k
  let e := ZMod.ringEquivCongr (moduli_label i j)
  have he (l : SharedCoordinates.Low L (F.current i)) :
      F.markerProjection i j (SharedCoordinates.point L o (x,Function.update 0 (F.current i) l)).2 =
        e (match D.decode l with
          | .inl (_,u) => MarkerShift.blockOutput 0 u (labelIndex i j)
          | .inr (_,u) => MarkerShift.blockOutput (labelIndex i k) u (labelIndex i j)) := by
    rw [← F.observe_marker,hc,F.modelValues_marker]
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
        F.markerProjection i j (SharedCoordinates.point L o (x,Function.update 0 (F.current i) l)).2 = 0 := by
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
      ((ZMod.ringEquivCongr (moduli_label i k)).injective h).symm

end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
