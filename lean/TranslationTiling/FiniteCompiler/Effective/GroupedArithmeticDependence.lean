import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticRead
import TranslationTiling.FiniteCompiler.SelectedLowDependence

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open SharedCoordinates
open scoped Classical
noncomputable section

set_option maxHeartbeats 2500000

def line (i : Ordinary) (x : Plane) : ℤ := x.2 + (slope i : ℤ) * x.1

/-- Physical row containing the useful coordinates read by a logical row. -/
def storage (i : Row) : Row :=
  if h : i.val < 18 then ordinaryRow (owner ⟨i.val,h⟩) else i

@[simp] theorem storage_ordinary (i : Ordinary) : storage (ordinaryRow i) = ordinaryRow (owner i) := by
  simp [storage,ordinaryRow,i.isLt]

@[simp] theorem storage_seed (t : Fin 2) : storage (seedRow t) = seedRow t := by
  fin_cases t <;> rfl

theorem eq_of_storage_seed (i : Row) (t : Fin 2) (h : storage i = seedRow t) : i = seedRow t :=
  (by decide +kernel : ∀ i : Row, ∀ t : Fin 2, storage i = seedRow t → i = seedRow t) i t h

abbrev Board := SharedCoordinates.Outputs layout
abbrev BoardBase := SharedCoordinates.Base layout

namespace Frame
variable {I : Type*} [Fintype I] [DecidableEq I] {L : Layout I} (F : Frame L)

def group (i : Row) : Set I := {j | ∃ k : Row, storage k = storage i ∧ F.row k = j}

def owned (o : SharedCoordinates.Outputs L) (i : Row) (x : SharedCoordinates.Base L) :=
  o.privateOutput x (F.row (storage i))

theorem owned_eq_at {o : SharedCoordinates.Outputs L} (i r : Row) (e : storage i = r)
    (x y : SharedCoordinates.Base L) : F.owned o i x = F.owned o i y ↔
    o.privateOutput x (F.row r) = o.privateOutput y (F.row r) := by
  subst r; rfl

def Dependence (o : SharedCoordinates.Outputs L) : Prop :=
  (∀ (i : Row) j, j ∉ F.group i → ∀ x, F.owned o i (x-lowStep L j) = F.owned o i x) ∧
  (∀ (i : Ordinary) x, F.owned o (ordinaryRow i) (x-(((1,-(slope i : ℤ)) : Plane),0)) =
    F.owned o (ordinaryRow i) x) ∧
  (∀ (t : Fin 2) x, F.owned o (seedRow t) (x-(((1,0) : Plane),0)) = F.owned o (seedRow t) x) ∧
  (∀ (t : Fin 2) x, F.owned o (seedRow t) (x-(((0,35) : Plane),0)) = F.owned o (seedRow t) x)

theorem owned_factors {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (i : Row)
    (x : Plane) (u v : ∀ j, SharedCoordinates.Low L j)
    (hv : ∀ j ∈ F.group i, u j = v j) :
    F.owned o i (x,u) = F.owned o i (x,v) :=
  factor_selected_lows L _ (F.group i) (h.1 i) x u v hv

theorem group_line {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (i : Ordinary)
    (x y : Plane) (u : ∀ j, SharedCoordinates.Low L j) (he : line i x = line i y) :
    F.owned o (ordinaryRow i) (x,u) = F.owned o (ordinaryRow i) (y,u) := by
  calc
    _ = F.owned o (ordinaryRow i) ((0,line i x),u) := factor_line L _ _ (h.2.1 i) x u
    _ = F.owned o (ordinaryRow i) ((0,line i y),u) := by rw [he]
    _ = _ := (factor_line L _ _ (h.2.1 i) y u).symm

theorem observed_source {o : SharedCoordinates.Outputs L} (h : F.Dependence o)
    (i : Ordinary) (x : SharedCoordinates.Base L) (v : (F.read i).Input) :
    F.observe i (SharedCoordinates.point L o ((F.read i).source (slope i) x v)).2 =
      F.observe i (SharedCoordinates.point L o (x.1,
        Function.update x.2 (F.current i) (x.2 (F.current i)-v.1))).2 := by
  let y := (F.read i).source (slope i) x v
  have hp := F.group_line h i y.1 x.1 y.2 ((F.read i).source_line _ x v)
  exact congrArg (F.usefulRead i) ((F.owned_eq_at _ _ (storage_ordinary i) _ _).mp hp)

theorem exists_marker_active [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (i : Ordinary) (x : Plane)
    (ht : Tiles (((F.read i).codes (slope i)).toFinset.image (SharedCoordinates.decodePoint L))
      (Set.range (SharedCoordinates.point L o))) :
    ∃ j : Label i, DigitActive
      (fun l : SharedCoordinates.Low L (F.current i) => F.markerProjection i j
        (SharedCoordinates.point L o (x,Function.update 0 (F.current i) l)).2) ⊤ := by
  let c (l : SharedCoordinates.Low L (F.current i)) :=
    F.observe i (SharedCoordinates.point L o (x,Function.update 0 (F.current i) (-l))).2
  have hc (v : (F.read i).Input) :=
    F.observed_source h i (x,0) v
  have hd : ¬ (F.read i).moduli 0 ∣ L.lowSize (F.current i) := by
    change ¬ moduli i 0 ∣ L.lowSize (F.current i)
    rw [F.current_low,moduli_zero]
    exact (Nat.Prime.coprime_iff_not_dvd (shared_prime i)).mp
      (by simpa [moduli_zero] using (moduli_coprime_low i 0).symm)
  obtain ⟨j,hj,hc'⟩ := (F.read i).exists_nonconstant crt (slope i) o (x,0) c
    (by
      intro v
      change F.observe i (SharedCoordinates.point L o ((F.read i).source (slope i) (x,0) v)).2 = c v.1
      simpa only [c,Prod.snd,Pi.zero_apply,zero_sub] using hc v) hd ht
  obtain ⟨a,rfl⟩ := labelIndex_surj i hj
  refine ⟨a,?_⟩
  by_contra! hn
  apply hc'
  refine ⟨c 0 (labelIndex i a),fun l => ?_⟩
  apply (ZMod.ringEquivCongr (moduli_label i a)).injective
  simp only [c,observe_marker]
  exact (not_digitActive_iff _ _).mp hn (-l) (-0) (AddSubgroup.mem_top _)

end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
