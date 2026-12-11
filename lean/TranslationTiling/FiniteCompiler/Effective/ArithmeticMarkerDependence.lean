import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerCRT
import TranslationTiling.FiniteCompiler.Effective.ArithmeticMarkerRead
import TranslationTiling.FiniteCompiler.Effective.SharedKernel
import TranslationTiling.FiniteCompiler.Effective.SlotInvariance

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers

open Compiler Compiler.Effective SharedCoordinates
open scoped Classical
noncomputable section

def line (i : Ordinary) (x : Plane) : ℤ := x.2+(slope i : ℤ)*x.1

theorem ordinary_toOrdinary (i : Row) (hi : i.val < 18) :
    ordinaryRow ⟨i.val,hi⟩ = i := Fin.ext rfl

abbrev Board := SharedCoordinates.Outputs layout
abbrev BoardBase := SharedCoordinates.Base layout

def boardSeeds : SeedRows layout :=
  baseFrame.seedRows (fun t => otherLows (seedRow t)) (fun t => otherLows_mem (seedRow t))

variable {I : Type*} [Fintype I] [DecidableEq I] {L : Layout I}
variable (F : Frame L)

namespace Frame

/-- An ordinary row's private output reads its markers and leaves the
coordinate shared along its slope free. Seed rows keep both coordinates. -/
def ownFirst (i : Row) : ℕ :=
  if i.val < 18 then 1 else L.firstSize (F.row i)

theorem ownFirst_dvd (i : Row) : F.ownFirst i ∣ L.firstSize (F.row i) := by
  unfold ownFirst
  split <;> simp

def ownPair (i : Row) :
    Factor L →+ ZMod (F.ownFirst i) × ZMod (L.secondSize (F.row i)) :=
  (((ZMod.castHom (F.ownFirst_dvd i) _).toAddMonoidHom.comp (AddMonoidHom.fst ..)).prod
    (AddMonoidHom.snd ..)).comp (privateUseful L (F.row i))

theorem ownPair_decode (i : Row) (n : ℕ) :
    F.ownPair i (SharedCoordinates.decode L n) = ((n : ZMod (F.ownFirst i)),(n : ZMod (L.secondSize (F.row i)))) := by
  rw [ownPair,AddMonoidHom.comp_apply,privateUseful_decode]
  exact Prod.ext (map_natCast (ZMod.castHom (F.ownFirst_dvd i) _) n) rfl

theorem pair_decode (i : Ordinary) (n : ℕ) :
    F.pair i (SharedCoordinates.decode L n) = ((n : ZMod (L.firstSize (F.anchor i))),(n : ZMod (L.secondSize (F.current i)))) :=
  rfl

def owned (o : SharedCoordinates.Outputs L) (i : Row) (x : SharedCoordinates.Base L) :=
  F.ownPair i (SharedCoordinates.point L o x).2

def Dependence (o : SharedCoordinates.Outputs L) : Prop :=
  (∀ (i : Row) j, j ≠ F.row i → ∀ x, F.owned o i (x-lowStep L j) = F.owned o i x) ∧
  (∀ (i : Ordinary) (x : SharedCoordinates.Base L),
    F.pair i (SharedCoordinates.point L o (x-(((1,-(slope i : ℤ)) : Plane),0))).2 =
      F.pair i (SharedCoordinates.point L o x).2) ∧
  (∀ (t : Fin 2) (x : SharedCoordinates.Base L),
    F.owned o (seedRow t) (x-(((35,0) : Plane),0)) = F.owned o (seedRow t) x) ∧
  (∀ (t : Fin 2) (x : SharedCoordinates.Base L),
    F.owned o (seedRow t) (x-(((0,35) : Plane),0)) = F.owned o (seedRow t) x)

def privateAt (o : SharedCoordinates.Outputs L) (x : Plane) (i : Row) (l : SharedCoordinates.Low L (F.row i)) :=
  F.owned o i (x,Function.update 0 (F.row i) l)

theorem owned_factors {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (i : Row)
    (x : SharedCoordinates.Base L) :
    F.owned o i x = F.privateAt o x.1 i (x.2 (F.row i)) :=
  factor_own_low L (F.owned o i) (F.row i) (fun j hj => h.1 i j hj) x.1 x.2

theorem pair_line {o : SharedCoordinates.Outputs L} (h : F.Dependence o) (i : Ordinary)
    (x y : Plane) (u : ∀ j, SharedCoordinates.Low L j)
    (he : x.2 + (slope i : ℤ)*x.1 = y.2 + (slope i : ℤ)*y.1) :
    F.pair i (SharedCoordinates.point L o (x,u)).2 =
      F.pair i (SharedCoordinates.point L o (y,u)).2 := by
  let f := fun z : SharedCoordinates.Base L => F.pair i (SharedCoordinates.point L o z).2
  change f (x,u) = f (y,u)
  rw [factor_line L f _ (h.2.1 i) x,factor_line L f _ (h.2.1 i) y,he]

theorem observed_source {o : SharedCoordinates.Outputs L} (h : F.Dependence o)
    (i : Ordinary) (x : SharedCoordinates.Base L) (v : (F.read i).Input) :
    F.observe i (SharedCoordinates.point L o ((F.read i).source (slope i) x v)).2 =
      F.observe i (SharedCoordinates.point L o (x.1,
        Function.update x.2 (F.current i) (x.2 (F.current i)-v.1))).2 := by
  let y := (F.read i).source (slope i) x v
  have hy : y.2 = Function.update x.2 (F.current i) (x.2 (F.current i)-v.1) := rfl
  change F.valuesEquiv i (F.pair i (SharedCoordinates.point L o (y.1,y.2)).2) = _
  rw [F.pair_line h i y.1 x.1 y.2 ((F.read i).source_line _ x v),hy]
  rfl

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

/-- A positive mask for one displacement and an arbitrary pair of observed
prime factors. -/
theorem numerical_invariance [NeZero (order L)] (crt : ZMod (order L) ≃+* Factor L)
    {a b : ℕ} (ψ : Factor L →+ ZMod a × ZMod b)
    (hψ : ∀ n : ℕ, ψ (SharedCoordinates.decode L n) = ((n : ZMod a),(n : ZMod b)))
    (rs : List ℕ) (hr : ∀ r, r ∈ rs ↔ ∃ i, L.lowSize i = r)
    (cs : CongruenceList) (h : Plane) (v : ∀ i, SharedCoordinates.Low L i)
    (hcs : ∀ c, c ∈ cs ↔ ∃ i, (L.lowSize i,(v i).val) = c)
    (o : SharedCoordinates.Outputs L) :
    Tiles ((invarianceCodes (order L) rs a b h cs).toFinset.image (SharedCoordinates.decodePoint L))
      (Set.range (SharedCoordinates.point L o)) ↔
      ∀ x : SharedCoordinates.Base L,
        ψ (SharedCoordinates.point L o (x-(h,v))).2 = ψ (SharedCoordinates.point L o x).2 := by
  apply tiles_invariance_iff (baseProjection L) (ψ.comp (AddMonoidHom.snd Plane (Factor L)))
    (SharedCoordinates.point L o) (baseProjection_point L o) (h,v)
  exact mem_decoded_invariance L crt ψ hψ rs hr cs h v hcs

end Frame
end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers
