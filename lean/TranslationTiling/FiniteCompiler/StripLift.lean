import TranslationTiling.Compiler.EffectiveLattice
import TranslationTiling.Compiler.ClosedGeometryBound
import TranslationTiling.Rails.Strips

namespace TranslationTiling.Compiler.StripLift
open Rails Rails.Strips
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The horizontal supports of the cyclic test tiles. -/
def TestSupport (H : ℕ) (p : Plane) : Prop :=
  p.1.natAbs≤H ∧ (p.2.natAbs≤175 ∨ ∃ s : ℕ, s≤16 ∧ p.2=-(s:ℤ)*p.1)

def TestSupportAt (M : ℕ) (H : ℕ → ℕ) (p : Plane) : Prop :=
  (p.1.natAbs≤H 0 ∧ p.2.natAbs≤M) ∨
    ∃ s : ℕ, s<17 ∧ p.1.natAbs≤H s ∧ p.2=-(s:ℤ)*p.1

private theorem localHopFrom {X : Tile 3}
    (hlocal : ∀ x y : ℤ, x.natAbs≤465 → y.natAbs≤400 → Rails.point x y 0∈X)
    (B : ℕ) (u v : Lattice 3) (hx : (u 0-v 0).natAbs≤465)
    (hy : (u 1-v 1).natAbs≤400) (hz : (v 2-u 2).natAbs≤B) :
    SlotAssembly.Hop X B u v := by
  refine ⟨hz,hlocal _ _ hx hy,hlocal _ _ ?_ ?_⟩
  · rwa [show v 0-u 0=-(u 0-v 0) by ring,Int.natAbs_neg]
  · rwa [show v 1-u 1=-(u 1-v 1) by ring,Int.natAbs_neg]

-- The main body and the two possible frames admit representatives whose
-- transverse coordinates agree for small slopes and differ by at most 3s-9.
private def representative (s : ℕ) (i : Fin 3) : Plane :=
  (![ (53, if s = 0 then 0 else 4-(s:ℤ)),
       (52, if s = 0 then 0 else 4),
       (55, if s = 0 then 0 else max (-5) (4-3*(s:ℤ))) ] : Fin 3 → Plane) i

private theorem representative_zero_y (i : Fin 3) : (representative 0 i).2 = 0 := by
  revert i
  decide +kernel

private def repHeight (i : Fin 3) : ℕ := if i = 0 then 0 else 1

private def frameKind (u : Lattice 3) : Fin 3 := if u=0 then 2 else 1

private theorem representative_bounds {s : ℕ} (hs : s < 17) (i : Fin 3) :
    52 ≤ (representative s i).1 ∧ (representative s i).1 ≤ 55 ∧
      ((representative s i).2).natAbs ≤ 12 := by
  revert i
  interval_cases s <;> decide +kernel

private theorem representative_transverse {s : ℕ} (hs : s < 17) (i j : Fin 3) :
    ((representative s i).2-(representative s j).2+
      (s:ℤ)*((representative s i).1-(representative s j).1)).natAbs ≤
        if s=0 then 0 else max s (3*s-9) := by
  revert i j
  interval_cases s <;> decide +kernel

private def slopeSign (s : ℤ) : ℤ := if s<0 then -1 else 1

private def signedRep (s : ℤ) (i : Fin 3) : Plane :=
  ((representative s.natAbs i).1, slopeSign s * (representative s.natAbs i).2)

private theorem signedRep_abs (s : ℤ) (i : Fin 3) :
    ((signedRep s i).2).natAbs = ((representative s.natAbs i).2).natAbs := by
  unfold signedRep slopeSign
  split <;> simp

private theorem signedRep_bounds {s : ℤ} (hs : s.natAbs < 17) (i : Fin 3) :
    52 ≤ (signedRep s i).1 ∧ (signedRep s i).1 ≤ 55 ∧ ((signedRep s i).2).natAbs ≤ 12 := by
  rw [signedRep_abs]
  exact representative_bounds hs i

private theorem signedRep_transverse {s : ℤ} (hs : s.natAbs < 17) (i j : Fin 3) :
    ((signedRep s i).2-(signedRep s j).2+s*((signedRep s i).1-(signedRep s j).1)).natAbs ≤
      max s.natAbs (3*s.natAbs-9) := by
  have h := representative_transverse hs i j
  split_ifs at h with h₀
  · have hs0 : s=0 := by omega
    simp [hs0,signedRep,representative_zero_y]
  · unfold signedRep slopeSign
    split_ifs with hn
    · have hss : s=-(s.natAbs:ℤ) := by omega
      have he : -1*(representative s.natAbs i).2- -1*(representative s.natAbs j).2+
          s*((representative s.natAbs i).1-(representative s.natAbs j).1) =
          -((representative s.natAbs i).2-(representative s.natAbs j).2
            +(s.natAbs:ℤ)*((representative s.natAbs i).1-(representative s.natAbs j).1)) := by
        linear_combination (hss*((representative s.natAbs i).1-(representative s.natAbs j).1))
      rw [he,Int.natAbs_neg]
      exact h
    · have hss : (s.natAbs:ℤ)=s := by omega
      simpa only [one_mul,hss] using h

private def localPoint (Q : ℕ) (s : ℤ) (i : Fin 3) : Lattice 3 :=
  Rails.point (signedRep s i).1 (signedRep s i).2 (201*(repHeight i:ℤ)*Q)

private theorem local_body (Q : ℕ) (s : ℤ) (j : ℕ) (hs : s.natAbs < 17) (hj : j = 4 ∨ j = 5) :
    localPoint Q s 0 ∈ MSS.component Q j := by
  apply Finset.mem_union_left
  apply Finset.mem_sdiff.mpr
  have h := (signedRep_bounds hs 0).2.2
  have hx : (signedRep s 0).1 = 53 := rfl
  constructor
  · apply Finset.mem_union_left
    refine Finset.mem_sdiff.mpr ⟨(MSS.mem_box_iff _ _).mpr ?_,?_⟩
    · intro i
      fin_cases i <;> simp [localPoint, Rails.point, repHeight, hx] <;> omega
    · intro hm
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hi
      have hvx := (MSS.mem_box_iff _ _).mp (Finset.mem_sdiff.mp hv).1 0
      have hex := congrArg (fun p : Lattice 3 => p 0) he
      fin_cases i <;> simp [localPoint, Rails.point, MSS.marker, hx] at hex hvx <;> omega
  · intro hm
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
    have hvx := (MSS.mem_box_iff _ _).mp (Finset.mem_sdiff.mp hv).1 0
    have hex := congrArg (fun p : Lattice 3 => p 0) he
    rcases hj with rfl | rfl <;> simp [localPoint, Rails.point, MSS.marker, hx] at hvx hex <;> omega

private theorem local_frame (Q : ℕ) (s : ℤ) (hs : s.natAbs < 17) (b : Bool) :
    localPoint Q s (if b then 2 else 1) ∈ MSS.component Q (if b then 5 else 4) := by
  have h4 : -4 ≤ (signedRep s 1).2 ∧ (signedRep s 1).2 ≤ 4 := by
    have hh : ((signedRep s 1).2).natAbs≤4 := by simp [signedRep_abs,representative]; split <;> omega
    omega
  have h5 : -5 ≤ (signedRep s 2).2 ∧ (signedRep s 2).2 ≤ 5 := by
    have hh : ((signedRep s 2).2).natAbs≤5 := by
      rw [signedRep_abs]
      change (if s.natAbs=0 then 0 else max (-5 : ℤ) (4-3*(s.natAbs:ℤ))).natAbs ≤ 5
      split
      · decide
      · rw [max_def]
        split <;> omega
    omega
  have hpoints :
      Rails.point 4 (signedRep s 1).2 0 ∈ MSS.frame 4 ∧
      Rails.point (-5) (signedRep s 2).2 0 ∈ MSS.frame 5 := by
    constructor <;> apply Finset.mem_sdiff.mpr <;> constructor
    · apply (MSS.mem_box_iff _ _).mpr
      intro i; fin_cases i <;> simp [Rails.point] <;> omega
    · intro h
      have hh := (MSS.mem_box_iff _ _).mp h 0
      simp [Rails.point] at hh
    · apply (MSS.mem_box_iff _ _).mpr
      intro i; fin_cases i <;> simp [Rails.point] <;> omega
    · intro h
      have hh := (MSS.mem_box_iff _ _).mp h 0
      simp [Rails.point] at hh
  cases b
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨_,hpoints.1,?_⟩
    ext i; fin_cases i <;> simp [localPoint, signedRep, representative, Rails.point, repHeight, MSS.kernelStep, MSS.marker]
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨_,hpoints.2,?_⟩
    ext i; fin_cases i <;> simp [localPoint, signedRep, representative, Rails.point, repHeight, MSS.kernelStep, MSS.marker]

private theorem local_part (Q : ℕ) (s : ℤ) (u : Lattice 3) (hs : s.natAbs < 17) (i : Fin 3)
    (hi : i = 0 ∨ i = frameKind u) : localPoint Q s i ∈ LatticeGeometry.part Q u := by
  rcases hi with rfl | rfl
  · by_cases h : u = 0
    · simpa [LatticeGeometry.part,h] using local_body Q s 5 hs (Or.inr rfl)
    · simpa [LatticeGeometry.part,h] using local_body Q s 4 hs (Or.inl rfl)
  · by_cases h : u = 0
    · simpa [LatticeGeometry.part,frameKind,h] using local_frame Q s hs true
    · simpa [LatticeGeometry.part,frameKind,h] using local_frame Q s hs false

-- A cube only needs a local hop to the representative of its own body or frame.
private theorem part_near (Q : ℕ) (u w : Lattice 3) (hw : w ∈ LatticeGeometry.part Q u) :
    ∃ i : Fin 3, (i = 0 ∨ i = frameKind u) ∧
      (w 0-localPoint Q 0 i 0).natAbs≤465 ∧
      (w 1-localPoint Q 0 i 1).natAbs≤400 ∧
      (localPoint Q 0 i 2-w 2).natAbs≤401 := by
  let j := if u=0 then 5 else 4
  have hw' : w ∈ MSS.component Q j := by
    by_cases h : u=0 <;> simpa [j,LatticeGeometry.part,h] using hw
  rcases Finset.mem_union.mp hw' with h | h
  · have hb := (Finset.mem_sdiff.mp h).1
    obtain ⟨k,hk⟩ := MSS.baseShape_bounds w hb
    have hx := hk 0
    have hy := Size.mss_base_coordinate_bound hb 1
    have hz := Size.mss_base_coordinate_bound hb 2
    refine ⟨0,Or.inl rfl,?_,?_,?_⟩
    · change (w 0-53).natAbs≤465
      fin_cases k <;> simp [MSS.bodyCenter,MSS.bodyRadius] at hx <;> omega
    · change (w 1-0).natAbs≤400
      simpa using hy
    · simp [localPoint,Rails.point,repHeight]
      omega
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have hb := (MSS.mem_box_iff _ _).mp (Finset.mem_sdiff.mp hv).1
    refine ⟨frameKind u,Or.inr rfl,?_,?_,?_⟩
    all_goals
      have hx := hb 0
      have hy := hb 1
      have hz := hb 2
      by_cases h : u=0 <;>
        simp [j,h,frameKind,localPoint,signedRep,representative,repHeight,MSS.marker,MSS.kernelStep,
          Rails.point,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul] at hx hy hz ⊢ <;> omega

private def lifted (d : CyclicTileData) : Finset (Lattice 3) :=
  CyclicQuotient.representatives d.1
    ((cyclicTileSet d.1 d.2).image (fun f => f-cyclicPoint d.1 (d.2.headD ((0,0),0))))

private theorem integer_mem (d : CyclicTileData) (hQ : 0<d.1) (v : Lattice 3) :
    v∈integerTile d ↔ v∈LatticeGeometry.assembled d.1 (lifted d) := by
  rw [←List.mem_toFinset,integerTile_toFinset,latticeRepresentatives_toFinset d.1 hQ]
  rfl

private theorem lifted_coords (d : CyclicTileData) (hQ : 0<d.1) {u : Lattice 3}
    (hu : u∈lifted d) :
    ∃ f∈d.2, u 0=f.1.1-(d.2.headD ((0,0),0)).1.1 ∧
      u 1=f.1.2-(d.2.headD ((0,0),0)).1.2 ∧ 0≤u 2 ∧ u 2<d.1 := by
  letI : NeZero d.1 := ⟨hQ.ne'⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hg
  let y := ((cyclicPoint d.1 f - cyclicPoint d.1 (d.2.headD ((0,0),0))).2).val
  refine ⟨f,List.mem_toFinset.mp hf,rfl,rfl,?_,?_⟩
  · change 0≤(y:ℤ)
    positivity
  · change (y:ℤ)<d.1
    exact_mod_cast ZMod.val_lt ((cyclicPoint d.1 f - cyclicPoint d.1 (d.2.headD ((0,0),0))).2)

private theorem progression (d : CyclicTileData) (U : ℕ) (hU : 0<U) (hQ : 0<d.1)
    (hc : HasColumn d U) :
    ∃ s : ℕ, s<U ∧ ∀ z : ℕ, z<d.1 → z%U=s →
      Rails.point (-(d.2.headD ((0,0),0)).1.1) (-(d.2.headD ((0,0),0)).1.2) z∈lifted d := by
  letI : NeZero d.1 := ⟨hQ.ne'⟩
  obtain ⟨c,hc⟩ := hc
  let f₀ := cyclicPoint d.1 (d.2.headD ((0,0),0))
  let t := (c-f₀.2).val
  refine ⟨t%U,Nat.mod_lt _ hU,fun z hz hr => ?_⟩
  have he₀ : (z:ℤ)=(t:ℤ)+(U:ℤ)*((z/U:ℕ)-(t/U:ℕ) : ℤ) := by
    have hz' : ((z%U:ℕ):ℤ)+(U:ℤ)*(z/U:ℕ)=z := by exact_mod_cast Nat.mod_add_div z U
    have ht' : ((t%U:ℕ):ℤ)+(U:ℤ)*(t/U:ℕ)=t := by exact_mod_cast Nat.mod_add_div t U
    rw [hr] at hz'
    rw [mul_sub]
    linarith
  let k : ℤ := (z/U:ℕ)-(t/U:ℕ)
  have hcast : (z:ZMod d.1)=c-f₀.2+((U:ℤ)*k : ℤ) := by
    have he := congrArg (fun x : ℤ => (x:ZMod d.1)) he₀
    simpa only [Int.cast_natCast,Int.cast_add,ZMod.natCast_zmod_val,t,k] using he
  have hmem : ((0:Plane),c+((U:ℤ)*k:ℤ))-f₀ ∈
      (cyclicTileSet d.1 d.2).image (fun f => f-f₀) := Finset.mem_image.mpr ⟨_,hc k,rfl⟩
  have hm : CyclicQuotient.lift d.1 (((0:Plane),c+((U:ℤ)*k:ℤ))-f₀)∈lifted d :=
    CyclicQuotient.lift_mem_representatives d.1 hmem
  have hmod : (c+((U:ℤ)*k:ℤ)-f₀.2 : ZMod d.1)=(z:ZMod d.1) := by rw [hcast]; abel
  have he : CyclicQuotient.lift d.1 (((0:Plane),c+((U:ℤ)*k:ℤ))-f₀)=
      Rails.point (-(d.2.headD ((0,0),0)).1.1) (-(d.2.headD ((0,0),0)).1.2) z := by
    ext i
    fin_cases i
    · change 0-(d.2.headD ((0,0),0)).1.1=_
      simp [Rails.point]
    · change 0-(d.2.headD ((0,0),0)).1.2=_
      simp [Rails.point]
    · change (((c+((U:ℤ)*k:ℤ)-f₀.2 : ZMod d.1).val:ℕ):ℤ)=(z:ℤ)
      rw [hmod,ZMod.val_natCast,Nat.mod_eq_of_lt hz]
  rwa [he] at hm

def OrientedSupport (M : ℕ) (H : ℕ → ℕ) (slope : ℕ → ℤ) (p : Plane) : Prop :=
  ∃ s<17, p.1.natAbs≤H s ∧ (p.2+slope s*p.1).natAbs ≤ (if s=0 then M else 0)

theorem orientedSupport_standard {M : ℕ} {H : ℕ → ℕ} {p : Plane}
    (h : TestSupportAt M H p) : OrientedSupport M H (fun s => s) p := by
  rcases h with ⟨hx,hy⟩|⟨s,hs,hx,hy⟩
  · exact ⟨0,by decide,hx,by simpa using hy⟩
  · exact ⟨s,hs,hx,by rw [hy,show -(s:ℤ)*p.1+s*p.1=0 by ring]; simp⟩

theorem connectedAtOriented (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ)
    (slope : ℕ → ℤ) (W : ℕ → ℕ)
    (hS : ∀ s<17, (slope s).natAbs<17)
    (hW : ∀ s<17, max (slope s).natAbs (3*(slope s).natAbs-9) +
      201*(if s=0 then M else 0) ≤ W s)
    (X : Tile 3) [NeZero X.length] (hX : SlotAssembly.Valid X)
    (hpath : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hlocal : ∀ x y : ℤ, x.natAbs≤465 → y.natAbs≤400 → Rails.point x y 0∈X)
    (hlong : ∀ s<17, ∀ x y : ℤ, x.natAbs≤radius (H s) →
      (y+slope s*x).natAbs≤W s →
      (∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) → Rails.point x y 0∈X) (U : ℕ)
    (hQ : 0<d.1) (count : ℕ) (hcount : 0<count) (sampleHeight : Fin count → ℕ)
    (hheight : ∀ k, sampleHeight k<2*d.1)
    (hsample : ∀ k, Rails.point (-(d.2.headD ((0,0),0)).1.1)
        (-(d.2.headD ((0,0),0)).1.2) (sampleHeight k%d.1:ℕ)∈lifted d)
    (hgap : ∀ k l, l.val=k.val+1 → ((sampleHeight l:ℤ)-sampleHeight k).natAbs≤U)
    (hnear : ∀ z<2*d.1, ∃ k, ((sampleHeight k:ℤ)-z).natAbs≤U)
    (hsup : ∀ f∈d.2, OrientedSupport M H slope f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) X (railHeight U)) := by
  let E := integerTile d
  let head := d.2.headD ((0,0),0)
  let Rel (u v : Lattice 3) := u∈E ∧ v∈E ∧ SlotAssembly.Hop X (railHeight U) u v
  let liftedPoint (u : Lattice 3) (s : ℤ) (i : Fin 3) :=
    LatticeGeometry.scaleHom u + localPoint d.1 s i
  have inTile {u : Lattice 3} (hu : u ∈ lifted d) {s : ℤ} (hs : s.natAbs < 17)
      {i : Fin 3} (hi : i=0 ∨ i=frameKind u) : liftedPoint u s i ∈ E := by
    apply (integer_mem d hQ _).mpr
    exact (LatticeGeometry.mem_assembled _ _ _).mpr ⟨u,hu,_,local_part d.1 s u hs i hi,rfl⟩
  have coords (u : Lattice 3) (s : ℤ) (i : Fin 3) :
      liftedPoint u s i 0 = 201*u 0+(signedRep s i).1 ∧
      liftedPoint u s i 1 = 201*u 1+(signedRep s i).2 ∧
      liftedPoint u s i 2 = 201*(u 2+(repHeight i:ℤ)*d.1) := by
    refine ⟨?_,?_,?_⟩
    · change 201*u 0+(signedRep s i).1=_
      rfl
    · change 201*u 1+(signedRep s i).2=_
      rfl
    · change 201*u 2+201*(repHeight i:ℤ)*d.1=_
      ring
  have localHop {u : Lattice 3} (hu : u∈lifted d) {i : Fin 3}
      (hi : i=0 ∨ i=frameKind u) {s : ℤ} (hs : s.natAbs<17) :
      Rel (liftedPoint u s i) (liftedPoint u 0 i) := by
    refine ⟨inTile hu hs hi,inTile hu (by decide) hi,?_⟩
    obtain ⟨hx,hy,hz⟩ := coords u s i
    obtain ⟨hx',hy',hz'⟩ := coords u 0 i
    obtain ⟨ha,hb,hc⟩ := signedRep_bounds hs i
    obtain ⟨ha',hb',hc'⟩ := signedRep_bounds (by decide : (0:ℤ).natAbs<17) i
    apply localHopFrom hlocal (railHeight U)
    · rw [hx,hx']
      omega
    · rw [hy,hy']
      omega
    · rw [hz,hz',sub_self,Int.natAbs_zero]
      exact Nat.zero_le _
  let source (k : Fin count) := Rails.point (-head.1.1) (-head.1.2) (sampleHeight k%d.1:ℕ)
  let kind (k : Fin count) := if sampleHeight k<d.1 then 0 else frameKind (source k)
  have kkind (k : Fin count) : kind k=0 ∨ kind k=frameKind (source k) := by
    unfold kind
    split <;> simp
  have aheight (k : Fin count) :
      source k 2+(repHeight (kind k):ℤ)*d.1=sampleHeight k := by
    change ((sampleHeight k%d.1:ℕ):ℤ)+(repHeight (kind k):ℤ)*d.1=sampleHeight k
    by_cases h : sampleHeight k<d.1
    · have hk : kind k=0 := if_pos h
      rw [Nat.mod_eq_of_lt h,hk]
      simp [repHeight]
    · have he : sampleHeight k/d.1=1 := by
        apply Nat.div_eq_of_lt_le <;> have := hheight k <;> omega
      have hmod : sampleHeight k%d.1+d.1=sampleHeight k := by
        simpa [he] using Nat.mod_add_div (sampleHeight k) d.1
      have hcast : ((sampleHeight k%d.1:ℕ):ℤ)+d.1=sampleHeight k := by exact_mod_cast hmod
      have hh : repHeight (kind k)=1 := by
        simp only [kind,if_neg h]
        unfold frameKind
        split <;> decide
      simpa only [hh,Nat.cast_one,one_mul] using hcast
  let a (k : Fin count) := liftedPoint (source k) 0 (kind k)
  have anchor_step (k l : Fin count) (hkl : l.val=k.val+1) : Rel (a k) (a l) := by
    refine ⟨inTile (hsample k) (by decide) (kkind k),inTile (hsample l) (by decide) (kkind l),?_⟩
    obtain ⟨hx,hy,hz⟩ := coords (source k) 0 (kind k)
    obtain ⟨hx',hy',hz'⟩ := coords (source l) 0 (kind l)
    obtain ⟨ha,hb,hc⟩ := signedRep_bounds (by decide : (0:ℤ).natAbs<17) (kind k)
    obtain ⟨ha',hb',hc'⟩ := signedRep_bounds (by decide : (0:ℤ).natAbs<17) (kind l)
    apply localHopFrom hlocal (railHeight U)
    · change (liftedPoint (source k) 0 (kind k) 0-liftedPoint (source l) 0 (kind l) 0).natAbs≤_
      rw [hx,hx']
      simp [source,Rails.point]
      omega
    · change (liftedPoint (source k) 0 (kind k) 1-liftedPoint (source l) 0 (kind l) 1).natAbs≤_
      simp only [hy,hy',signedRep,Int.natAbs_zero,representative_zero_y,mul_zero,add_zero]
      change (201*(-head.1.2)-201*(-head.1.2)).natAbs≤_
      simp
    · change (liftedPoint (source l) 0 (kind l) 2-liftedPoint (source k) 0 (kind k) 2).natAbs≤_
      rw [hz,hz',aheight,aheight,←mul_sub,Int.natAbs_mul]
      exact (Nat.mul_le_mul_left 201 (hgap k l hkl)).trans (by simp [railHeight])
  have attach {v : Lattice 3} (hv : v∈E) : ∃ k, Relation.ReflTransGen Rel v (a k) := by
    obtain ⟨u,hu,w,hw,rfl⟩ := (LatticeGeometry.mem_assembled _ _ _).mp ((integer_mem d hQ v).mp hv)
    obtain ⟨f,hf,hx,hy,hz,hz'⟩ := lifted_coords d hQ hu
    obtain ⟨i,hi,hwx,hwy,hwz⟩ := part_near d.1 u w hw
    let z : ℕ := (u 2).toNat+(repHeight i)*d.1
    have hzcast : (z:ℤ)=u 2+(repHeight i:ℤ)*d.1 := by simp [z,Int.toNat_of_nonneg hz]
    have hzlt : z<2*d.1 := by
      have hi' : repHeight i=0 ∨ repHeight i=1 := by unfold repHeight; split <;> simp
      rcases hi' with e|e <;> simp [z,e] <;> omega
    obtain ⟨k,hkz⟩ := hnear z hzlt
    obtain ⟨s,hs,hxbound,hline⟩ := hsup f hf
    have hSlope := hS s hs
    have local0 : Rel (LatticeGeometry.scaleHom u+w) (liftedPoint u 0 i) := by
      refine ⟨hv,inTile hu (by decide) hi,?_⟩
      apply localHopFrom hlocal (railHeight U)
      · change (_ + w 0-(_ + localPoint d.1 0 i 0)).natAbs≤_
        rw [add_sub_add_left_eq_sub]
        omega
      · change (_ + w 1-(_ + localPoint d.1 0 i 1)).natAbs≤_
        rw [add_sub_add_left_eq_sub]
        omega
      · change (_ + localPoint d.1 0 i 2-(_ + w 2)).natAbs≤_
        rw [add_sub_add_left_eq_sub]
        unfold railHeight
        omega
    have main : Rel (liftedPoint u (slope s) i) (liftedPoint (source k) (slope s) (kind k)) := by
      refine ⟨inTile hu hSlope hi,inTile (hsample k) hSlope (kkind k),?_⟩
      obtain ⟨hx1,hy1,hz1⟩ := coords u (slope s) i
      obtain ⟨hx2,hy2,hz2⟩ := coords (source k) (slope s) (kind k)
      have xdiff : liftedPoint u (slope s) i 0-liftedPoint (source k) (slope s) (kind k) 0 =
          201*f.1.1+((signedRep (slope s) i).1-(signedRep (slope s) (kind k)).1) := by
        rw [hx1,hx2,hx]
        simp [source,head,Rails.point]
        <;> ring
      have ydiff : liftedPoint u (slope s) i 1-liftedPoint (source k) (slope s) (kind k) 1 =
          201*f.1.2+((signedRep (slope s) i).2-(signedRep (slope s) (kind k)).2) := by
        rw [hy1,hy2,hy]
        simp [source,head,Rails.point]
        <;> ring
      have hnormal := signedRep_transverse hSlope i (kind k)
      have hm : ∃ j c : ℤ, c.natAbs≤3 ∧
          liftedPoint u (slope s) i 0-liftedPoint (source k) (slope s) (kind k) 0=201*j+c := by
        rw [xdiff]
        exact ⟨f.1.1,_,by
          obtain ⟨h1,h2,_⟩ := signedRep_bounds hSlope i
          obtain ⟨h3,h4,_⟩ := signedRep_bounds hSlope (kind k)
          omega,rfl⟩
      have hx : (liftedPoint u (slope s) i 0-liftedPoint (source k) (slope s) (kind k) 0).natAbs≤radius (H s) := by
        rw [xdiff]
        obtain ⟨h1,h2,_⟩ := signedRep_bounds hSlope i
        obtain ⟨h3,h4,_⟩ := signedRep_bounds hSlope (kind k)
        apply (Int.natAbs_add_le _ _).trans
        rw [Int.natAbs_mul]
        change 201*f.1.1.natAbs+_≤_
        unfold radius
        omega
      have hy : (liftedPoint u (slope s) i 1-liftedPoint (source k) (slope s) (kind k) 1+
          slope s*(liftedPoint u (slope s) i 0-liftedPoint (source k) (slope s) (kind k) 0)).natAbs≤W s := by
        rw [xdiff,ydiff]
        have he : 201*f.1.2+((signedRep (slope s) i).2-(signedRep (slope s) (kind k)).2) +
            slope s*(201*f.1.1+((signedRep (slope s) i).1-(signedRep (slope s) (kind k)).1)) =
            201*(f.1.2+slope s*f.1.1) +
              ((signedRep (slope s) i).2-(signedRep (slope s) (kind k)).2+
                slope s*((signedRep (slope s) i).1-(signedRep (slope s) (kind k)).1)) := by ring
        rw [he]
        apply (Int.natAbs_add_le _ _).trans
        rw [Int.natAbs_mul]
        exact (Nat.add_le_add (Nat.mul_le_mul_left 201 hline) hnormal).trans (by
          rw [add_comm]; exact hW s hs)
      refine ⟨?_,hlong s hs _ _ hx hy hm,hlong s hs _ _ ?_ ?_ ?_⟩
      · rw [hz2,aheight,hz1,←hzcast,←mul_sub,Int.natAbs_mul]
        exact (Nat.mul_le_mul_left 201 hkz).trans (by simp [railHeight])
      · rw [←Int.natAbs_neg]
        convert hx using 2 <;> ring
      · rw [←Int.natAbs_neg]
        convert hy using 2 <;> ring
      · rcases hm with ⟨a,c,hc,he⟩
        refine ⟨-a,-c,by simpa using hc,?_⟩
        linarith
    have hop := localHop hu hi hSlope
    exact ⟨k,(((Relation.ReflTransGen.single local0).tail
      ⟨hop.2.1,hop.1,hop.2.2.symm⟩).tail main).tail
      (localHop (hsample k) (kkind k) hSlope)⟩
  apply SlotAssembly.connected X hX E (railHeight U) hpath
  change ∀ u∈E, ∀ v∈E, Relation.ReflTransGen Rel u v
  intro u hu v hv
  have hSym : Symmetric Rel := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  have rev {u v : Lattice 3} (h : Relation.ReflTransGen Rel u v) : Relation.ReflTransGen Rel v u := by
    induction h with
    | refl => exact .refl
    | tail _ hh ih => exact (Relation.ReflTransGen.single (hSym hh)).trans ih
  have chain (k : Fin count) : Relation.ReflTransGen Rel (a ⟨0,by omega⟩) (a k) := by
    induction heq : k.val using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases hz : k.val=0
      · have he : k=⟨0,by omega⟩ := Fin.ext hz
        rw [he]
      · let k' : Fin count := ⟨k.val-1,by omega⟩
        have h' : k'.val<n := by dsimp [k']; omega
        exact (ih _ h' k' rfl).tail (anchor_step k' k (by dsimp [k']; omega))
  obtain ⟨k,hk⟩ := attach hu
  obtain ⟨l,hl⟩ := attach hv
  exact hk.trans ((rev (chain k)).trans ((chain l).trans (rev hl)))


theorem connectedAtUsing (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ)
    (X : Tile 3) [NeZero X.length] (hX : SlotAssembly.Valid X)
    (hpath : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hlocal : ∀ x y : ℤ, x.natAbs≤465 → y.natAbs≤400 → Rails.point x y 0∈X)
    (hlong : ∀ s<17, ∀ x y : ℤ, x.natAbs≤radius (H s) →
      (y+(s:ℤ)*x).natAbs≤narrowWidth M s →
      (∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) → Rails.point x y 0∈X) (U : ℕ)
    (hQ : 0<d.1) (count : ℕ) (hcount : 0<count) (sampleHeight : Fin count → ℕ)
    (hheight : ∀ k, sampleHeight k<2*d.1)
    (hsample : ∀ k, Rails.point (-(d.2.headD ((0,0),0)).1.1)
        (-(d.2.headD ((0,0),0)).1.2) (sampleHeight k%d.1:ℕ)∈lifted d)
    (hgap : ∀ k l, l.val=k.val+1 → ((sampleHeight l:ℤ)-sampleHeight k).natAbs≤U)
    (hnear : ∀ z<2*d.1, ∃ k, ((sampleHeight k:ℤ)-z).natAbs≤U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) X (railHeight U)) := by
  have hW (s : ℕ) (_ : s<17) :
      max ((s:ℤ).natAbs) (3*(s:ℤ).natAbs-9) + 201*(if s=0 then M else 0) ≤ narrowWidth M s := by
    by_cases hs : s=0 <;> simp [narrowWidth,hs]
  exact connectedAtOriented d M H (fun s => s) (narrowWidth M) (by simpa) hW X hX hpath hlocal hlong
    U hQ count hcount sampleHeight hheight hsample hgap hnear (fun f hf => orientedSupport_standard (hsup f hf))

theorem connectedAtWith (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ) (W : ℕ → ℕ) (hW : ∀ s, narrowWidth M s ≤ W s) (U : ℕ)
    (hQ : 0<d.1) (count : ℕ) (hcount : 0<count) (sampleHeight : Fin count → ℕ)
    (hheight : ∀ k, sampleHeight k<2*d.1)
    (hsample : ∀ k, Rails.point (-(d.2.headD ((0,0),0)).1.1)
        (-(d.2.headD ((0,0),0)).1.2) (sampleHeight k%d.1:ℕ)∈lifted d)
    (hgap : ∀ k l, l.val=k.val+1 → ((sampleHeight l:ℤ)-sampleHeight k).natAbs≤U)
    (hnear : ∀ z<2*d.1, ∃ k, ((sampleHeight k:ℤ)-z).natAbs≤U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) (slotsWith W H) (railHeight U)) := by
  apply connectedAtUsing d M H (slotsWith W H) (validWith W H)
    (pathWith W H (fun s => (le_narrowWidth M s).trans (hW s))) _ _ U hQ count hcount
    sampleHeight hheight hsample hgap hnear hsup
  · intro x y hx hy
    apply (mem_slotsWith W H _).mpr
    refine ⟨0,by decide,rfl,?_,?_⟩
    · change x.natAbs ≤ radius (H 0)
      exact hx.trans (by unfold radius; omega)
    · have hw : 201*M+400≤W 0 := by simpa [narrowWidth] using hW 0
      change (y+(0:ℤ)*x).natAbs ≤ W 0
      simp only [zero_mul,add_zero]
      exact hy.trans ((show 400≤201*M+400 by omega).trans hw)
  · intro s hs x y hx hy _
    exact (mem_slotsWith W H _).mpr ⟨s,hs,rfl,hx,hy.trans (hW s)⟩


theorem connectedAt (d : CyclicTileData) (M : ℕ) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (count : ℕ) (hcount : 0<count) (sampleHeight : Fin count → ℕ)
    (hheight : ∀ k, sampleHeight k<2*d.1)
    (hsample : ∀ k, Rails.point (-(d.2.headD ((0,0),0)).1.1)
        (-(d.2.headD ((0,0),0)).1.2) (sampleHeight k%d.1:ℕ)∈lifted d)
    (hgap : ∀ k l, l.val=k.val+1 → ((sampleHeight l:ℤ)-sampleHeight k).natAbs≤U)
    (hnear : ∀ z<2*d.1, ∃ k, ((sampleHeight k:ℤ)-z).natAbs≤U)
    (hsup : ∀ f∈d.2, TestSupportAt M H f.1) :
    FaceConnected (SlotAssembly.assemble (integerTile d) (slotsAt M H) (railHeight U)) :=
  connectedAtWith d M H (widthAt M) (narrowWidth_le M) U hQ count hcount sampleHeight
    hheight hsample hgap hnear hsup

theorem connected (d : CyclicTileData) (H U : ℕ) (hU : 0<U) (hQ : 0<d.1)
    (hdvd : U∣d.1) (hc : HasColumn d U)
    (hsup : ∀ f∈d.2, TestSupport H f.1) :
    FaceConnected (assemble (integerTile d) H U) := by
  obtain ⟨m,hm⟩ := hdvd
  have hmpos : 0<m := by by_contra! hn; simp [show m=0 by omega,hm] at hQ
  obtain ⟨s,hss,hprog⟩ := progression d U hU hQ hc
  let height (k : Fin (2*m)) := s+U*k.val
  have hheight (k : Fin (2*m)) : height k<2*d.1 := by
    dsimp [height]
    have hmul := Nat.mul_le_mul_left U (by omega : k.val+1≤2*m)
    rw [hm]
    nlinarith only [hmul,hss]
  apply connectedAt d 175 (fun _ => H) U hQ (2*m) (by omega) height hheight
  · intro k
    apply hprog
    · exact Nat.mod_lt _ hQ
    · have hd : (height k%d.1)%U=height k%U := Nat.mod_mod_of_dvd _ ⟨m,hm⟩
      rw [hd]
      simp [height,Nat.add_mod,Nat.mod_eq_of_lt hss]
  · intro k l hl
    simp only [height,hl,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [show (s:ℤ)+(U:ℤ)*(k.val+1)-((s:ℤ)+U*k.val)=U by ring,Int.natAbs_natCast]
  · intro z hz
    let k : Fin (2*m) := ⟨z/U,(Nat.div_lt_iff_lt_mul hU).mpr (by rw [hm] at hz; nlinarith)⟩
    refine ⟨k,?_⟩
    have hdiv : ((z%U:ℕ):ℤ)+(U:ℤ)*(z/U:ℕ)=z := by exact_mod_cast Nat.mod_add_div z U
    have hrem := Nat.mod_lt z hU
    change (((s+U*(z/U):ℕ):ℤ)-(z:ℤ)).natAbs≤U
    rw [Nat.cast_add,Nat.cast_mul,show (s:ℤ)+(U:ℤ)*((z/U:ℕ):ℤ)-z=
      (s:ℤ)-((z%U:ℕ):ℤ) by linarith only [hdiv]]
    omega
  · intro f hf
    rcases hsup f hf with ⟨hx,hy|⟨s,hs,he⟩⟩
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨s,by omega,hx,he⟩

end
end TranslationTiling.Compiler.StripLift
