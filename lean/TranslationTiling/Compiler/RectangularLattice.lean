import TranslationTiling.Compiler.EffectiveLattice
import TranslationTiling.MSS.RectangularRigidity

/-! Quotient-to-lattice assembly using the rectangular rigid components. -/

namespace TranslationTiling.Compiler.RectangularLattice

open scoped Classical
open MSS.Rectangular

noncomputable section

def part (Q : ℕ) (u : Lattice 3) : Finset (Lattice 3) := component Q (decide (u=0))

def assembled (Q : ℕ) (U : Finset (Lattice 3)) : Finset (Lattice 3) :=
  U.biUnion fun u => (part Q u).image (fun v => dilation u + v)

theorem mem_assembled {Q U p} : p ∈ assembled Q U ↔
    ∃ u ∈ U, ∃ v ∈ part Q u, dilation u + v = p := by
  simp only [assembled,Finset.mem_biUnion,Finset.mem_image,eq_comm]

private theorem kernel_dilation (Q : ℕ) :
    dilation (CyclicQuotient.kernelStep Q) = MSS.Rectangular.point 0 0 (3*Q) := by
  apply eq_coords <;> simp [CyclicQuotient.kernelStep]

private def quotientColor (Q : ℕ) (u : Lattice 3) : Bool :=
  decide (CyclicQuotient.projection Q u = 0)

private def quotientCenters (Q : ℕ) (b : Bool) : Set (Lattice 3) :=
  {c | ∃ u, c = dilation u ∧ quotientColor Q u = b}

private theorem quotient_grid (Q : ℕ) : Cover Q (quotientCenters Q) := by
  apply cover_of_grid
  · apply Set.disjoint_left.mpr
    rintro c ⟨u,hu,ha⟩ ⟨v,hv,hb⟩
    have h := dilation_injective (hu.symm.trans hv)
    rw [h,hb] at ha
    contradiction
  · ext c
    constructor
    · rintro ⟨b,u,rfl,_⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨quotientColor Q u,u,rfl,rfl⟩
  · intro b c
    rw [← kernel_dilation Q]
    constructor
    · rintro ⟨u,he,hb⟩
      refine ⟨u-CyclicQuotient.kernelStep Q,?_ ,?_⟩
      · rw [map_sub,← he,add_sub_cancel_right]
      · simpa [quotientColor,CyclicQuotient.projection_kernelStep] using hb
    · rintro ⟨u,rfl,hb⟩
      refine ⟨u+CyclicQuotient.kernelStep Q,map_add _ _ _ |>.symm,?_⟩
      simpa [quotientColor,CyclicQuotient.projection_kernelStep] using hb

theorem parts_unique {Q : ℕ} {U : Finset (Lattice 3)} (h0 : 0 ∈ U)
    (hU : Set.InjOn (CyclicQuotient.projection Q) (U : Set (Lattice 3)))
    {u u' v v'} (hu : u ∈ U) (hu' : u' ∈ U)
    (hv : v ∈ part Q u) (hv' : v' ∈ part Q u')
    (he : dilation u+v=dilation u'+v') : u=u' ∧ v=v' := by
  have color {a} (ha : a ∈ U) : quotientColor Q a = decide (a=0) := by
    by_cases hz : a=0
    · simp [quotientColor,hz]
    · have hq : CyclicQuotient.projection Q a ≠ 0 := by
        intro h
        exact hz (hU ha h0 (by simpa using h))
      simp [quotientColor,hq,hz]
  have hc : dilation u ∈ quotientCenters Q (decide (u=0)) := ⟨u,rfl,color hu⟩
  have hc' : dilation u' ∈ quotientCenters Q (decide (u'=0)) := ⟨u',rfl,color hu'⟩
  have he' := dilation_injective ((quotient_grid Q).unique hc hc' hv hv' he).1
  exact ⟨he',add_left_cancel (by simpa only [he'] using he)⟩

private def colored (B : Set (Lattice 3)) (U : Finset (Lattice 3)) (b : Bool) : Set (Lattice 3) :=
  {c | ∃ a ∈ B, ∃ u ∈ U, decide (u=0)=b ∧ c=a+dilation u}

private theorem center_repr {B : Set (Lattice 3)} {U : Finset (Lattice 3)} {c : Lattice 3} :
    c ∈ centers (colored B U) ↔ ∃ a ∈ B, ∃ u ∈ U, c=a+dilation u := by
  constructor
  · rintro ⟨_,a,ha,u,hu,_,he⟩
    exact ⟨a,ha,u,hu,he⟩
  · rintro ⟨a,ha,u,hu,he⟩
    exact ⟨_,a,ha,u,hu,rfl,he⟩

private theorem color_true {B : Set (Lattice 3)} {U : Finset (Lattice 3)} (h0 : 0 ∈ U) :
    colored B U true = B := by
  ext c
  constructor
  · rintro ⟨a,ha,u,hu,h,rfl⟩
    have hz : u = 0 := of_decide_eq_true h
    simpa [hz] using ha
  · intro hc
    exact ⟨c,hc,0,h0,by simp,by simp⟩

private theorem assembly_repr_unique {Q U B} (h : Tiles (assembled Q U) B) (h0 : 0 ∈ U)
    (hU : Set.InjOn (CyclicQuotient.projection Q) (U : Set (Lattice 3)))
    {a a' u u' v v' : Lattice 3} (ha : a ∈ B) (ha' : a' ∈ B) (hu : u ∈ U) (hu' : u' ∈ U)
    (hv : v ∈ part Q u) (hv' : v' ∈ part Q u')
    (he : (a+dilation u)+v=(a'+dilation u')+v') : a=a' ∧ u=u' ∧ v=v' := by
  let f : ↥(assembled Q U) := ⟨dilation u+v,mem_assembled.mpr ⟨u,hu,v,hv,rfl⟩⟩
  let g : ↥(assembled Q U) := ⟨dilation u'+v',mem_assembled.mpr ⟨u',hu',v',hv',rfl⟩⟩
  have he' : (f,(⟨a,ha⟩ : B)) = (g,(⟨a',ha'⟩ : B)) := h.1 (by
    change (dilation u+v)+a=(dilation u'+v')+a'
    convert he using 1 <;> abel)
  exact ⟨congrArg (fun p => p.2.val) he',
    parts_unique h0 hU hu hu' hv hv' (congrArg (fun p => p.1.val) he')⟩

private theorem cover_of_assembly {Q U B} (h : Tiles (assembled Q U) B) (h0 : 0 ∈ U)
    (hU : Set.InjOn (CyclicQuotient.projection Q) (U : Set (Lattice 3))) :
    Cover Q (colored B U) := by
  constructor
  · intro p
    obtain ⟨⟨f,a⟩,hfa⟩ := h.2 p
    obtain ⟨u,hu,v,hv,hf⟩ := mem_assembled.mp f.property
    refine ⟨decide (u=0), a.val+dilation u,v,⟨a.val,a.property,u,hu,rfl,rfl⟩,hv,?_⟩
    change f.val+a.val=p at hfa
    rw [← hfa,← hf]; abel
  · rintro b b' c c' v v' ⟨a,ha,u,hu,ht,rfl⟩ ⟨a',ha',u',hu',ht',rfl⟩ hv hv' he
    subst b
    subst b'
    obtain ⟨rfl,rfl,_⟩ := assembly_repr_unique h h0 hU ha ha' hu hu' hv hv' he
    exact ⟨rfl,rfl⟩

private theorem descend {Q : ℕ} {U : Finset (Lattice 3)} (hQ : 0 < Q) (h0 : 0 ∈ U)
    (hU : Set.InjOn (CyclicQuotient.projection Q) (U : Set (Lattice 3)))
    {B : Set (Lattice 3)} (hB : Tiles (assembled Q U) B) (hb₀ : 0 ∈ B) :
    ∃ A : Set (Lattice 3), Tiles U A ∧ Period A (CyclicQuotient.kernelStep Q) := by
  have hc := cover_of_assembly hB h0 hU
  have hgrid := grid_centers hc hQ (center_repr.mpr ⟨0,hb₀,0,h0,by simp⟩)
  have hBg {a} (ha : a ∈ B) : a ∈ Set.range dilation :=
    hgrid ▸ center_repr.mpr ⟨a,ha,0,h0,by simp⟩
  let A := dilation ⁻¹' B
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · rintro ⟨u,a⟩ ⟨v,b⟩ he
    have he₁ : dilation a.val+dilation u.val+0 = dilation b.val+dilation v.val+0 := by
      have hd := congrArg dilation he
      simpa only [add_zero,zero_add,map_add,add_comm] using hd
    obtain ⟨hab,huv,_⟩ := assembly_repr_unique hB h0 hU
      a.property b.property u.property v.property (origin_mem Q _) (origin_mem Q _) he₁
    exact Prod.ext (Subtype.ext huv) (Subtype.ext (dilation_injective hab))
  · intro x
    have hx : dilation x ∈ centers (colored B U) := by rw [hgrid]; exact ⟨x,rfl⟩
    obtain ⟨a,ha,u,hu,he⟩ := center_repr.mp hx
    obtain ⟨w,rfl⟩ := hBg ha
    refine ⟨(⟨u,hu⟩,⟨w,ha⟩),dilation_injective ?_⟩
    rw [map_add,he,add_comm]
  · intro a
    change dilation (a+CyclicQuotient.kernelStep Q) ∈ B ↔ dilation a ∈ B
    rw [map_add,kernel_dilation Q,← color_true (B := B) h0]
    exact color_period hc hQ (center_repr.mpr ⟨0,hb₀,0,h0,by simp⟩) true _

private theorem ascend {Q : ℕ} {U : Finset (Lattice 3)} (h0 : 0 ∈ U)
    {A : Set (Lattice 3)} (hA : Tiles U A) (hp : Period A (CyclicQuotient.kernelStep Q)) :
    Tiles (assembled Q U) (dilation '' A) := by
  let B := dilation '' A
  have center_unique {a a' u u'} (ha : a ∈ B) (ha' : a' ∈ B) (hu : u ∈ U) (hu' : u' ∈ U)
      (he : a+dilation u=a'+dilation u') : a=a' ∧ u=u' := by
    obtain ⟨w,hw,rfl⟩ := ha
    obtain ⟨w',hw',rfl⟩ := ha'
    have eq : u+w=u'+w' := dilation_injective (by simpa only [map_add,add_comm] using he)
    have h := hA.1 (a₁ := (⟨u,hu⟩,⟨w,hw⟩)) (a₂ := (⟨u',hu'⟩,⟨w',hw'⟩)) eq
    exact ⟨congrArg (fun p => dilation p.2.val) h,congrArg (fun p => p.1.val) h⟩
  have hc : Cover Q (colored B U) := by
    apply cover_of_grid
    · apply Set.disjoint_left.mpr
      rintro c ⟨a,ha,u,hu,ht,rfl⟩ ⟨a',ha',u',hu',ht',he⟩
      obtain ⟨rfl,rfl⟩ := center_unique ha ha' hu hu' he
      rw [ht'] at ht
      contradiction
    · ext c
      rw [center_repr]
      constructor
      · rintro ⟨a,⟨w,hw,rfl⟩,u,hu,rfl⟩
        exact ⟨w+u,map_add _ _ _⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨⟨u,a⟩,he⟩ := hA.2 x
        refine ⟨dilation a.val,⟨a.val,a.property,rfl⟩,u.val,u.property,?_⟩
        rw [← he,map_add,add_comm]
    · intro b c
      rw [← kernel_dilation Q]
      let k := CyclicQuotient.kernelStep Q
      constructor
      · rintro ⟨_,⟨a,ha,rfl⟩,u,hu,hb,he⟩
        have ha' : a-k ∈ A := (hp (a-k)).mp (by simpa [k])
        refine ⟨dilation (a-k),⟨_,ha',rfl⟩,u,hu,hb,?_⟩
        rw [map_sub]
        change c+dilation k=dilation a+dilation u at he
        calc
          c = (c+dilation k)-dilation k := by abel
          _ = _ := by rw [he]; abel
      · rintro ⟨_,⟨a,ha,rfl⟩,u,hu,hb,rfl⟩
        refine ⟨dilation (a+k),⟨_,(hp a).mpr ha,rfl⟩,u,hu,hb,?_⟩
        rw [map_add]
        abel
  constructor
  · rintro ⟨f,a⟩ ⟨g,b⟩ he
    obtain ⟨u,hu,v,hv,hf⟩ := mem_assembled.mp f.property
    obtain ⟨u',hu',v',hv',hg⟩ := mem_assembled.mp g.property
    have hpos : a.val+dilation u+v=b.val+dilation u'+v' := by
      change f.val+a.val=g.val+b.val at he
      rw [← hf,← hg] at he
      convert he using 1 <;> abel
    have hx := (hc.unique
      (show a.val+dilation u ∈ colored B U _ from ⟨a.val,a.property,u,hu,rfl,rfl⟩)
      (show b.val+dilation u' ∈ colored B U _ from ⟨b.val,b.property,u',hu',rfl,rfl⟩) hv hv' hpos).1
    obtain ⟨ha,huu⟩ := center_unique a.property b.property hu hu' hx
    rw [hx] at hpos
    have hvv := add_left_cancel hpos
    exact Prod.ext (Subtype.ext (by rw [← hf,← hg,huu,hvv])) (Subtype.ext ha)
  · intro x
    obtain ⟨b,_,v,⟨a,ha,u,hu,ht,rfl⟩,hv,he⟩ := hc.covers x
    subst b
    refine ⟨(⟨dilation u+v,mem_assembled.mpr ⟨u,hu,v,hv,rfl⟩⟩,⟨a,ha⟩),?_⟩
    change (dilation u+v)+a=x
    rw [← he]
    abel

theorem assembled_iff_quotient (Q : ℕ) (hQ : 0 < Q)
    (F : Finset (CyclicQuotient.Group Q)) (h0 : 0 ∈ F) :
    (∃ A, Tiles F A) ↔ ∃ B, Tiles (assembled Q (CyclicQuotient.representatives Q F)) B := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hz := CyclicQuotient.zero_mem_representatives Q h0
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨_,ascend hz (CyclicQuotient.preimage_tiles Q hA)
      (CyclicQuotient.period_preimage_kernelStep Q A)⟩
  · rintro ⟨B,hB⟩
    obtain ⟨C,hC,hC0⟩ := LatticeGeometry.normalize_complement hB
    obtain ⟨A,hA,hp⟩ := descend hQ hz (CyclicQuotient.projection_injOn_representatives Q F) hC hC0
    have hk : ∀ k ∈ (CyclicQuotient.projection Q).ker, Period A k := by
      intro k hk
      obtain ⟨n,rfl⟩ := (CyclicQuotient.mem_ker_iff_zsmul_kernelStep Q k).mp hk
      exact LatticeGeometry.period_zsmul hp n
    have ht := tiles_image_of_kernel_periods (CyclicQuotient.projection Q)
      (CyclicQuotient.projection_surjective Q) hA hk
    rw [CyclicQuotient.projection_image_representatives Q F] at ht
    exact ⟨_,ht⟩

end

end TranslationTiling.Compiler.RectangularLattice
