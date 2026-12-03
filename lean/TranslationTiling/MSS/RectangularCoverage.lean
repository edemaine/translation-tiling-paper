import TranslationTiling.MSS.RectangularRows

/-! Horizontal periodicity and coverage by the fundamental boxes. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

private def bumpBounds (k : Fin 3) : ℤ × ℤ :=
  (![ (5,8), (10,14), (16,22) ] : Fin 3 → ℤ × ℤ) k

private def bumpOffset (Q : ℕ) (k : Fin 3) : ℤ × ℤ :=
  (![ (4,0), (0,4), (0,4*Q) ] : Fin 3 → ℤ × ℤ) k

private def Hit (Q : ℕ) (C : Bool → Set (Lattice 3)) (k : Fin 3) (x y z : ℤ) : Prop :=
  ∃ c ∈ centers C, (bumpBounds k).1 ≤ x-c 0 ∧ x-c 0 ≤ (bumpBounds k).2 ∧
    -1 ≤ y-c 1-(bumpOffset Q k).1 ∧ y-c 1-(bumpOffset Q k).1 ≤ 1 ∧
    -1 ≤ z-c 2-(bumpOffset Q k).2 ∧ z-c 2-(bumpOffset Q k).2 ≤ 1

private theorem bump_hit {Q C} {b : Bool} {c : Lattice 3} {x y z : ℤ}
    (hc : c ∈ C b) {i : Fin 5} (hi₀ : i ≠ 0) {t : Lattice 3} (ht : t ∈ shell i)
    (he : c + (bumpStep Q i + t) = point x y z) :
    ∃ k, Hit Q C k x y z := by
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  have hb := (mem_shell.mp ht).1
  fin_cases i
  · exact (hi₀ rfl).elim
  · refine ⟨0, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep,lo,hi] at hx hy hz hb ⊢
    omega
  · refine ⟨1, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep,lo,hi] at hx hy hz hb ⊢
    omega
  · refine ⟨2, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep,lo,hi] at hx hy hz hb ⊢
    omega
  · refine ⟨2, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep,lo,hi] at hx hy hz hb ⊢
    omega

private theorem hits_sparse {Q C} (h : Cover Q C) (hQ : 0 < Q) (y z : ℤ) :
    ∃ F : Finset (ZMod 24), F.card ≤ 16 ∧
      ∀ x k, Hit Q C k x y z → (x : ZMod 24) ∈ F := by
  classical
  have patch (k : Fin 3) : ∃ F : Finset (ZMod 24),
      F.card ≤ ((bumpBounds k).2 - (bumpBounds k).1 + 1).toNat ∧
      ∀ x, Hit Q C k x y z → (x : ZMod 24) ∈ F := by
    by_cases hp : ∃ x, Hit Q C k x y z
    · obtain ⟨x, d, hd, hdl, hdu, hdy, hdy', hdz, hdz'⟩ := hp
      let F := (Finset.Icc (bumpBounds k).1 (bumpBounds k).2).image
        (fun a : ℤ => ((d 0+a : ℤ) : ZMod 24))
      refine ⟨F, Finset.card_image_le.trans ?_, ?_⟩
      · simp only [Int.card_Icc]
        omega
      · rintro w ⟨c,hc,hcl,hcu,hcy,hcy',hcz,hcz'⟩
        obtain ⟨_,_,hmod⟩ := near_packing h hQ hd hc (by omega) (by omega) (by omega) (by omega)
        refine Finset.mem_image.mpr ⟨w-c 0, Finset.mem_Icc.mpr ⟨hcl,hcu⟩, ?_⟩
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
        change (24 : ℤ) ∣ w - (d 0 + (w - c 0))
        rw [show w - (d 0 + (w-c 0)) = -(d 0-c 0) by omega, dvd_neg]
        exact hmod
    · exact ⟨∅, by simp, fun x hx => (hp ⟨x,hx⟩).elim⟩
  obtain ⟨F₀,h₀,hF₀⟩ := patch 0
  obtain ⟨F₁,h₁,hF₁⟩ := patch 1
  obtain ⟨F₂,h₂,hF₂⟩ := patch 2
  refine ⟨(F₀ ∪ F₁) ∪ F₂, ?_, ?_⟩
  · have hsum := Finset.card_union_le (F₀ ∪ F₁) F₂
    have hsum' := Finset.card_union_le F₀ F₁
    change F₀.card ≤ 4 at h₀
    change F₁.card ≤ 5 at h₁
    change F₂.card ≤ 7 at h₂
    omega
  · intro x k hk
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hF₀ _ hk))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hF₁ _ hk))
    · exact Finset.mem_union_right _ (hF₂ _ hk)

private theorem sparse_contra (F : Finset (ZMod 24)) (hF : F.card ≤ 16)
    (hc : ∀ v, v ∈ F) : False := by
  have hf : F = Finset.univ := Finset.eq_univ_of_forall hc
  have hn : (Finset.univ : Finset (ZMod 24)).card = 24 := by simp
  rw [hf,hn] at hF
  omega

theorem backward_x {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c - point 24 0 0 ∈ centers C := by
  by_contra hback
  have noLeft {d} (hd : d ∈ centers C) (hdy : d 1 = c 1) (hdz : d 2 = c 2)
      (hdx : d 0 < c 0) : False := by
    obtain ⟨_,_,k,hk⟩ := near_packing h hQ hc hd (by omega) (by omega) (by omega) (by omega)
    have hkp : 1 ≤ k := by omega
    let j := (k-1).toNat
    have hcenter := forward_ray (fun _ => forward_x h hQ) hd j
    have he : d + (j:ℤ) • point 24 0 0 = c - point 24 0 0 := by
      apply eq_coords
      · change d 0 + (j:ℤ)*24 = c 0 - 24
        dsimp [j]; omega
      · change d 1 + (j:ℤ)*0 = c 1 - 0
        omega
      · change d 2 + (j:ℤ)*0 = c 2 - 0
        omega
    exact hback (he ▸ hcenter)
  let y := c 1+2
  let z := c 2+2
  obtain ⟨F,hF,hmem⟩ := hits_sparse h hQ y z
  apply sparse_contra F hF
  intro r
  let x := c 0 - 48 + ((r - (c 0 : ZMod 24)).val : ℤ)
  have hxl : x < c 0 := by
    have hv := (r - (c 0 : ZMod 24)).val_lt
    dsimp [x]; omega
  have hxmod : (x : ZMod 24) = r := by
    dsimp only [x]
    rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
    rw [show ((48 : ℤ) : ZMod 24) = 0 by decide]
    abel
  obtain ⟨b,d,v,hd,hv,he⟩ := h.covers (point x y z)
  have hc' : d ∈ centers C := ⟨b,hd⟩
  rcases mem_component.mp hv with hv | ⟨i,_,t,ht,rfl⟩
  · have hpos := mem_box.mp (Finset.mem_sdiff.mp hv).1
    have ex := congrFun he 0
    have ey := congrFun he 1
    have ez := congrFun he 2
    simp [y,z] at ex ey ez
    obtain ⟨hy,hz,_⟩ := near_packing h hQ hc hc' (by omega) (by omega) (by omega) (by omega)
    exact (noLeft hc' hy.symm hz.symm (by omega)).elim
  · have ht' := (mem_shell.mp ht).1
    have com (hi₀ : i.val < 3) : False := by
      have ey := congrFun he 1
      have ez := congrFun he 2
      have h₁ : c 1 - d 1 ≤ 3 ∧ d 1 - c 1 ≤ 3 ∧
          c 2 - d 2 ≤ 3 ∧ d 2 - c 2 ≤ 3 := by
        fin_cases i <;> norm_num [bumpStep,y,z] at ey ez hi₀ <;> omega
      obtain ⟨hy,hz,_⟩ := near_packing h hQ hc hc' h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
      fin_cases i <;> norm_num [bumpStep,y,z] at ey ez hi₀ <;> omega
    have hi₀ : i ≠ 0 := by rintro rfl; exact com (by decide)
    obtain ⟨k,hk⟩ := bump_hit hd hi₀ ht he
    rw [← hxmod]
    exact hmem x k hk

theorem both_x {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) (k : ℤ) :
    c + k • point 24 0 0 ∈ centers C := by
  cases k with
  | ofNat k => exact forward_ray (fun _ => forward_x h hQ) hc k
  | negSucc k =>
    have hs := forward_ray (v := -point 24 0 0) (fun a ha => by
      simpa only [← sub_eq_add_neg] using backward_x h hQ ha) hc (k+1)
    convert hs using 1
    rw [zsmul_neg, ← neg_zsmul]
    congr

theorem transverse_cover {Q C} (h : Cover Q C) (hQ : 0 < Q) (y z : ℤ) :
    ∃ c ∈ centers C, transverse c y z := by
  by_contra hn
  obtain ⟨F,hF,hmem⟩ := hits_sparse h hQ y z
  apply sparse_contra F hF
  intro r
  let x : ℤ := r.val
  have hcast : (x : ZMod 24) = r := by simp [x,ZMod.natCast_val]
  obtain ⟨b,c,v,hc,hv,he⟩ := h.covers (point x y z)
  have hc' : c ∈ centers C := ⟨b,hc⟩
  rcases mem_component.mp hv with hv | ⟨i,_,t,ht,rfl⟩
  · have hpos := mem_box.mp (Finset.mem_sdiff.mp hv).1
    have ey := congrFun he 1
    have ez := congrFun he 2
    simp at ey ez
    exact (hn ⟨c,hc',by unfold transverse; omega⟩).elim
  · have hi₀ : i ≠ 0 := by
      rintro rfl
      have hb := (mem_shell.mp ht).1
      have ey := congrFun he 1
      have ez := congrFun he 2
      simp [bumpStep] at ey ez
      exact hn ⟨c,hc',by unfold transverse; omega⟩
    obtain ⟨k,hk⟩ := bump_hit hc hi₀ ht he
    rw [← hcast]
    exact hmem x k hk

theorem box_cover {Q C} (h : Cover Q C) (hQ : 0 < Q) (p : Lattice 3) :
    ∃ c ∈ centers C, p - c ∈ box := by
  obtain ⟨c,hc,hproj⟩ := transverse_cover h hQ (p 1) (p 2)
  let k := (p 0-c 0)/24
  refine ⟨c+k • point 24 0 0,both_x h hQ hc k,mem_box.mpr ?_⟩
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, point_x, point_y, point_z,
    zsmul_eq_mul, mul_zero, add_zero]
  exact ⟨by dsimp [k]; omega,hproj⟩

theorem box_unique {Q C} (h : Cover Q C) (hQ : 0 < Q) {p c d : Lattice 3}
    (hc : c ∈ centers C) (hd : d ∈ centers C)
    (hp : p-c ∈ box) (hq : p-d ∈ box) : c = d := by
  have hpc := mem_box.mp hp
  have hqd := mem_box.mp hq
  simp only [Pi.sub_apply] at hpc hqd
  obtain ⟨hy,hz,_,hw⟩ := near_packing h hQ hc hd (by omega) (by omega) (by omega) (by omega)
  exact eq_coords (by omega) hy hz

end TranslationTiling.MSS.Rectangular
