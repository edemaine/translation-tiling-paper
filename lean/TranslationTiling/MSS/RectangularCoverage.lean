import TranslationTiling.MSS.RectangularRows

/-! Horizontal periodicity and coverage by the fundamental boxes. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

private def bumpBounds (k : Fin 3) : ℤ × ℤ :=
  (![ (3,3), (1,2), (4,4) ] : Fin 3 → ℤ × ℤ) k

private def bumpOffset (Q : ℕ) (k : Fin 3) : ℤ × ℤ :=
  (![ (3,0), (0,3), (0,3*Q) ] : Fin 3 → ℤ × ℤ) k

private def Hit (Q : ℕ) (C : Bool → Set (Lattice 3)) (k : Fin 3) (x y z : ℤ) : Prop :=
  ∃ c ∈ centers C, (bumpBounds k).1 ≤ x-c 0 ∧ x-c 0 ≤ (bumpBounds k).2 ∧
    -1 ≤ y-c 1-(bumpOffset Q k).1 ∧ y-c 1-(bumpOffset Q k).1 ≤ 0 ∧
    -1 ≤ z-c 2-(bumpOffset Q k).2 ∧ z-c 2-(bumpOffset Q k).2 ≤ 0

private theorem bump_hit {Q C} {b : Bool} {c : Lattice 3} {x y z : ℤ}
    (hc : c ∈ C b) {i : Fin 5} (hi₀ : i ≠ 0) {t : Lattice 3} (ht : t ∈ shell i)
    (he : c + (bumpStep Q i + t) = point x y z) :
    ∃ k, Hit Q C k x y z := by
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  have hb := (show ∀ i : Fin 5, i ≠ 0 → ∀ t ∈ shell i,
      (bumpBounds (if i = 1 then 0 else if i = 2 then 1 else 2)).1 ≤ t 0 ∧
      t 0 ≤ (bumpBounds (if i = 1 then 0 else if i = 2 then 1 else 2)).2 ∧
      (-1 ≤ t 1 ∧ t 1 ≤ 0) ∧ (-1 ≤ t 2 ∧ t 2 ≤ 0) by decide) i hi₀ t ht
  fin_cases i
  · exact (hi₀ rfl).elim
  · refine ⟨0, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep] at hx hy hz hb ⊢
    omega
  · refine ⟨1, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep] at hx hy hz hb ⊢
    omega
  · refine ⟨2, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep] at hx hy hz hb ⊢
    omega
  · refine ⟨2, c, ⟨b,hc⟩, ?_⟩
    norm_num [bumpBounds,bumpOffset,bumpStep] at hx hy hz hb ⊢
    omega

private theorem hits_sparse {Q C} (h : Cover Q C) (hQ : 0 < Q) (y z : ℤ) :
    ∃ F : Finset (ZMod 5), F.card ≤ 4 ∧
      ∀ x k, Hit Q C k x y z → (x : ZMod 5) ∈ F := by
  classical
  have patch (k : Fin 3) : ∃ F : Finset (ZMod 5),
      F.card ≤ ((bumpBounds k).2 - (bumpBounds k).1 + 1).toNat ∧
      ∀ x, Hit Q C k x y z → (x : ZMod 5) ∈ F := by
    by_cases hp : ∃ x, Hit Q C k x y z
    · obtain ⟨x, d, hd, hdl, hdu, hdy, hdy', hdz, hdz'⟩ := hp
      let F := (Finset.Icc (bumpBounds k).1 (bumpBounds k).2).image
        (fun a : ℤ => ((d 0+a : ℤ) : ZMod 5))
      refine ⟨F, Finset.card_image_le.trans ?_, ?_⟩
      · simp only [Int.card_Icc]
        omega
      · rintro w ⟨c,hc,hcl,hcu,hcy,hcy',hcz,hcz'⟩
        obtain ⟨_,_,hmod⟩ := near_packing h hQ hd hc (by omega) (by omega) (by omega) (by omega)
        refine Finset.mem_image.mpr ⟨w-c 0, Finset.mem_Icc.mpr ⟨hcl,hcu⟩, ?_⟩
        apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
        change (5 : ℤ) ∣ w - (d 0 + (w - c 0))
        rw [show w - (d 0 + (w-c 0)) = -(d 0-c 0) by omega, dvd_neg]
        exact hmod
    · exact ⟨∅, by simp, fun x hx => (hp ⟨x,hx⟩).elim⟩
  obtain ⟨F₀,h₀,hF₀⟩ := patch 0
  obtain ⟨F₁,h₁,hF₁⟩ := patch 1
  obtain ⟨F₂,h₂,hF₂⟩ := patch 2
  refine ⟨(F₀ ∪ F₁) ∪ F₂, ?_, ?_⟩
  · have hsum := Finset.card_union_le (F₀ ∪ F₁) F₂
    have hsum' := Finset.card_union_le F₀ F₁
    change F₀.card ≤ 1 at h₀
    change F₁.card ≤ 2 at h₁
    change F₂.card ≤ 1 at h₂
    omega
  · intro x k hk
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hF₀ _ hk))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hF₁ _ hk))
    · exact Finset.mem_union_right _ (hF₂ _ hk)

private theorem sparse_contra (F : Finset (ZMod 5)) (hF : F.card ≤ 4)
    (hc : ∀ v, v ∈ F) : False := by
  have hf : F = Finset.univ := Finset.eq_univ_of_forall hc
  have hn : (Finset.univ : Finset (ZMod 5)).card = 5 := by simp
  rw [hf,hn] at hF
  omega

theorem backward_x {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c - point 5 0 0 ∈ centers C := by
  by_contra hback
  have noLeft {d} (hd : d ∈ centers C) (hdy : d 1 = c 1) (hdz : d 2 = c 2)
      (hdx : d 0 < c 0) : False := by
    obtain ⟨_,_,k,hk⟩ := near_packing h hQ hc hd (by omega) (by omega) (by omega) (by omega)
    have hkp : 1 ≤ k := by omega
    let j := (k-1).toNat
    have hcenter := forward_ray (fun _ => forward_x h hQ) hd j
    have he : d + (j:ℤ) • point 5 0 0 = c - point 5 0 0 := by
      apply eq_coords
      · change d 0 + (j:ℤ)*5 = c 0 - 5
        dsimp [j]; omega
      · change d 1 + (j:ℤ)*0 = c 1 - 0
        omega
      · change d 2 + (j:ℤ)*0 = c 2 - 0
        omega
    exact hback (he ▸ hcenter)
  let y := c 1+1
  let z := c 2+1
  obtain ⟨F,hF,hmem⟩ := hits_sparse h hQ y z
  apply sparse_contra F hF
  intro r
  let x := c 0 - 10 + ((r - (c 0 : ZMod 5)).val : ℤ)
  have hxl : x < c 0 := by
    have hv := (r - (c 0 : ZMod 5)).val_lt
    dsimp [x]; omega
  have hxmod : (x : ZMod 5) = r := by
    dsimp only [x]
    rw [Int.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_val, ZMod.cast_id]
    rw [show ((10 : ℤ) : ZMod 5) = 0 by decide]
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
  · have htbox := mem_box.mp (shell_subset_box ht)
    have ex := congrFun he 0
    have ey := congrFun he 1
    have ez := congrFun he 2
    have hi₀ : i ≠ 0 := by
      rintro rfl
      norm_num [bumpStep,y,z] at ex ey ez
      obtain ⟨hy,hz,_⟩ := near_packing h hQ hc hc' (by omega) (by omega) (by omega) (by omega)
      exact noLeft hc' hy.symm hz.symm (by omega)
    obtain ⟨k,hk⟩ := bump_hit hd hi₀ ht he
    rw [← hxmod]
    exact hmem x k hk

theorem both_x {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) (k : ℤ) :
    c + k • point 5 0 0 ∈ centers C := by
  cases k with
  | ofNat k => exact forward_ray (fun _ => forward_x h hQ) hc k
  | negSucc k =>
    have hs := forward_ray (v := -point 5 0 0) (fun a ha => by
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
  have hcast : (x : ZMod 5) = r := by simp [x,ZMod.natCast_val]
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
      have hb := mem_box.mp (shell_subset_box ht)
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
  let k := (p 0-c 0)/5
  refine ⟨c+k • point 5 0 0,both_x h hQ hc k,mem_box.mpr ?_⟩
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
