import TranslationTiling.MSS.RectangularCoverage


/-! The remaining markers determine the rectangular lattice and the color period. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

private theorem step_shell_outside {Q : ℕ} (hQ : 0 < Q) {i x} (hx : x ∈ shell i) :
    bumpStep Q i + x ∉ box := by
  intro h
  have hb := mem_box.mp h
  have hs := mem_box.mp (shell_subset_box hx)
  fin_cases i <;> norm_num [bumpStep] at hb hs <;> omega

/-- Every moved marker other than the first lands outside both the body and the
first cavity, which is filled by the preceding center in the row. -/
private theorem marker_at_residual {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c d : Lattice 3} {a b : Bool} (hc : c ∈ C a) (hd : d ∈ C b)
    {i} (hi : active a i) (hi₀ : i ≠ 0) {u} (hu : u ∈ shell i)
    (hp : c + (bumpStep Q i + u) - d ∈ box) :
    c + (bumpStep Q i + u) - d ∈ residual b := by
  let r := c + (bumpStep Q i + u) - d
  have hrc : c + (bumpStep Q i + u) = d+r := by dsimp [r]; abel
  by_contra hn
  by_cases hf : r ∈ shell 0
  · obtain ⟨e,he⟩ := backward_x h hQ (show d ∈ centers C from ⟨b,hd⟩)
    have hh : c + (bumpStep Q i + u) = (d-point 5 0 0)+(bumpStep Q 0+r) := by
      rw [hrc,show bumpStep Q 0 = point 5 0 0 from rfl]
      abel
    have hce := (h.unique hc he (bump_mem hi hu) (bump_mem (Or.inl (by decide)) hf) hh).1
    have hs : bumpStep Q i + u = bumpStep Q 0+r := by
      rw [hce] at hh
      exact add_left_cancel hh
    have hsx := congrFun hs 0
    have hux := (shell_bounds hu).2
    have hrx := (shell_bounds hf).1
    fin_cases i
    · exact hi₀ rfl
    all_goals norm_num [bumpStep] at hsx; omega
  · have hr : r ∈ body b := by
      refine Finset.mem_sdiff.mpr ⟨hp,?_⟩
      rw [holes_eq,Finset.mem_union]
      exact fun h => h.elim hf hn
    have he := (h.unique hc hd (bump_mem hi hu) (body_mem hr) hrc).1
    have hf : r = bumpStep Q i + u := by simp [r,he,add_sub_cancel_left]
    exact step_shell_outside hQ hu (hf ▸ hp)

private def markerAnchor (i : Fin 5) : Lattice 3 :=
  if i = 1 then point 3 (-1) (-1) else point 1 (-1) (-1)

private theorem marker_fits {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c : Lattice 3} {a : Bool} (hc : c ∈ C a)
    {i : Fin 5} (hi : i = 1 ∨ i = 2) :
    c + bumpStep Q i ∈ centers C := by
  have ha : active a i := Or.inl (by rcases hi with rfl | rfl <;> decide)
  have hn : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hu : markerAnchor i ∈ shell i := by rcases hi with rfl | rfl <;> decide
  obtain ⟨d,⟨b,hd⟩,hbox⟩ := box_cover h hQ (c + (bumpStep Q i + markerAnchor i))
  let e := c+bumpStep Q i-d
  have fit (u : Lattice 3) (hw : u ∈ shell i) : e+u ∈ residual b := by
    obtain ⟨f,⟨a',hf⟩,hfbox⟩ := box_cover h hQ (c + (bumpStep Q i + u))
    have hdres := marker_at_residual h hQ hc hd ha hn hu hbox
    have hfres := marker_at_residual h hQ hc hf ha hn hw hfbox
    have hdl := residual_bounds hdres
    have hfl := residual_bounds hfres
    have small (k : Fin 3) : u k - markerAnchor i k ≤ 1 ∧ markerAnchor i k - u k ≤ 1 := by
      apply (show ∀ j : Fin 5, (j = 1 ∨ j = 2) →
          ∀ t ∈ shell j, ∀ l : Fin 3,
          t l - markerAnchor j l ≤ 1 ∧ markerAnchor j l - t l ≤ 1 by decide) i hi u hw k
    have h₁ := small 0
    have h₂ := small 1
    have h₃ := small 2
    simp only [Pi.sub_apply,Pi.add_apply] at hdl hfl
    obtain ⟨hy,hz,k,hx⟩ := near_packing h hQ ⟨b,hd⟩ ⟨a',hf⟩
      (by omega) (by omega) (by omega) (by omega)
    have heq : d = f := eq_coords (by omega) hy hz
    subst f
    have hcolor := (h.unique hf hd (origin_mem Q a') (origin_mem Q b) rfl).2
    subst a'
    have hpos : e+u = c+(bumpStep Q i+u)-d := by
      dsimp only [e]
      abel
    rwa [hpos]
  have hr := fit _ hu
  have hmatch : e+markerAnchor i = markerAnchor i := by
    have htable : ∀ (j : Fin 5) (b : Bool), (j = 1 ∨ j = 2) →
        ∀ p ∈ residual b, (∀ x ∈ shell j, p-markerAnchor j+x ∈ residual b) →
          p = markerAnchor j := by decide
    refine htable i b hi _ hr fun x hx => ?_
    simpa only [add_sub_cancel_right] using fit x hx
  have he0 : e = 0 := by
    have he' : e + markerAnchor i = 0 + markerAnchor i := by simpa using hmatch
    exact add_right_cancel he'
  exact ⟨b,(sub_eq_zero.mp he0).symm ▸ hd⟩

theorem forward_y {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c + point 0 3 0 ∈ centers C := by
  obtain ⟨a,ha⟩ := hc
  exact marker_fits h hQ ha (i := 1) (Or.inl rfl)

theorem forward_z {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c + point 0 0 3 ∈ centers C := by
  obtain ⟨a,ha⟩ := hc
  exact marker_fits h hQ ha (i := 2) (Or.inr rfl)

theorem center_difference {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c d} (hc : c ∈ centers C) (hd : d ∈ centers C) : c-d ∈ Set.range dilation := by
  let n₁ := ((d 1-c 1)/3).toNat
  let m₁ := ((c 1-d 1+2)/3).toNat
  let n₂ := ((d 2-c 2)/3).toNat
  let m₂ := ((c 2-d 2+2)/3).toNat
  let c' := c+(n₁:ℤ) • point 0 3 0+(n₂:ℤ) • point 0 0 3
  let d' := d+(m₁:ℤ) • point 0 3 0+(m₂:ℤ) • point 0 0 3
  have h₁ := forward_ray (fun _ => forward_z h hQ)
    (forward_ray (fun _ => forward_y h hQ) hc n₁) n₂
  have h₂ := forward_ray (fun _ => forward_z h hQ)
    (forward_ray (fun _ => forward_y h hQ) hd m₁) m₂
  have hc' : c' ∈ centers C := h₁
  have hd' : d' ∈ centers C := h₂
  have hy : c' 1 - d' 1 ≤ 2 ∧ d' 1 - c' 1 ≤ 2 := by
    change c 1+(n₁:ℤ)*3+_ - (d 1+(m₁:ℤ)*3+_) ≤ 2 ∧
      d 1+(m₁:ℤ)*3+_ - (c 1+(n₁:ℤ)*3+_) ≤ 2
    change c 1+(n₁:ℤ)*3+(n₂:ℤ)*0 - (d 1+(m₁:ℤ)*3+(m₂:ℤ)*0) ≤ 2 ∧
      d 1+(m₁:ℤ)*3+(m₂:ℤ)*0 - (c 1+(n₁:ℤ)*3+(n₂:ℤ)*0) ≤ 2
    dsimp [n₁,m₁]
    omega
  have hz : c' 2 - d' 2 ≤ 2 ∧ d' 2 - c' 2 ≤ 2 := by
    change c 2+(n₁:ℤ)*0+(n₂:ℤ)*3 - (d 2+(m₁:ℤ)*0+(m₂:ℤ)*3) ≤ 2 ∧
      d 2+(m₁:ℤ)*0+(m₂:ℤ)*3 - (c 2+(n₁:ℤ)*0+(n₂:ℤ)*3) ≤ 2
    dsimp [n₂,m₂]
    omega
  obtain ⟨hy',hz',k,hk⟩ := near_packing h hQ hc' hd' hy.1 hy.2 hz.1 hz.2
  refine ⟨point k ((m₁:ℤ)-n₁) ((m₂:ℤ)-n₂), ?_⟩
  change c 0+(n₁:ℤ)*0+(n₂:ℤ)*0 - (d 0+(m₁:ℤ)*0+(m₂:ℤ)*0) = 5*k at hk
  change c 1+(n₁:ℤ)*3+(n₂:ℤ)*0 = d 1+(m₁:ℤ)*3+(m₂:ℤ)*0 at hy'
  change c 2+(n₁:ℤ)*0+(n₂:ℤ)*3 = d 2+(m₁:ℤ)*0+(m₂:ℤ)*3 at hz'
  apply eq_coords <;> simp <;> omega

theorem grid_centers {Q C} (h : Cover Q C) (hQ : 0 < Q) (h0 : 0 ∈ centers C) :
    centers C = Set.range dilation := by
  have hsub : centers C ⊆ Set.range dilation := by
    intro c hc
    simpa using center_difference h hQ hc h0
  apply Set.Subset.antisymm hsub
  rintro _ ⟨v,rfl⟩
  obtain ⟨c,hc,hb⟩ := box_cover h hQ (dilation v)
  obtain ⟨w,rfl⟩ := hsub hc
  have hh := mem_box.mp hb
  simp only [Pi.sub_apply,dilation_x,dilation_y,dilation_z] at hh
  have he : v = w := eq_coords (by omega) (by omega) (by omega)
  exact he.symm ▸ hc

theorem colors_disjoint {Q C} (h : Cover Q C) : Disjoint (C false) (C true) := by
  refine Set.disjoint_left.mpr ?_
  intro c ha hb
  have hne := (h.unique ha hb (origin_mem Q false) (origin_mem Q true) rfl).2
  cases hne

theorem forward_color {Q C} (h : Cover Q C) (hQ : 0 < Q) (h0 : 0 ∈ centers C)
    {c} {a : Bool} (hc : c ∈ C a) : c + point 0 0 (3*Q) ∈ C a := by
  let d := c + point 0 0 (3*Q)
  have he : bumpStep Q (special a) = point 0 0 (3*Q) := by cases a <;> rfl
  obtain ⟨v,hv⟩ := (grid_centers h hQ h0).subset ⟨a,hc⟩
  have hd : d ∈ centers C := by
    rw [grid_centers h hQ h0]
    refine ⟨v+point 0 0 Q,?_⟩
    rw [map_add,hv]
    apply eq_coords <;> simp [d]
  obtain ⟨b,hb⟩ := hd
  have hfit (u : Lattice 3) (hu : u ∈ shell (special a)) : u ∈ residual b := by
    have hr := marker_at_residual h hQ hc hb (Or.inr rfl)
      (by cases a <;> decide : special a ≠ 0) hu
      (by rw [he]; convert shell_subset_box hu using 1; dsimp [d]; abel)
    rwa [he,show c+(point 0 0 (3*Q)+u)-d=u by dsimp [d]; abel] at hr
  have hab : a = b := by
    cases a <;> cases b
    · rfl
    · exact ((by decide : ¬ ∀ u ∈ shell (special false), u ∈ residual true) hfit).elim
    · exact ((by decide : ¬ ∀ u ∈ shell (special true), u ∈ residual false) hfit).elim
    · rfl
  exact hab.symm ▸ hb

theorem color_period {Q C} (h : Cover Q C) (hQ : 0 < Q) (h0 : 0 ∈ centers C) (b : Bool) :
    Period (C b) (point 0 0 (3*Q)) := by
  intro c
  constructor
  · intro hc
    have hgrid := grid_centers h hQ h0
    have hd : c + point 0 0 (3*Q) ∈ Set.range dilation := hgrid ▸
      (show c + point 0 0 (3*Q) ∈ centers C from ⟨b,hc⟩)
    obtain ⟨u,hu⟩ := hd
    have hs : c ∈ Set.range dilation := by
      refine ⟨u-point 0 0 Q,?_⟩
      rw [map_sub,hu]
      have hd' : dilation (point 0 0 Q) = point 0 0 (3*Q) := by
        apply eq_coords <;> simp
      rw [hd',add_sub_cancel_right]
    obtain ⟨a,ha⟩ := hgrid ▸ hs
    have ha' := forward_color h hQ h0 ha
    have hsame := (h.unique ha' hc (origin_mem Q a) (origin_mem Q b) rfl).2
    exact hsame ▸ ha
  · exact forward_color h hQ h0

end TranslationTiling.MSS.Rectangular
