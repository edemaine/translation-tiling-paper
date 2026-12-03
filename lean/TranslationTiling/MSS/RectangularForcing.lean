import TranslationTiling.MSS.RectangularCoverage
import TranslationTiling.MSS.FrameMatching

/-! The remaining markers determine the rectangular lattice and the color period. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

theorem shell_subset_box {i x} (h : x ∈ shell i) : x ∈ box := by
  have hh := (mem_shell.mp h).1
  have := shell_bounds i
  apply mem_box.mpr
  omega

theorem step_shell_outside {Q : ℕ} (hQ : 0 < Q) {i x} (hx : x ∈ shell i) :
    bumpStep Q i + x ∉ box := by
  intro h
  have hb := mem_box.mp h
  have hs := (mem_shell.mp hx).1
  fin_cases i <;> norm_num [bumpStep,lo,hi] at hb hs <;> omega

private theorem adjacent_box_holes {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {p q c d : Lattice 3} (hc : c ∈ centers C) (hd : d ∈ centers C) {a b : Bool}
    (hp : p-c ∈ holes a) (hq : q-d ∈ holes b) (hadj : FaceAdjacent p q) : c = d := by
  have hb := holes_bounds hp
  have hb' := holes_bounds hq
  simp only [Pi.sub_apply] at hb hb'
  have hx := adjacent_coordinate_bound hadj 0
  have hy := adjacent_coordinate_bound hadj 1
  have hz := adjacent_coordinate_bound hadj 2
  obtain ⟨h₁,h₂,_,hk⟩ := near_packing h hQ hc hd (by omega) (by omega) (by omega) (by omega)
  exact eq_coords (by omega) h₁ h₂

private theorem shell_at_hole {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c d : Lattice 3} {a b : Bool} (hc : c ∈ C a) (hd : d ∈ C b)
    {i} (hi : active a i) {u} (hu : u ∈ shell i)
    (hp : c + (bumpStep Q i + u) - d ∈ box) :
    c + (bumpStep Q i + u) - d ∈ holes b := by
  by_contra hn
  have hw : c + (bumpStep Q i + u) - d ∈ component Q b :=
    body_mem (Finset.mem_sdiff.mpr ⟨hp,hn⟩)
  obtain ⟨hed,_⟩ := h.unique hc hd (bump_mem hi hu) hw (by abel)
  rw [← hed] at hp
  exact step_shell_outside hQ hu (by convert hp using 1; abel)

private theorem shell_in_one_box {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c : Lattice 3} {a : Bool} (hc : c ∈ C a) {i} (hi : active a i) :
    ∃ d b, d ∈ C b ∧ ∀ u ∈ shell i, c + (bumpStep Q i + u) - d ∈ holes b := by
  let u₀ := point (lo i) 0 0
  have hu₀ : u₀ ∈ shell i := by
    have := shell_bounds i
    apply mem_shell.mpr
    simp [u₀]
    omega
  obtain ⟨d,⟨b,hd⟩,hb⟩ := box_cover h hQ (c + (bumpStep Q i + u₀))
  refine ⟨d,b,hd,?_⟩
  intro u hu
  have path := shell_path i hu₀ hu
  induction path with
  | refl => exact shell_at_hole h hQ hc hd hi hu₀ hb
  | @tail u v path edge ih =>
    have hv := edge.2.1
    obtain ⟨e,⟨b',he⟩,hb'⟩ := box_cover h hQ (c + (bumpStep Q i + v))
    have hbh := shell_at_hole h hQ hc he hi hv hb'
    have ha := adjacent_add c (adjacent_add (bumpStep Q i) edge.2.2)
    have hde := adjacent_box_holes h hQ ⟨b,hd⟩ ⟨b',he⟩ (ih edge.1) hbh ha
    rw [hde]
    exact shell_at_hole h hQ hc (hde ▸ hd) hi hv hb'

private theorem shell_same_hole {b : Bool} {i} {e : Lattice 3}
    (hsub : ∀ u ∈ shell i, e+u ∈ holes b) :
    ∃ j, active b j ∧ ∀ u ∈ shell i, e+u ∈ shell j := by
  let u₀ := point (lo i) 0 0
  have hu₀ : u₀ ∈ shell i := by
    have := shell_bounds i
    apply mem_shell.mpr
    simp [u₀]
    omega
  obtain ⟨j,hj,hm⟩ := mem_holes.mp (hsub u₀ hu₀)
  refine ⟨j,hj,?_⟩
  intro u hu
  have path := shell_path i hu₀ hu
  induction path with
  | refl => exact hm
  | @tail u v path edge ih =>
    obtain ⟨k,hk,hk₀⟩ := mem_holes.mp (hsub v edge.2.1)
    have he : j = k := by
      by_contra hne
      have hs := shell_separated hj hk hne
      have hu' := (mem_shell.mp (ih edge.1)).1.1
      have hv' := (mem_shell.mp hk₀).1.1
      have hcoord := adjacent_coordinate_bound (adjacent_add e edge.2.2) 0
      omega
    exact he ▸ hk₀

private theorem shell_fit {i j : Fin 5} {e : Lattice 3}
    (h : ∀ u ∈ shell i, e+u ∈ shell j) : i = j ∧ e = 0 := by
  have hi' := shell_bounds i
  have p : point (lo i) (-1) (-1) ∈ shell i := by
    apply mem_shell.mpr; simp; omega
  have q : point (hi i) 1 1 ∈ shell i := by
    apply mem_shell.mpr; simp; omega
  have hp := (mem_shell.mp (h _ p)).1
  have hq := (mem_shell.mp (h _ q)).1
  simp only [Pi.add_apply,point_x,point_y,point_z] at hp hq
  have hy : e 1 = 0 := by omega
  have hz : e 2 = 0 := by omega
  have p' : point (lo i) 0 0 ∈ shell i := by
    apply mem_shell.mpr; simp; omega
  have q' : point (hi i) 0 0 ∈ shell i := by
    apply mem_shell.mpr; simp; omega
  have hp' := mem_shell.mp (h _ p')
  have hq' := mem_shell.mp (h _ q')
  simp only [Pi.add_apply,point_x,point_y,point_z,hy,hz] at hp' hq'
  have hleft : e 0 + lo i = lo j := by omega
  have hright : e 0 + hi i = hi j := by omega
  have hij : i = j := shell_width_injective (by show hi i-lo i = hi j-lo j; omega)
  exact ⟨hij,eq_coords (by subst j; simp; omega) hy hz⟩

theorem bump_target {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c} {a : Bool} (hc : c ∈ C a) {i} (hi : active a i) :
    ∃ b, c + bumpStep Q i ∈ C b ∧ active b i := by
  obtain ⟨d,b,hd,hs⟩ := shell_in_one_box h hQ hc hi
  let e := c+bumpStep Q i-d
  obtain ⟨j,hj,hsub⟩ := shell_same_hole (i := i) (e := e)
    (fun u hu => by convert hs u hu using 1; dsimp [e]; abel)
  obtain ⟨rfl,he⟩ := shell_fit hsub
  have hd' : d = c+bumpStep Q i := by
    have he' : c+bumpStep Q i-d = 0 := he
    exact (sub_eq_zero.mp he').symm
  exact ⟨b,hd' ▸ hd,hj⟩

theorem forward_y {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c + point 0 4 0 ∈ centers C := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb,_⟩ := bump_target h hQ ha (Or.inl (by decide) : active a 1)
  exact ⟨b,hb⟩

theorem forward_z {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c + point 0 0 4 ∈ centers C := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb,_⟩ := bump_target h hQ ha (Or.inl (by decide) : active a 2)
  exact ⟨b,hb⟩

theorem forward_color {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} {a : Bool} (hc : c ∈ C a) :
    c + point 0 0 (4*Q) ∈ C a := by
  obtain ⟨b,hb,hb'⟩ := bump_target h hQ hc (Or.inr rfl : active a (special a))
  cases a <;> cases b <;> first | exact hb | exact (by decide : ¬ active _ _) hb' |>.elim

theorem center_difference {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c d} (hc : c ∈ centers C) (hd : d ∈ centers C) : c-d ∈ Set.range dilation := by
  let n₁ := ((d 1-c 1)/4).toNat
  let m₁ := ((c 1-d 1+3)/4).toNat
  let n₂ := ((d 2-c 2)/4).toNat
  let m₂ := ((c 2-d 2+3)/4).toNat
  let c' := c+(n₁:ℤ) • point 0 4 0+(n₂:ℤ) • point 0 0 4
  let d' := d+(m₁:ℤ) • point 0 4 0+(m₂:ℤ) • point 0 0 4
  have h₁ := forward_ray (fun _ => forward_z h hQ)
    (forward_ray (fun _ => forward_y h hQ) hc n₁) n₂
  have h₂ := forward_ray (fun _ => forward_z h hQ)
    (forward_ray (fun _ => forward_y h hQ) hd m₁) m₂
  have hc' : c' ∈ centers C := h₁
  have hd' : d' ∈ centers C := h₂
  have hy : c' 1 - d' 1 ≤ 3 ∧ d' 1 - c' 1 ≤ 3 := by
    change c 1+(n₁:ℤ)*4+_ - (d 1+(m₁:ℤ)*4+_) ≤ 3 ∧
      d 1+(m₁:ℤ)*4+_ - (c 1+(n₁:ℤ)*4+_) ≤ 3
    change c 1+(n₁:ℤ)*4+(n₂:ℤ)*0 - (d 1+(m₁:ℤ)*4+(m₂:ℤ)*0) ≤ 3 ∧
      d 1+(m₁:ℤ)*4+(m₂:ℤ)*0 - (c 1+(n₁:ℤ)*4+(n₂:ℤ)*0) ≤ 3
    dsimp [n₁,m₁]
    omega
  have hz : c' 2 - d' 2 ≤ 3 ∧ d' 2 - c' 2 ≤ 3 := by
    change c 2+(n₁:ℤ)*0+(n₂:ℤ)*4 - (d 2+(m₁:ℤ)*0+(m₂:ℤ)*4) ≤ 3 ∧
      d 2+(m₁:ℤ)*0+(m₂:ℤ)*4 - (c 2+(n₁:ℤ)*0+(n₂:ℤ)*4) ≤ 3
    dsimp [n₂,m₂]
    omega
  obtain ⟨hy',hz',k,hk⟩ := near_packing h hQ hc' hd' hy.1 hy.2 hz.1 hz.2
  refine ⟨point k ((m₁:ℤ)-n₁) ((m₂:ℤ)-n₂), ?_⟩
  change c 0+(n₁:ℤ)*0+(n₂:ℤ)*0 - (d 0+(m₁:ℤ)*0+(m₂:ℤ)*0) = 24*k at hk
  change c 1+(n₁:ℤ)*4+(n₂:ℤ)*0 = d 1+(m₁:ℤ)*4+(m₂:ℤ)*0 at hy'
  change c 2+(n₁:ℤ)*0+(n₂:ℤ)*4 = d 2+(m₁:ℤ)*0+(m₂:ℤ)*4 at hz'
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

theorem color_period {Q C} (h : Cover Q C) (hQ : 0 < Q) (h0 : 0 ∈ centers C) (b : Bool) :
    Period (C b) (point 0 0 (4*Q)) := by
  intro c
  constructor
  · intro hc
    have hgrid := grid_centers h hQ h0
    have hd : c + point 0 0 (4*Q) ∈ Set.range dilation := hgrid ▸
      (show c + point 0 0 (4*Q) ∈ centers C from ⟨b,hc⟩)
    obtain ⟨u,hu⟩ := hd
    have hs : c ∈ Set.range dilation := by
      refine ⟨u-point 0 0 Q,?_⟩
      rw [map_sub,hu]
      have hd' : dilation (point 0 0 Q) = point 0 0 (4*Q) := by
        apply eq_coords <;> simp
      rw [hd',add_sub_cancel_right]
    obtain ⟨a,ha⟩ := hgrid ▸ hs
    have ha' := forward_color h hQ ha
    have hsame := (h.unique ha' hc (origin_mem Q a) (origin_mem Q b) rfl).2
    exact hsame ▸ ha
  · exact forward_color h hQ

end TranslationTiling.MSS.Rectangular
