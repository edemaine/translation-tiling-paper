import TranslationTiling.MSS.RectangularForcing

/-! On the forced grid, each frame fills its original cavity in the appropriate box. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

theorem bumpStep_grid (Q : ℕ) (i : Fin 5) : bumpStep Q i ∈ Set.range dilation := by
  fin_cases i
  · exact ⟨point 1 0 0,rfl⟩
  · exact ⟨point 0 1 0,rfl⟩
  · exact ⟨point 0 0 1,rfl⟩
  · exact ⟨point 0 0 Q,by apply eq_coords <;> simp [bumpStep]⟩
  · exact ⟨point 0 0 Q,by apply eq_coords <;> simp [bumpStep]⟩

private theorem add_grid {c d : Lattice 3} (hc : c ∈ Set.range dilation)
    (hd : d ∈ Set.range dilation) : c+d ∈ Set.range dilation := by
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  exact ⟨u+v,map_add _ _ _⟩

private theorem sub_grid {c d : Lattice 3} (hc : c ∈ Set.range dilation)
    (hd : d ∈ Set.range dilation) : c-d ∈ Set.range dilation := by
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  exact ⟨u-v,map_sub _ _ _⟩

private theorem grid_box_cover (p : Lattice 3) :
    ∃ c ∈ Set.range dilation, ∃ r ∈ box, c+r=p := by
  let u := point (p 0/24) ((p 1+1)/4) ((p 2+1)/4)
  let r := p-dilation u
  refine ⟨dilation u,⟨u,rfl⟩,r,mem_box.mpr ?_,by dsimp [r]; abel⟩
  simp only [r,u,Pi.sub_apply,dilation_x,dilation_y,dilation_z,point_x,point_y,point_z]
  omega

private theorem grid_box_unique {c d r s : Lattice 3}
    (hc : c ∈ Set.range dilation) (hd : d ∈ Set.range dilation)
    (hr : r ∈ box) (hs : s ∈ box) (he : c+r=d+s) : c=d ∧ r=s := by
  obtain ⟨u,rfl⟩ := hc
  obtain ⟨v,rfl⟩ := hd
  have h₁ := mem_box.mp hr
  have h₂ := mem_box.mp hs
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  simp only [Pi.add_apply,dilation_x,dilation_y,dilation_z] at hx hy hz
  have huv := eq_coords (u := u) (v := v) (by omega) (by omega) (by omega)
  subst v
  exact ⟨rfl,add_left_cancel he⟩

private def home (Q : ℕ) (b : Bool) (r u : Lattice 3) : Prop :=
  r ∈ body b ∧ u = 0 ∨ ∃ i, active b i ∧ r ∈ shell i ∧ u = bumpStep Q i

private theorem home_unique {Q b r u v} (hu : home Q b r u) (hv : home Q b r v) : u=v := by
  rcases hu with ⟨hb,rfl⟩ | ⟨i,hi,hr,rfl⟩
  · rcases hv with ⟨_,rfl⟩ | ⟨j,hj,hs,_⟩
    · rfl
    · exact ((Finset.mem_sdiff.mp hb).2 (mem_holes.mpr ⟨j,hj,hs⟩)).elim
  · rcases hv with ⟨hb,_⟩ | ⟨j,hj,hs,rfl⟩
    · exact ((Finset.mem_sdiff.mp hb).2 (mem_holes.mpr ⟨i,hi,hr⟩)).elim
    · have he : i=j := by
        by_contra hn
        have hh := shell_separated hi hj hn
        have ha := (mem_shell.mp hr).1.1
        have hb := (mem_shell.mp hs).1.1
        omega
      rw [he]

theorem special_step (Q : ℕ) (b : Bool) :
    bumpStep Q (special b) = point 0 0 (4*Q) := by cases b <;> rfl

theorem cover_of_grid {Q : ℕ} {C} (hd : Disjoint (C false) (C true))
    (hg : centers C = Set.range dilation) (hp : ∀ b, Period (C b) (point 0 0 (4*Q))) :
    Cover Q C := by
  have color_unique {a b : Bool} {c} (ha : c ∈ C a) (hb : c ∈ C b) : a = b := by
    cases a <;> cases b
    · rfl
    · exact (Set.disjoint_left.mp hd ha hb).elim
    · exact (Set.disjoint_left.mp hd hb ha).elim
    · rfl
  constructor
  · intro p
    obtain ⟨d,hd',r,hr,he⟩ := grid_box_cover p
    obtain ⟨b,hb⟩ := hg ▸ hd'
    by_cases hh : r ∈ holes b
    · obtain ⟨i,hi,hri⟩ := mem_holes.mp hh
      let c := d-bumpStep Q i
      have hcg := sub_grid hd' (bumpStep_grid Q i)
      obtain ⟨a,ha⟩ : c ∈ centers C := hg ▸ hcg
      have hai : active a i := by
        rcases hi with hi|rfl
        · exact Or.inl hi
        · have hbc : c ∈ C b := by
            apply (hp b c).mp
            change d-bumpStep Q (special b)+point 0 0 (4*Q) ∈ C b
            rw [special_step,sub_add_cancel]
            exact hb
          exact Or.inr (by rw [color_unique ha hbc])
      exact ⟨a,c,_,ha,bump_mem hai hri,(by dsimp [c]; rw [← he]; abel)⟩
    · exact ⟨b,d,r,hb,body_mem (Finset.mem_sdiff.mpr ⟨hr,hh⟩),he⟩
  · intro a b c d v w ha hb hv hw he
    have owner {a : Bool} {c v : Lattice 3} (ha : c ∈ C a) (hv : v ∈ component Q a) :
        ∃ r ∈ box, ∃ u, ∃ b', c+u ∈ C b' ∧ home Q b' r u ∧ v=u+r := by
      rcases mem_component.mp hv with hv | ⟨i,hi,r,hr,rfl⟩
      · exact ⟨v,(Finset.mem_sdiff.mp hv).1,0,a,by simpa,Or.inl ⟨hv,rfl⟩,by simp⟩
      · have hc : c ∈ Set.range dilation := hg ▸ (show c ∈ centers C from ⟨a,ha⟩)
        rcases hi with hi|rfl
        · obtain ⟨b',hb'⟩ := hg ▸ add_grid hc (bumpStep_grid Q i)
          exact ⟨r,shell_subset_box hr,_,b',hb',Or.inr ⟨i,Or.inl hi,hr,rfl⟩,rfl⟩
        · refine ⟨r,shell_subset_box hr,_,a,?_,Or.inr ⟨special a,Or.inr rfl,hr,rfl⟩,rfl⟩
          rw [special_step]
          exact (hp a c).mpr ha
    obtain ⟨r,hr,u,a',ha',hu,rfl⟩ := owner ha hv
    obtain ⟨s,hs,v,b',hb',hv,rfl⟩ := owner hb hw
    obtain ⟨hcent,rfl⟩ := grid_box_unique
      (hg ▸ (show c+u ∈ centers C from ⟨a',ha'⟩))
      (hg ▸ (show d+v ∈ centers C from ⟨b',hb'⟩)) hr hs (by simpa [add_assoc] using he)
    have ht : a' = b' := color_unique (hcent ▸ ha') hb'
    subst b'
    have hstep := home_unique hu hv
    subst v
    have hcd := add_right_cancel hcent
    exact ⟨hcd,color_unique (hcd ▸ ha) hb⟩

end TranslationTiling.MSS.Rectangular
