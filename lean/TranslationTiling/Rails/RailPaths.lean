import TranslationTiling.Rails.SmallPaths

namespace TranslationTiling.Rails
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable (a b : ℕ) [NeZero a] [NeZero b]

private theorem shift_bounds (x y z : ℤ) : laneShift a x y z = 0 ∨ laneShift a x y z = 1 := by
  unfold laneShift
  split_ifs <;> simp

private theorem shift_lower (x y z t : ℤ) (ht : t≤z)
    (h : laneShift a x y z=0) : laneShift a x y t=0 := by
  unfold laneShift at *
  split_ifs at h ⊢ <;> omega

private theorem shift_upper (x y z t : ℤ) (ht : z≤t)
    (h : laneShift a x y z=1) : laneShift a x y t=1 := by
  unfold laneShift at *
  split_ifs at h ⊢ <;> omega

private theorem lane_mem (p q : Equiv.Perm (Fin a)) (x y z : ℤ)
    (hb : Box a b (point x y z)) (hx : 4*(a:ℤ)≤x) (hy : 2*(a:ℤ)≤y)
    (i : ℕ) (hr : rail a b x (laneShift a x y z)=i) :
    Fiber a b p q i (point x y z) := by
  have ha := NeZero.pos a
  refine ⟨hb,?_⟩
  by_cases h0 : z=0
  · subst z
    simpa [color,point,laneShift,show y≠0 by omega] using hr
  by_cases h5 : z=5
  · subst z
    simpa [color,point,laneShift] using hr
  simpa [color,point,h0,h5,hx,hy] using hr

private theorem lane_path (p q : Equiv.Perm (Fin a)) (x y z : ℤ)
    (hb : Box a b (point x y z)) (hx : 4*(a:ℤ)≤x) (hy : 2*(a:ℤ)≤y)
    (i : ℕ) (hr : rail a b x (laneShift a x y z)=i) :
    FacePath (Fiber a b p q i) (point x y z)
      (point x y (if laneShift a x y z=0 then 0 else 5)) := by
  simp only [box_point] at hb
  rcases shift_bounds a x y z with h|h
  · rw [if_pos h]
    apply axis_z
    intro t ht hu
    apply lane_mem a b p q x y t (by simp only [box_point]; omega) hx hy i
    rw [shift_lower a x y z t (by omega) h,←h]
    exact hr
  · rw [if_neg (by omega : laneShift a x y z≠0)]
    apply axis_z
    intro t ht hu
    apply lane_mem a b p q x y t (by simp only [box_point]; omega) hx hy i
    rw [shift_upper a x y z t (by omega) h,←h]
    exact hr

private theorem bottom_mem (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hb : Box a b (point x y 0)) (hy : y≠0) (i : ℕ) (h : rail a b x 0=i) :
    Fiber a b p q i (point x y 0) := ⟨hb,by simpa [color,point,hy] using h⟩

private theorem top_mem (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hb : Box a b (point x y 5)) (i : ℕ) (h : rail a b x 1=i) :
    Fiber a b p q i (point x y 5) := ⟨hb,by simpa [color,point] using h⟩

private def track (i : ℕ) : ℤ := 2*a+(i:ℤ)%2

private theorem bottom_route (p q : Equiv.Perm (Fin a)) (i : ℕ) (hi : 0 < i) (hib : i < b)
    (y : ℤ) (hy : 0<y ∧ y < lengthY a) :
    FacePath (Fiber a b p q (a+i)) (point (4*a+i) y 0) (point (4*a+i) (track a i) 0) := by
  have ha := NeZero.pos a
  apply axis_y
  intro t ht hu
  apply bottom_mem
  · simp [box_point,lengthX,lengthY,track] at *; omega
  · unfold track at *; omega
  exact (rail_large a b i hi hib _ 0).mpr (by omega)

private theorem across_track (p q : Equiv.Perm (Fin a)) (i : ℕ) (hi : 0 < i) (hib : i < b) :
    FacePath (Fiber a b p q (a+i)) (point (4*a+i) (track a i) 0)
      (point (4*a+i+1) (track a i) 5) := by
  let x : ℤ := 4*a+i
  let y := track a i
  have ha := NeZero.pos a
  have hel : x-4*a=(i:ℤ) := by dsimp [x]; omega
  have her : x+1-4*a=(i:ℤ)+1 := by dsimp [x]; omega
  have hpar : y%2=(i:ℤ)%2 := by dsimp [y,track]; omega
  have hleft : FacePath (Fiber a b p q (a+i)) (point x y 0) (point x y 2) := by
    apply axis_z
    intro t ht hu
    apply lane_mem a b p q
    · simp [box_point,lengthX,lengthY,x,y,track] at *; omega
    · dsimp [x]; omega
    · dsimp [y,track]; omega
    have hs : laneShift a x y t=0 := by
      unfold laneShift
      rw [hel,hpar]
      split_ifs <;> omega
    rw [hs]
    exact (rail_large a b i hi hib _ 0).mpr (by dsimp [x]; omega)
  have hright : FacePath (Fiber a b p q (a+i)) (point (x+1) y 2) (point (x+1) y 5) := by
    apply axis_z
    intro t ht hu
    apply lane_mem a b p q
    · simp [box_point,lengthX,lengthY,x,y,track] at *; omega
    · dsimp [x]; omega
    · dsimp [y,track]; omega
    have hs : laneShift a (x+1) y t=1 := by
      unfold laneShift
      rw [her,hpar]
      split_ifs <;> omega
    rw [hs]
    exact (rail_large a b i hi hib _ 1).mpr (by dsimp [x]; omega)
  have hm₁ : Fiber a b p q (a+i) (point x y 2) := by
    apply lane_mem a b p q
    · simp [box_point,lengthX,lengthY,x,y,track]; omega
    · dsimp [x]; omega
    · dsimp [y,track]; omega
    have hshift : laneShift a x y 2=0 := by simp [laneShift,hel,hpar]
    rw [hshift]
    exact (rail_large a b i hi hib _ 0).mpr (by dsimp [x]; omega)
  have hm₂ : Fiber a b p q (a+i) (point (x+1) y 2) := by
    apply lane_mem a b p q
    · simp [box_point,lengthX,lengthY,x,y,track]; omega
    · dsimp [x]; omega
    · dsimp [y,track]; omega
    have hshift : laneShift a (x+1) y 2=1 := by
      have hdiff : ((i:ℤ)+1)%2 ≠ (i:ℤ)%2 := by omega
      simp [laneShift,her,hpar,hdiff]
    rw [hshift]
    exact (rail_large a b i hi hib _ 1).mpr (by dsimp [x]; omega)
  refine hleft.trans ((FacePath.step hm₁ hm₂ ?_).trans hright)
  refine ⟨0,Or.inl ?_⟩
  ext j
  fin_cases j <;> simp [point]

theorem positive_to_root (p q : Equiv.Perm (Fin a)) (i : ℕ) (hi : 0 < i) (hib : i < b)
    (x y z : ℤ) (hv : Fiber a b p q (a+i) (point x y z)) :
    FacePath (Fiber a b p q (a+i)) (point x y z) (point (4*a+i) (2*a) 0) := by
  have ha := NeZero.pos a
  have hb := hv.1
  simp only [box_point] at hb
  have bot (x y : ℤ) (hy : 0<y ∧ y < lengthY a) (hr : rail a b x 0=a+i) :
      FacePath (Fiber a b p q (a+i)) (point x y 0) (point (4*a+i) (2*a) 0) := by
    rw [(rail_large a b i hi hib _ 0).mp hr,add_zero]
    exact (bottom_route a b p q i hi hib _ hy).trans
      (FacePath.reverse (bottom_route a b p q i hi hib (2*(a:ℤ)) (by unfold lengthY; omega)))
  have top (x y : ℤ) (hy : 0≤y ∧ y < lengthY a) (hr : rail a b x 1=a+i) :
      FacePath (Fiber a b p q (a+i)) (point x y 5) (point (4*a+i) (2*a) 0) := by
    have he : x=4*(a:ℤ)+i+1 := by
      have hh := (rail_large a b i hi hib _ 1).mp hr
      omega
    have path : FacePath (Fiber a b p q (a+i)) (point x y 5) (point x (track a i) 5) := by
      apply axis_y
      intro t ht hu
      apply top_mem
      · simp [box_point,lengthX,lengthY,track] at *; omega
      exact hr
    rw [he] at path ⊢
    exact (path.trans (FacePath.reverse (across_track a b p q i hi hib))).trans
      (FacePath.reverse (bottom_route a b p q i hi hib (2*(a:ℤ)) (by unfold lengthY; omega)))
  have hcol := hv.2
  by_cases hz : z=0
  · subst z
    by_cases hy : y=0
    · simp [color,point,hy] at hcol
      omega
    exact bot x y (by omega) (by simpa [color,point,hy] using hcol)
  by_cases hz' : z=5
  · subst z
    exact top x y (by omega) (by simpa [color,point] using hcol)
  by_cases hm : 4*(a:ℤ)≤x ∧ 2*(a:ℤ)≤y
  · have hr : rail a b x (laneShift a x y z)=a+i := by
      simpa [color,point,hz,hz',hm] using hcol
    have hp := lane_path a b p q x y z hv.1 hm.1 hm.2 _ hr
    rcases shift_bounds a x y z with h|h
    · rw [if_pos h] at hp
      exact hp.trans (bot x y (by omega) (by simpa [h] using hr))
    · rw [if_neg (by omega : laneShift a x y z≠0)] at hp
      exact hp.trans (top x y (by omega) (by simpa [h] using hr))
  · have hc := small_lt a p q x y z
    simp [color,point,hz,hz',hm] at hcol
    omega

theorem bottom_zero (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hv : Fiber a b p q 0 (point x y 0)) :
    FacePath (Fiber a b p q 0) (point x y 0) (point 0 0 0) := by
  have ha := NeZero.pos a
  have hb := NeZero.pos b
  have hbox := hv.1
  simp only [box_point] at hbox
  have hc : y=0 ∨ rail a b x 0=0 := by
    by_cases hy : y=0
    · exact Or.inl hy
    · exact Or.inr (by simpa [color,point,hy] using hv.2)
  have hy : FacePath (Fiber a b p q 0) (point x y 0) (point x 0 0) := by
    apply axis_y
    intro t ht hu
    refine ⟨by simp [box_point,lengthX,lengthY] at *; omega,?_⟩
    by_cases ht0 : t=0
    · simp [color,point,ht0]
    · have hr : rail a b x 0=0 := by
        rcases hc with hh | hh
        · omega
        · exact hh
      simp [color,point,ht0,hr]
  have hx : FacePath (Fiber a b p q 0) (point x 0 0) (point 0 0 0) := by
    apply axis_x
    intro t ht hu
    refine ⟨by simp [box_point,lengthX,lengthY] at *; omega,by simp [color,point]⟩
  exact hy.trans hx

theorem origin_mem (p q : Equiv.Perm (Fin a)) (z : ℤ) (hz : 0≤z ∧ z≤5) :
    Fiber a b p q 0 (point 0 0 z) := by
  have ha := NeZero.pos a
  have hb := NeZero.pos b
  have hr (t : ℤ) (ht : 0≤t) : rail a b 0 t=0 :=
    (rail_zero_iff a b 0 t).mpr (Or.inl (by omega))
  refine ⟨by simp [box_point,lengthX,lengthY]; omega,?_⟩
  simp [color,point,small,rowBand,show (0:ℤ)≠2*(a:ℤ)+1 by omega,show ¬4*(a:ℤ)≤0 by omega,
    show (0:ℤ)<a by exact_mod_cast ha,FourLayer.band,ha,hr 0 (by omega),hr 1 (by omega)]

theorem top_zero (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hv : Fiber a b p q 0 (point x y 5)) :
    FacePath (Fiber a b p q 0) (point x y 5) (point 0 0 0) := by
  have ha := NeZero.pos a
  have hb := NeZero.pos b
  have hbox := hv.1
  simp only [box_point] at hbox
  have hr : rail a b x 1=0 := by simpa [color,point] using hv.2
  obtain hl | hu := (rail_zero_iff a b x 1).mp hr
  · have hx : FacePath (Fiber a b p q 0) (point x y 5) (point 0 y 5) := by
      apply axis_x
      intro t ht hu
      refine ⟨by simp [box_point,lengthX,lengthY] at *; omega,?_⟩
      have ht0 : rail a b t 1=0 := (rail_zero_iff a b t 1).mpr (Or.inl (by omega))
      simpa [color,point] using ht0
    have hy : FacePath (Fiber a b p q 0) (point 0 y 5) (point 0 0 5) := by
      apply axis_y
      intro t ht hu
      refine ⟨by simp [box_point,lengthX,lengthY] at *; omega,?_⟩
      have ht0 : rail a b 0 1=0 := (rail_zero_iff a b 0 1).mpr (Or.inl (by omega))
      simpa [color,point] using ht0
    have hz : FacePath (Fiber a b p q 0) (point 0 0 5) (point 0 0 0) := by
      apply axis_z
      intro t ht hu
      apply origin_mem a b p q t
      omega
    exact (hx.trans hy).trans hz
  · let c : ℤ := (lengthX a b:ℤ)-1
    have hx : FacePath (Fiber a b p q 0) (point x y 5) (point c y 5) := by
      apply axis_x
      intro t ht hu'
      refine ⟨by dsimp [c] at *; simp [box_point,lengthX,lengthY] at *; omega,?_⟩
      have ht0 : rail a b t 1=0 := (rail_zero_iff a b t 1).mpr (Or.inr (by dsimp [c] at *; simp [lengthX] at *; omega))
      simpa [color,point] using ht0
    have hy : FacePath (Fiber a b p q 0) (point c y 5) (point c (2*a) 5) := by
      apply axis_y
      intro t ht hu
      apply top_mem
      · simp [c,box_point,lengthX,lengthY] at *; omega
      exact (rail_zero_iff a b c 1).mpr (Or.inr (by simp [c,lengthX]; omega))
    have hz : FacePath (Fiber a b p q 0) (point c (2*a) 5) (point c (2*a) 0) := by
      apply axis_z
      intro t ht hu
      apply lane_mem a b p q
      · simp [c,box_point,lengthX,lengthY] at *; omega
      · simp [c,lengthX]; omega
      · exact le_rfl
      · apply (rail_zero_iff a b c _).mpr
        have hs := shift_bounds a c (2*a) t
        right
        rcases hs with hs|hs <;> rw [hs] <;> dsimp [c,lengthX] <;> omega
    exact ((hx.trans hy).trans hz).trans (bottom_zero a b p q _ _ (by
      apply bottom_mem
      · simp [c,box_point,lengthX,lengthY]; omega
      · omega
      apply (rail_zero_iff a b c 0).mpr
      right
      simp [c,lengthX]
      omega))

theorem zero_to_origin (p q : Equiv.Perm (Fin a)) (v : Lattice 3)
    (hv : Fiber a b p q 0 v) : FacePath (Fiber a b p q 0) v 0 := by
  have ha := NeZero.pos a
  have hvv : v=point (v 0) (v 1) (v 2) := by ext k; fin_cases k <;> rfl
  rw [hvv] at hv ⊢
  rw [←show point 0 0 0=(0:Lattice 3) by ext j; fin_cases j <;> rfl]
  generalize hx : v 0 = x at *
  generalize hy : v 1 = y at *
  generalize hz : v 2 = z at *
  have hb := hv.1
  simp only [box_point] at hb
  by_cases h0 : z=0
  · rw [h0] at hv ⊢
    exact bottom_zero a b p q x y hv
  by_cases h5 : z=5
  · rw [h5] at hv ⊢
    exact top_zero a b p q x y hv
  by_cases hm : 4*(a:ℤ)≤x ∧ 2*(a:ℤ)≤y
  · have hr : rail a b x (laneShift a x y z)=0 := by simpa [color,point,h0,h5,hm] using hv.2
    have hp := lane_path a b p q x y z hv.1 hm.1 hm.2 0 hr
    rcases shift_bounds a x y z with h|h
    · rw [if_pos h] at hp
      exact hp.trans (bottom_zero a b p q x y (bottom_mem a b p q x y
        (by simp only [box_point]; omega) (by omega) 0 (by simpa [h] using hr)))
    · rw [if_neg (by omega : laneShift a x y z≠0)] at hp
      exact hp.trans (top_zero a b p q x y (top_mem a b p q x y
        (by simp only [box_point]; omega) 0 (by simpa [h] using hr)))
  · let j : Fin a := 0
    have hp := small_to_hub a b p q j (point x y z) hv
      (by simp [point]; omega) (by simp [point]; omega)
    have hp' : FacePath (Fiber a b p q 0) (point x y z) (point 0 0 2) := by
      simpa [hub,j] using hp
    refine hp'.trans (axis_z a b p q 0 0 0 2 0 fun t ht hu => ?_)
    exact origin_mem a b p q t (by omega)

theorem color_cases (p q : Equiv.Perm (Fin a)) (v : Lattice 3) :
    color a b p q v < a ∨ ∃ i : ℕ, 0 < i ∧ i < b ∧ color a b p q v=a+i := by
  have hrail (x z : ℤ) : rail a b x z < a ∨ ∃ i : ℕ, 0 < i ∧ i < b ∧ rail a b x z=a+i := by
    dsimp only [rail]
    split_ifs with h
    · right
      refine ⟨_,by omega,by omega,rfl⟩
    · left
      exact NeZero.pos a
  unfold color
  split_ifs
  · left; exact NeZero.pos a
  · exact hrail _ _
  · exact hrail _ _
  · exact hrail _ _
  · left; exact small_lt a p q _ _ _

theorem small_nonzero_position (p q : Equiv.Perm (Fin a)) (j : Fin a) (hj : j.val≠0)
    (v : Lattice 3) (hv : Fiber a b p q j.val v) :
    (1≤v 2 ∧ v 2≤4) ∧ (v 0<4*(a:ℤ) ∨ v 1<2*(a:ℤ)) := by
  have hc := hv.2
  have hbox := hv.1
  dsimp [Box] at hbox
  have hr (x z : ℤ) (he : rail a b x z=j.val) : False := by
    apply hj
    exact he.symm.trans (rail_small a b x z (by rw [he]; exact j.isLt))
  unfold color at hc
  split_ifs at hc with h0 hy h7 hline
  · exact (hj hc.symm).elim
  · exact (hr _ _ hc).elim
  · exact (hr _ _ hc).elim
  · exact (hr _ _ hc).elim
  · constructor <;> omega

theorem fiber_connected (p q : Equiv.Perm (Fin a)) (i : ℕ) {v w : Lattice 3}
    (hv : Fiber a b p q i v) (hw : Fiber a b p q i w) : FacePath (Fiber a b p q i) v w := by
  by_cases hi : i=0
  · subst i
    exact (zero_to_origin a b p q v hv).trans (FacePath.reverse (zero_to_origin a b p q w hw))
  by_cases hs : i < a
  · let j : Fin a := ⟨i,hs⟩
    have hposv := small_nonzero_position a b p q j hi v hv
    have hposw := small_nonzero_position a b p q j hi w hw
    exact (small_to_hub a b p q j v hv hposv.1 hposv.2).trans
      (FacePath.reverse (small_to_hub a b p q j w hw hposw.1 hposw.2))
  · obtain ⟨k,hk,hkb,he⟩ := (color_cases a b p q v).resolve_left (by rw [hv.2]; exact hs)
    have hik : i=a+k := hv.2.symm.trans he
    have hvv : v=point (v 0) (v 1) (v 2) := by ext r; fin_cases r <;> rfl
    have hww : w=point (w 0) (w 1) (w 2) := by ext r; fin_cases r <;> rfl
    rw [hik] at hv hw ⊢
    rw [hvv] at hv ⊢
    rw [hww] at hw ⊢
    exact (positive_to_root a b p q k hk hkb _ _ _ hv).trans
      (FacePath.reverse (positive_to_root a b p q k hk hkb _ _ _ hw))

end
end TranslationTiling.Rails
