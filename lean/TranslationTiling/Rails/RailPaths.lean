import TranslationTiling.Rails.SmallPaths

namespace TranslationTiling.Rails
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable (a b : ℕ) [NeZero a] [NeZero b]

private theorem planar_upper_path (p q : Equiv.Perm (Fin a)) (x y : ℤ) (i : ℕ)
    (hx : 3*(a:ℤ)+2≤x ∧ x<(lengthX a b:ℤ)) (hy : 3≤y ∧ y<(lengthY a:ℤ))
    (hc : rowColor a p y true=i) :
    FacePath (Fiber a b p q i) (point x y 1) (planarRoot i) := by
  have hcut : 3*(a:ℤ)+2 < lengthX a b := by simp [lengthX]; omega
  have hu (t : ℤ) (ht : 3*(a:ℤ)+2≤t ∧ t<(lengthX a b:ℤ)) :
      Fiber a b p q i (point t y 1) := by
    apply fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega)
    by_cases hh : t=3*(a:ℤ)+2 ∨ t=(lengthX a b:ℤ)-1
    · rwa [collar a b p q _ _ _ hh]
    · rwa [upper_rail a b p q _ _ (by omega),if_neg (by omega),if_neg (by omega)]
  have hl : Fiber a b p q i (point (3*(a:ℤ)+2) y 0) := by
    apply fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega)
    rwa [collar a b p q _ _ _ (Or.inl rfl)]
  have hprev : color a b p q (point (3*(a:ℤ)+1) y 0)=i := by
    have ha := NeZero.pos a
    rwa [lower_palette a b p q _ _ (by omega),show decide ((a:ℤ)+2≤3*a+1)=true by
      exact decide_eq_true (by omega)]
  have hstep : FacePath (Fiber a b p q i) (point (3*(a:ℤ)+2) y 0) (point (3*(a:ℤ)+1) y 0) := by
    apply axis_x a b p q
    intro t ht ht'
    have he : t=3*(a:ℤ)+2 ∨ t=3*(a:ℤ)+1 := by omega
    rcases he with rfl|rfl
    · exact hl
    · exact fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega) hprev
  let j : Fin a := ⟨i,hc ▸ row_lt a p y true⟩
  exact (axis_x a b p q _ _ _ _ _ (fun t ht ht' => hu t (by omega))).trans
    ((FacePath.reverse (step_z a b p q _ _ _ 0 hl (hu _ (by omega)))).trans
      (hstep.trans (lower_to_planarRoot a b p q _ _ (by omega) (by omega) j hprev)))

private theorem collar_path (p q : Equiv.Perm (Fin a)) (x y z : ℤ) (i : ℕ)
    (hx : x=3*(a:ℤ)+2 ∨ x=(lengthX a b:ℤ)-1)
    (hxb : 0≤x ∧ x<(lengthX a b:ℤ)) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (hz : 0≤z ∧ z≤1) (hc : rowColor a p y true=i) :
    FacePath (Fiber a b p q i) (point x y z) (planarRoot i) := by
  have hy3 : (3:ℤ)<lengthY a := by simp [lengthY]; omega
  have one : FacePath (Fiber a b p q i) (point x y z) (point x y 1) := by
    apply axis_z a b p q
    intro t ht hu
    apply fiber_point a b p q _ _ _ _ hxb hy (by omega)
    rwa [collar a b p q _ _ _ hx]
  have hxc : 3*(a:ℤ)+2≤x := by rcases hx with rfl|rfl <;> simp [lengthX] <;> omega
  apply one.trans
  by_cases h : 3≤y
  · exact planar_upper_path a b p q x y i ⟨hxc,hxb.2⟩ ⟨h,hy.2⟩ hc
  · have hi : i=0 := by
      rw [←hc]
      simp [rowColor,planar,show ¬4≤y by omega,show ¬((a:ℤ)+4≤y) by omega]
    rw [hi]
    apply (axis_y a b p q _ _ _ _ 3 ?_).trans
      (planar_upper_path a b p q x 3 0 ⟨hxc,hxb.2⟩ ⟨le_rfl,hy3⟩ (row_three a p true))
    intro t ht hu
    apply fiber_point a b p q _ _ _ _ hxb (by omega) (by omega)
    rw [collar a b p q _ _ _ hx]
    simp [rowColor,planar,show ¬4≤t by omega,show ¬((a:ℤ)+4≤t) by omega]

private theorem upper_palette_path (p q : Equiv.Perm (Fin a)) (x y : ℤ) (i : ℕ)
    (hx : 0≤x ∧ x<3*(a:ℤ)+2) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (hc : color a b p q (point x y 1)=i) :
    FacePath (Fiber a b p q i) (point x y 1) (planarRoot i) := by
  have hxb : 0≤x ∧ x<(lengthX a b:ℤ) := by simp [lengthX]; omega
  have finish (j : Fin a) (y' : ℤ) (e : j.val=i) (hy' : 0≤y' ∧ y'<(lengthY a:ℤ))
      (hl : color a b p q (point x y' 0)=i)
      (hu : ∀ t, min y y'≤t → t≤max y y' → color a b p q (point x t 1)=i) :
      FacePath (Fiber a b p q i) (point x y 1) (planarRoot i) := by
    have bottom := fiber_point a b p q _ _ _ _ hxb hy' (by omega) hl
    have top := fiber_point a b p q _ _ _ _ hxb hy' (by omega)
      (hu _ (min_le_right ..) (le_max_right ..))
    refine (axis_y a b p q _ _ _ _ _ (fun t ht ht' =>
      fiber_point a b p q _ _ _ _ hxb (by omega) (by omega) (hu t ht ht'))).trans ?_
    refine (FacePath.reverse (step_z a b p q _ _ _ 0 bottom top)).trans ?_
    rw [←e] at hl ⊢
    exact lower_to_planarRoot a b p q x y' hx hy' j hl
  by_cases h : x<2*(a:ℤ)+2
  · have hf (t : ℤ) : color a b p q (point x t 1)=i := by
      by_cases hh : x<2
      · rw [upper_zero a b p q _ _ hh,←hc,upper_zero a b p q _ _ hh]
      · rw [upper_fixed a b p q _ _ (by omega),←hc,upper_fixed a b p q _ _ (by omega)]
    have hi : i<a := by
      by_cases hh : x<2
      · rw [upper_zero a b p q _ _ hh] at hc
        rw [←hc]; exact NeZero.pos a
      · rw [upper_fixed a b p q _ _ (by omega)] at hc
        rw [←hc]; exact Nat.mod_lt _ (NeZero.pos a)
    let j : Fin a := ⟨i,hi⟩
    refine finish j (4+(i:ℤ)) rfl (by simp [lengthY]; omega) ?_ (fun t _ _ => hf t)
    rw [lower_palette a b p q _ _ hx.2]
    exact row_first a p j _
  · let j : Fin a := ⟨(x-2*a-2).toNat,by omega⟩
    have hxj : x = 2*(a:ℤ)+2+j.val := by dsimp [j]; omega
    by_cases ht : y<(a:ℤ)+4
    · have e : j.val=i := by simpa only [hxj,upper_port,if_pos ht] using hc
      refine finish j (4+(j.val:ℤ)) e (by have := j.isLt; simp [lengthY]; omega) ?_ ?_
      · rw [lower_palette a b p q _ _ hx.2,row_first,e]
      · intro t h₁ h₂
        rw [hxj,upper_port,if_pos (by have := j.isLt; omega),e]
    · have e : (q j).val=i := by simpa only [hxj,upper_port,if_neg ht] using hc
      let k := p.symm (q j)
      refine finish (q j) ((a:ℤ)+4+k.val) e
        (by have := k.isLt; simp [lengthY]; omega) ?_ ?_
      · rw [lower_palette a b p q _ _ hx.2,row_second,
          show decide ((a:ℤ)+2≤x) = true from decide_eq_true (by omega)]
        simp [k,e]
      · intro t h₁ h₂
        rw [hxj,upper_port,if_neg (by omega),e]

private def railRoot (a i : ℕ) : Lattice 3 := point (3*(a:ℤ)+3+((i-a:ℕ):ℤ)) 3 0

private theorem rail_bottom_path (p q : Equiv.Perm (Fin a)) (x y : ℤ) (i : ℕ)
    (hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (hc : rail a b x 0=i) :
    FacePath (Fiber a b p q i) (point x y 0) (if i=0 then planarRoot i else railRoot a i) := by
  have hy3 : (3:ℤ)<lengthY a := by simp [lengthY]; omega
  have hb (t : ℤ) (ht : 0≤t ∧ t<(lengthY a:ℤ)) : Fiber a b p q i (point x t 0) :=
    fiber_point a b p q _ _ _ _ (by omega) ht (by omega) ((lower_rail a b p q x t hx).trans hc)
  have path := axis_y a b p q _ x y 0 3 (fun t ht ht' => hb t (by omega))
  by_cases hi : i=0
  · rw [hi] at path hb ⊢
    rw [if_pos rfl]
    have ht : Fiber a b p q 0 (point x 3 1) := by
      apply fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega)
      rw [upper_rail a b p q _ _ hx]
      simpa only [if_neg (by decide : (3:ℤ)≠1),
        if_neg (by decide : ¬ ((3:ℤ)=0 ∨ (3:ℤ)=2))] using row_three a p true
    exact path.trans ((step_z a b p q _ _ _ 0 (hb 3 (by omega)) ht).trans
      (planar_upper_path a b p q x 3 0 (by omega) (by omega) (row_three a p true)))
  · rw [if_neg hi]
    have he : x=3*(a:ℤ)+3+(i-a:ℕ) := by
      simp only [rail] at hc
      split at hc <;> omega
    rw [railRoot,←he]
    exact path

private theorem rail_upper_to_bottom (p q : Equiv.Perm (Fin a)) (x y : ℤ) (i : ℕ)
    (hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1) (hy : 0≤y ∧ y≤2)
    (hc : color a b p q (point x y 1)=i) :
    ∃ u v : ℤ, (3*(a:ℤ)+3≤u ∧ u<(lengthX a b:ℤ)-1) ∧
      (0≤v ∧ v<(lengthY a:ℤ)) ∧ rail a b u 0=i ∧
      FacePath (Fiber a b p q i) (point x y 1) (point u v 0) := by
  have hY : (2:ℤ)<lengthY a := by simp [lengthY]; omega
  have down (u v : ℤ) (hu : 3*(a:ℤ)+3≤u ∧ u<(lengthX a b:ℤ)-1)
      (hv : 0≤v ∧ v≤2) (hlo : rail a b u 0=i)
      (hup : color a b p q (point u v 1)=i) :
      FacePath (Fiber a b p q i) (point u v 1) (point u v 0) := by
    have hl := (lower_rail a b p q u v hu).trans hlo
    exact (step_z a b p q _ _ _ 0
      (fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega) hl)
      (fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega) hup)).reverse
  let shift (w t : ℤ) := (w-3*(a:ℤ)-3+t/2)%2
  have special (w t : ℤ) (hw : 3*(a:ℤ)+3≤w ∧ w<(lengthX a b:ℤ)-1) (ht : 0≤t ∧ t≤2) :
      color a b p q (point w t 1)=rail a b w (if t=1 then 1 else shift w t) := by
    have h : t=1 ∨ t=0 ∨ t=2 := by omega
    rcases h with rfl|rfl|rfl <;> simp [upper_rail a b p q _ _ hw,shift]
  let s := if y=1 then 1 else shift x y
  have hs : s=0 ∨ s=1 := by dsimp [s,shift]; split <;> omega
  have hr : rail a b x s=i := (special x y hx hy).symm.trans hc
  rcases hs with hs|hs
  · rw [hs] at hr
    exact ⟨x,y,hx,by omega,hr,down x y hx hy hr hc⟩
  · rw [hs] at hr
    by_cases he : x=3*(a:ℤ)+3
    · have hzero : rail a b x 0=rail a b x 1 := by
        rw [(rail_zero_iff a b x 0).mpr (by omega),(rail_zero_iff a b x 1).mpr (by omega)]
      rw [←hzero] at hr
      exact ⟨x,y,hx,by omega,hr,down x y hx hy hr hc⟩
    · have hx' : 3*(a:ℤ)+3≤x-1 ∧ x-1<(lengthX a b:ℤ)-1 := by omega
      let t : ℤ := 2*((x-1-3*(a:ℤ)-3)%2)
      have ht : t=0 ∨ t=2 := by dsimp [t]; omega
      have hprev : rail a b (x-1) 0=i := by
        have heq : rail a b (x-1) 0=rail a b x 1 := by
          unfold rail
          rw [show x-1-3*(a:ℤ)-3-0=x-3*a-3-1 by omega]
        exact heq.trans hr
      have ht₁ : color a b p q (point x t 1)=i := by
        rw [special x t hx (by omega),if_neg (by omega)]
        have heq : shift x t=1 := by dsimp [shift,t]; omega
        rwa [heq]
      have ht₀ : color a b p q (point (x-1) t 1)=i := by
        rw [special _ _ hx' (by omega),if_neg (by omega)]
        have heq : shift (x-1) t=0 := by dsimp [shift,t]; omega
        rwa [heq]
      have mid : color a b p q (point x 1 1)=i := by rw [special _ _ hx (by omega),if_pos rfl,hr]
      have vertical (v : ℤ) (hv : 0≤v ∧ v≤2) (hcol : color a b p q (point x v 1)=i) :
          FacePath (Fiber a b p q i) (point x v 1) (point x 1 1) := by
        apply axis_y a b p q
        intro u hl hh
        apply fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega)
        have heq : u=v ∨ u=1 := by omega
        rcases heq with rfl|rfl <;> assumption
      have cross : FacePath (Fiber a b p q i) (point x t 1) (point (x-1) t 1) := by
        apply axis_x a b p q
        intro u hl hh
        apply fiber_point a b p q _ _ _ _ (by omega) (by omega) (by omega)
        have heq : u=x ∨ u=x-1 := by omega
        rcases heq with rfl|rfl <;> assumption
      exact ⟨x-1,t,hx',by omega,hprev,
        (vertical y hy hc).trans ((vertical t (by omega) ht₁).reverse.trans
          (cross.trans (down _ _ hx' (by omega) hprev ht₀)))⟩

private def destination (a i : ℕ) : Lattice 3 :=
  if i<a then planarRoot i else railRoot a i

private theorem path_to_destination (p q : Equiv.Perm (Fin a)) (i : ℕ) (v : Lattice 3)
    (hv : Fiber a b p q i v) : FacePath (Fiber a b p q i) v (destination a i) := by
  let x := v 0
  let y := v 1
  let z := v 2
  have he : v=point x y z := by ext k; fin_cases k <;> rfl
  rw [he] at hv ⊢
  clear he
  have hbox := (box_point a b x y z).mp hv.1
  have ha := NeZero.pos a
  have h : z=0 ∨ z=1 := by omega
  by_cases hc : x<3*(a:ℤ)+2
  · have hi : i<a := by
      rw [←hv.2]
      rcases h with hz|hz
      · rw [hz,lower_palette a b p q _ _ hc]; exact row_lt a p _ _
      · rw [hz]
        by_cases h₁ : x<2
        · rw [upper_zero a b p q _ _ h₁]; exact ha
        · by_cases h₂ : x<2*(a:ℤ)+2
          · rw [upper_fixed a b p q _ _ (by omega)]; exact Nat.mod_lt _ ha
          · let j : Fin a := ⟨(x-2*a-2).toNat,by omega⟩
            have he : x=2*(a:ℤ)+2+j.val := by dsimp [j]; omega
            rw [he,upper_port]; exact (if y<(a:ℤ)+4 then j else q j).isLt
    rw [destination,if_pos hi]
    rcases h with hz|hz
    · rw [hz] at hv ⊢
      exact lower_to_planarRoot a b p q _ _ (by omega) (by omega) ⟨i,hi⟩ hv.2
    · rw [hz] at hv ⊢
      exact upper_palette_path a b p q _ _ i (by omega) (by omega) hv.2
  · by_cases hj : x=3*(a:ℤ)+2 ∨ x=(lengthX a b:ℤ)-1
    · have hh := (collar a b p q x y z hj).symm.trans hv.2
      rw [destination,if_pos (hh ▸ row_lt a p y true)]
      exact collar_path a b p q _ _ _ i hj (by omega) (by omega) (by omega) hh
    · have hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1 := by omega
      have bottom (u t : ℤ) (hu : 3*(a:ℤ)+3≤u ∧ u<(lengthX a b:ℤ)-1)
          (ht : 0≤t ∧ t<(lengthY a:ℤ)) (hr : rail a b u 0=i) :
          FacePath (Fiber a b p q i) (point u t 0) (destination a i) := by
        have he : i=0 ∨ (a ≤ i) := by simp only [rail] at hr; split at hr <;> omega
        rcases he with he|he
        · simpa [destination,ha,he] using rail_bottom_path a b p q u t i hu ht hr
        · simpa [destination,show i≠0 by omega,not_lt.mpr he] using rail_bottom_path a b p q u t i hu ht hr
      rcases h with hz|hz
      · rw [hz] at hv ⊢
        exact bottom x y hx (by omega) ((lower_rail a b p q x y hx).symm.trans hv.2)
      · rw [hz] at hv ⊢
        by_cases hy : 3≤y
        · have hr := hv.2
          rw [upper_rail a b p q _ _ hx,if_neg (by omega),if_neg (by omega)] at hr
          rw [destination,if_pos (hr ▸ row_lt a p y true)]
          exact planar_upper_path a b p q x y i (by omega) (by omega) hr
        · obtain ⟨u,t,hu,ht,hr,hpath⟩ :=
            rail_upper_to_bottom a b p q x y i hx (by omega) hv.2
          exact hpath.trans (bottom u t hu ht hr)

theorem fiber_connected (p q : Equiv.Perm (Fin a)) (i : ℕ) {v w : Lattice 3}
    (hv : Fiber a b p q i v) (hw : Fiber a b p q i w) : FacePath (Fiber a b p q i) v w :=
  (path_to_destination a b p q i v hv).trans (path_to_destination a b p q i w hw).reverse

theorem color_cases (p q : Equiv.Perm (Fin a)) (v : Lattice 3) :
    color a b p q v < a ∨ ∃ k, 0<k ∧ k<b ∧ color a b p q v=a+k := by
  have h (x z : ℤ) : rail a b x z < a ∨ ∃ k, 0<k ∧ k<b ∧ rail a b x z=a+k := by
    simp only [rail]
    split
    · exact Or.inr ⟨_,by omega,by omega,rfl⟩
    · exact Or.inl (NeZero.pos a)
  unfold color palette
  split
  · split
    · exact Or.inl (row_lt a p _ _)
    · split
      · exact Or.inl (NeZero.pos a)
      · split
        · exact Or.inl (Nat.mod_lt _ (NeZero.pos a))
        · split
          · exact Or.inl (by omega)
          · exact Or.inl (Fin.isLt _)
  · split
    · exact Or.inl (row_lt a p _ _)
    · split
      · exact h _ _
      · split
        · exact h _ _
        · split
          · exact h _ _
          · exact Or.inl (row_lt a p _ _)

end
end TranslationTiling.Rails
