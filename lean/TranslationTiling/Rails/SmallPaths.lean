import TranslationTiling.Rails.Partition

namespace TranslationTiling.Rails
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable (a b : ℕ) [NeZero a] [NeZero b]

def point (x y z : ℤ) : Lattice 3 := ![x,y,z]

@[simp] theorem box_point (x y z : ℤ) : Box a b (point x y z) ↔
    0≤x ∧ x<(lengthX a b:ℤ) ∧ 0≤y ∧ y<(lengthY a:ℤ) ∧ 0≤z ∧ z≤1 := Iff.rfl

theorem axis_x (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z c : ℤ)
    (h : ∀ t, min x c≤t → t≤max x c → Fiber a b p q i (point t y z)) :
    FacePath (Fiber a b p q i) (point x y z) (point c y z) := by
  have hh := FacePath.axis (Fiber a b p q i) (point x y z) 0 c (by
    intro t ht hu
    have he : Function.update (point x y z) 0 t=point t y z := by
      ext k; fin_cases k <;> simp [point]
    rw [he]
    exact h t ht hu)
  convert hh using 1 <;> ext k <;> fin_cases k <;> simp [point]

theorem axis_y (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z c : ℤ)
    (h : ∀ t, min y c≤t → t≤max y c → Fiber a b p q i (point x t z)) :
    FacePath (Fiber a b p q i) (point x y z) (point x c z) := by
  have hh := FacePath.axis (Fiber a b p q i) (point x y z) 1 c (by
    intro t ht hu
    have he : Function.update (point x y z) 1 t=point x t z := by
      ext k; fin_cases k <;> simp [point]
    rw [he]
    exact h t ht hu)
  convert hh using 1 <;> ext k <;> fin_cases k <;> simp [point]

theorem axis_z (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z c : ℤ)
    (h : ∀ t, min z c≤t → t≤max z c → Fiber a b p q i (point x y t)) :
    FacePath (Fiber a b p q i) (point x y z) (point x y c) := by
  have hh := FacePath.axis (Fiber a b p q i) (point x y z) 2 c (by
    intro t ht hu
    have he : Function.update (point x y z) 2 t=point x y t := by
      ext k; fin_cases k <;> simp [point]
    rw [he]
    exact h t ht hu)
  convert hh using 1 <;> ext k <;> fin_cases k <;> simp [point]

theorem step_z (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z : ℤ)
    (h : Fiber a b p q i (point x y z)) (h' : Fiber a b p q i (point x y (z+1))) :
    FacePath (Fiber a b p q i) (point x y z) (point x y (z+1)) := by
  apply FacePath.step h h'
  refine ⟨2,Or.inl ?_⟩
  ext k; fin_cases k <;> simp [point]

theorem fiber_point (p q : Equiv.Perm (Fin a)) (x y z : ℤ) (i : ℕ)
    (hx : 0≤x ∧ x<(lengthX a b:ℤ)) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (hz : 0≤z ∧ z≤1) (hc : color a b p q (point x y z)=i) :
    Fiber a b p q i (point x y z) :=
  ⟨(box_point a b x y z).mpr ⟨hx.1,hx.2,hy.1,hy.2,hz.1,hz.2⟩,hc⟩

abbrev rowColor (p : Equiv.Perm (Fin a)) (y : ℤ) (right : Bool) :=
  planar a (fun i => (p ⟨i%a,Nat.mod_lt _ (NeZero.pos a)⟩).val) y right

theorem row_first (p : Equiv.Perm (Fin a)) (i : Fin a) (r : Bool) :
    rowColor a p (4+(i.val:ℤ)) r = i.val := by
  have hi := i.isLt
  simp [rowColor,planar,show (4:ℤ) ≤ 4+(i.val:ℤ) by omega,
    show (4:ℤ)+(i.val:ℤ)<a+4 by omega]

theorem row_second (p : Equiv.Perm (Fin a)) (i : Fin a) (r : Bool) :
    rowColor a p ((a:ℤ)+4+i.val) r = (if r then p i else i).val := by
  have hi := i.isLt
  have he : (a:ℤ)+4+i.val-a-4 = i.val := by omega
  cases r <;> simp [rowColor,planar,he,show ¬((a:ℤ)+4+i.val<a+4) by omega,
    show (a:ℤ)+4≤a+4+i.val by omega,show (a:ℤ)+4+i.val<2*(a:ℤ)+4 by omega,
    Nat.mod_eq_of_lt hi]

@[simp] theorem row_three (p : Equiv.Perm (Fin a)) (r : Bool) :
    rowColor a p 3 r = 0 := by simp [rowColor,planar]; omega

theorem row_lt (p : Equiv.Perm (Fin a)) (y : ℤ) (r : Bool) :
    rowColor a p y r < a := by
  unfold rowColor planar
  split
  · omega
  · split
    · cases r
      · simp only [Bool.false_eq_true,ite_false]; omega
      · simp only [ite_true]; exact Fin.isLt _
    · exact NeZero.pos a

theorem lower_palette (p q : Equiv.Perm (Fin a)) (x y : ℤ) (hx : x<3*(a:ℤ)+2) :
    color a b p q (point x y 0)=rowColor a p y (decide ((a:ℤ)+2≤x)) := by
  simp [color,palette,point,hx,rowColor] <;> rfl

theorem upper_zero (p q : Equiv.Perm (Fin a)) (x y : ℤ) (hx : x<2) :
    color a b p q (point x y 1)=0 := by
  have ha := NeZero.pos a
  simp [color,palette,point,hx,show x<3*(a:ℤ)+2 by omega]

theorem upper_fixed (p q : Equiv.Perm (Fin a)) (x y : ℤ) (hx : 2≤x ∧ x<2*(a:ℤ)+2) :
    color a b p q (point x y 1)=(x-2).toNat%a := by
  simp [color,palette,point,hx.2,not_lt.mpr hx.1,show x<3*(a:ℤ)+2 by omega]

theorem upper_port (p q : Equiv.Perm (Fin a)) (i : Fin a) (y : ℤ) :
    color a b p q (point (2*(a:ℤ)+2+i.val) y 1)=
      (if y<(a:ℤ)+4 then i else q i).val := by
  have hi := i.isLt
  have he : 2*(a:ℤ)+2+i.val-2*a-2=i.val := by omega
  have hx : 2*(a:ℤ)+2+i.val<3*a+2 := by omega
  have h₂ : ¬(2*(a:ℤ)+2+i.val<2) := by omega
  have h₃ : ¬(2*(a:ℤ)+2+i.val<2*a+2) := by omega
  by_cases h : y<(a:ℤ)+4 <;> simp [color,palette,point,he,hx,h₂,h₃,h,Nat.mod_eq_of_lt hi]

theorem collar (p q : Equiv.Perm (Fin a)) (x y z : ℤ)
    (hx : x=3*(a:ℤ)+2 ∨ x=(lengthX a b:ℤ)-1) :
    color a b p q (point x y z)=rowColor a p y true := by
  have hn : ¬x<3*(a:ℤ)+2 := by
    rcases hx with rfl|rfl <;> simp [lengthX] <;> omega
  simp [color,palette,point,hx,hn]

theorem lower_rail (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1) :
    color a b p q (point x y 0)=rail a b x 0 := by
  simp [color,palette,point,show ¬x<3*(a:ℤ)+2 by omega,show x≠3*(a:ℤ)+2 by omega,
    show x≠(lengthX a b:ℤ)-1 by omega]

theorem upper_rail (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1) :
    color a b p q (point x y 1)=
      if y=1 then rail a b x 1
      else if y=0 ∨ y=2 then rail a b x ((x-3*a-3+y/2)%2)
      else rowColor a p y true := by
  simp [color,palette,point,show ¬x<3*(a:ℤ)+2 by omega,show x≠3*(a:ℤ)+2 by omega,
    show x≠(lengthX a b:ℤ)-1 by omega,rowColor] <;> rfl

private theorem fixed_witness (p q : Equiv.Perm (Fin a)) (i : Fin a) (r : Bool) (y : ℤ) :
    let x : ℤ := if r then (a:ℤ)+2+i.val else 2+i.val
    color a b p q (point x y 1)=i.val := by
  have hi := i.isLt
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [upper_fixed a b p q _ _ (by omega),show 2+(i.val:ℤ)-2=i.val by omega]
    simp [Nat.mod_eq_of_lt hi]
  · rw [upper_fixed a b p q _ _ (by omega),show (a:ℤ)+2+i.val-2=(a+i.val:ℕ) by omega]
    rw [Int.toNat_natCast]
    simp [Nat.add_mod,Nat.mod_eq_of_lt hi]

def planarRoot (i : ℕ) : Lattice 3 := point 0 (4+i) 0

theorem lower_to_planarRoot (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hx : 0≤x ∧ x<3*(a:ℤ)+2) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (i : Fin a) (hc : color a b p q (point x y 0)=i.val) :
    FacePath (Fiber a b p q i.val) (point x y 0) (planarRoot i.val) := by
  change FacePath (Fiber a b p q i.val) (point x y 0) (point 0 (4+(i.val:ℤ)) 0)
  let r := decide ((a:ℤ)+2≤x)
  let c : ℤ := if r then (a:ℤ)+2+i.val else 2+i.val
  have hi := i.isLt
  have hcol : 0≤c ∧ c<3*(a:ℤ)+2 := by dsimp [c]; split <;> omega
  have hXl : (3*(a:ℤ)+2) < lengthX a b := by simp [lengthX]; omega
  have hy' : 0≤4+(i.val:ℤ) ∧ 4+(i.val:ℤ)<lengthY a := by simp [lengthY]; omega
  have hside (t : ℤ) (ht : min x c ≤ t) (hu : t ≤ max x c) :
      decide ((a:ℤ)+2≤t) = r := by
    by_cases h : (a:ℤ)+2≤x
    · have hcr : (a:ℤ)+2≤c := by simp [c,r,h] <;> omega
      simp [r,h,show (a:ℤ)+2≤t by omega]
    · have hcr : c<(a:ℤ)+2 := by simp [c,r,h] <;> omega
      simp [r,h,show ¬ (a:ℤ)+2≤t by omega]
  have hl (t : ℤ) (ht : min x c≤t) (hu : t≤max x c) :
      Fiber a b p q i.val (point t y 0) := by
    apply fiber_point a b p q _ _ _ _ (by omega) hy (by omega)
    rw [lower_palette a b p q _ _ (by omega),hside t ht hu]
    rwa [lower_palette a b p q _ _ hx.2] at hc
  have hf (t : ℤ) (ht : 0≤t ∧ t<(lengthY a:ℤ)) :
      Fiber a b p q i.val (point c t 1) :=
    fiber_point a b p q _ _ _ _ (by omega) ht (by omega) (fixed_witness a b p q i r t)
  have hd : Fiber a b p q i.val (point c (4+(i.val:ℤ)) 0) := by
    apply fiber_point a b p q _ _ _ _ (by omega) hy' (by omega)
    rw [lower_palette a b p q _ _ hcol.2,row_first]
  refine (axis_x a b p q _ _ _ _ _ hl).trans
    ((step_z a b p q _ _ _ 0 (hl c (min_le_right ..) (le_max_right ..)) (hf y hy)).trans ?_)
  refine (axis_y a b p q _ c y 1 (4+(i.val:ℤ)) (fun t ht hu => hf t (by omega))).trans ?_
  refine (FacePath.reverse (step_z a b p q _ _ _ 0 hd (hf _ hy'))).trans ?_
  apply axis_x a b p q
  intro t ht hu
  apply fiber_point a b p q _ _ _ _ (by omega) hy' (by omega)
  rw [lower_palette a b p q _ _ (by omega),row_first]

end
end TranslationTiling.Rails
