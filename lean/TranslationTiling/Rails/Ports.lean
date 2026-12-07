import TranslationTiling.Rails.RailPaths
import TranslationTiling.FourLayer.Rigidity

namespace TranslationTiling.Rails
open scoped Classical
noncomputable section
variable (a b : ℕ) [NeZero a] [NeZero b]

theorem x_contact (p q : Equiv.Perm (Fin a)) (j : Fin a) :
    ∃ r t, Fiber a b p q (p j).val r ∧ Fiber a b p q j.val t ∧
      r+Pi.single 0 1=FourLayer.gridMap (widths a b) (Pi.single 0 1)+t := by
  let x : ℤ := (lengthX a b:ℤ)-1
  let y : ℤ := (a:ℤ)+4+j.val
  have hj := j.isLt
  have hy : 0≤y ∧ y<(lengthY a:ℤ) := by simp [y,lengthY]; omega
  refine ⟨point x y 0,point 0 y 0,?_,?_,?_⟩
  · apply fiber_point a b p q _ _ _ _ (by simp [x,lengthX]; omega) hy (by omega)
    rw [collar a b p q _ _ _ (Or.inr rfl),row_second]; rfl
  · apply fiber_point a b p q _ _ _ _ (by simp [lengthX]; omega) hy (by omega)
    rw [lower_palette a b p q _ _ (by omega)]
    simpa [show ¬((a:ℤ)+2≤0) by omega] using row_second a p j false
  · ext k; fin_cases k <;> simp [point,FourLayer.gridMap,widths,x]

theorem y_contact (p q : Equiv.Perm (Fin a)) (j : Fin a) :
    ∃ r t, Fiber a b p q (q j).val r ∧ Fiber a b p q j.val t ∧
      r+Pi.single 1 1=FourLayer.gridMap (widths a b) (Pi.single 1 1)+t := by
  let x : ℤ := 2*(a:ℤ)+2+j.val
  let y : ℤ := (lengthY a:ℤ)-1
  have hj := j.isLt
  have hx : 0≤x ∧ x<(lengthX a b:ℤ) := by simp [x,lengthX]; omega
  refine ⟨point x y 1,point x 0 1,?_,?_,?_⟩
  · apply fiber_point a b p q _ _ _ _ hx (by simp [y,lengthY]; omega) (by omega)
    rw [upper_port a b p q]
    simp [y,lengthY,show ¬((2:ℤ)*(a:ℤ)+5-1<(a:ℤ)+4) by omega]
  · apply fiber_point a b p q _ _ _ _ hx (by simp [lengthY]; omega) (by omega)
    rw [upper_port a b p q]
    simp [show (0:ℤ)<a+4 by omega]
  · ext k; fin_cases k <;> simp [point,FourLayer.gridMap,widths,y]

theorem z_contact (p q : Equiv.Perm (Fin a)) (i : Fin b) (hi : i.val+1<b) :
    ∃ r t, Fiber a b p q (railLabel a i.val) r ∧
      Fiber a b p q (railLabel a (i.val+1)) t ∧
      r+Pi.single 2 1=FourLayer.gridMap (widths a b) (Pi.single 2 1)+t := by
  let x : ℤ := 3*(a:ℤ)+3+(i.val+1:ℕ)
  have hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1 := by simp [x,lengthX]; omega
  have hy : (0:ℤ)≤1 ∧ (1:ℤ)<lengthY a := by simp [lengthY]; omega
  refine ⟨point x 1 1,point x 1 0,?_,?_,?_⟩
  · apply fiber_point a b p q _ _ _ _ (by omega) hy (by omega)
    rw [upper_rail a b p q _ _ hx,if_pos rfl]
    exact rail_eq a b i x 1 (by dsimp [x]; omega)
  · apply fiber_point a b p q _ _ _ _ (by omega) hy (by omega)
    rw [lower_rail a b p q _ _ hx]
    exact rail_eq a b ⟨i.val+1,hi⟩ x 0 (by dsimp [x]; omega)
  · ext k; fin_cases k <;> simp [point,FourLayer.gridMap,widths]

theorem internal_contact (p q : Equiv.Perm (Fin a)) (i : Fin b) (j : Fin a) :
    ∃ r t, Fiber a b p q (railLabel a i.val) r ∧ Fiber a b p q j.val t ∧
      t=r+Pi.single 2 1 := by
  let x : ℤ := 3*(a:ℤ)+3+i.val
  let y : ℤ := 4+j.val
  have hi := i.isLt
  have hj := j.isLt
  have hx : 3*(a:ℤ)+3≤x ∧ x<(lengthX a b:ℤ)-1 := by simp [x,lengthX]; omega
  have hy : 0≤y ∧ y<(lengthY a:ℤ) := by simp [y,lengthY]; omega
  refine ⟨point x y 0,point x y 1,?_,?_,?_⟩
  · apply fiber_point a b p q _ _ _ _ (by omega) hy (by omega)
    rw [lower_rail a b p q _ _ hx]
    exact rail_eq a b i x 0 (by dsimp [x]; omega)
  · apply fiber_point a b p q _ _ _ _ (by omega) hy (by omega)
    rw [upper_rail a b p q _ _ hx,if_neg (by dsimp [y]; omega),
      if_neg (by dsimp [y]; omega),row_first]
  · ext k; fin_cases k <;> simp [point]

def corner (k : Fin 3) : Lattice 3 := fun j => if j=k then (widths a b j:ℤ)-1 else 0

theorem corner_color (p q : Equiv.Perm (Fin a)) (k : Fin 3) :
    color a b p q (corner a b k)=0 := by
  have ha := NeZero.pos a
  fin_cases k <;> simp [corner,color,palette,widths,lengthX,lengthY,planar] <;>
    split_ifs <;> first | rfl | omega

theorem corner_next_color (p q : Equiv.Perm (Fin a)) {k j : Fin 3} (hj : j≠k) :
    color a b p q (corner a b k+Pi.single j 1)=0 := by
  have ha := NeZero.pos a
  fin_cases k <;> fin_cases j <;> try contradiction
  all_goals
    simp [corner,color,palette,widths,lengthX,lengthY,planar,Pi.single_apply] <;>
      split_ifs <;> first | rfl | omega

theorem origin_color (p q : Equiv.Perm (Fin a)) : color a b p q 0=0 := by
  have ha := NeZero.pos a
  simp [color,palette,planar,show (0:ℤ)<3*a+2 by omega,show ¬((a:ℤ)+4≤0) by omega]

end
end TranslationTiling.Rails
