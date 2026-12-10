import TranslationTiling.Rails.ThinMicro

namespace TranslationTiling.Rails.Thin
open FourLayer (gridMap TableValid tablePermutation)
open scoped Classical
noncomputable section

theorem find_label {a : ℕ} {s : List ℕ} (hs : TableValid a s) {j : ℕ} (hj : j<a) :
    ∃ i<a, s.getD i 0=j := by
  let e := tablePermutation a s hs
  let i := e.symm ⟨j,hj⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val (e.apply_symm_apply ⟨j,hj⟩)⟩

section
variable {a b : ℕ} {p q : List ℕ} {l : List Move}
local notation "M" => MicroFiber a b p l
local notation "S" => scales (width b l) (depth a)

private theorem micro_cell {x y z dx dy j : ℕ}
    (h : Fiber a b p l j (cell x y z)) (hx : dx<2) (hy : dy<2)
    (hc : ¬Cut (width b l) (depth a) (cell (2*x+dx) (2*y+dy) z)) :
    M j (cell (2*x+dx) (2*y+dy) z) := by
  have hb : block (cell (2*x+dx) (2*y+dy) z)=cell x y z := by
    refine (coordinates_eq _ _).mpr ⟨?_,?_,rfl⟩
    · change ((2*x+dx:ℕ):ℤ)/2=x
      push_cast
      omega
    · change ((2*y+dy:ℕ):ℤ)/2=y
      push_cast
      omega
  exact ⟨hb.symm ▸ h,hc⟩

theorem x_ports {j : ℕ} (hj : j<a) :
    ∃ u v, M (p.getD j 0) u ∧ M j v ∧ u+axis 0=gridMap S (axis 0)+v := by
  obtain ⟨i,hi,he⟩ := find_label (first_valid a) hj
  let x := width b l-1
  let y := 4+i
  have hx : x<width b l := by dsimp [x]; unfold width; omega
  have hy : y<depth a := by dsimp [y]; unfold depth; omega
  have hr : Fiber a b p l (p.getD j 0) (cell x y 0) := by
    apply fiber_cell.mpr
    refine ⟨hx,hy,by decide,?_⟩
    rw [collar_column a b p l (Or.inr (by dsimp [x]; omega)),show y=4+i by rfl,row_active hi,
      lastRows,get_tabulate hi,he]
  have hl : Fiber a b p l j (cell 0 y 0) := by
    apply fiber_cell.mpr
    refine ⟨by unfold width; omega,hy,by decide,?_⟩
    rw [palette,if_pos (by decide : (0:ℕ)<2),show y=4+i by rfl,row_active hi,he]
  have hcut : ¬Cut (width b l) (depth a) (cell (2*x+1) (2*y+0) 0) := by
    rw [cut_iff]
    simp only [cell_x,cell_y,cell_z,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    dsimp [x,y]
    unfold width routingWidth
    omega
  refine ⟨_,_,micro_cell hr (by decide : 1<2) (by decide : 0<2) hcut,micro_core hl,?_⟩
  rw [coordinates_eq]
  simp [axis,gridMap,scales,x]
  unfold width
  omega

theorem y_ports (ha : 0<a) (hj : j<a)
    (hstep : ∀ i<l.length, Allowed a q (startOf a l i) (l.getD i (false,0)))
    (hport : ∃ i<l.length, l.getD i (false,0)=(true,j)) :
    ∃ u v, M (q.getD j 0) u ∧ M j v ∧ u+axis 1=gridMap S (axis 1)+v := by
  obtain ⟨i,hi,he⟩ := hport
  have hm := hstep i hi
  rw [he] at hm
  have hm' : (startOf a l i).getD (a-1) 0=q.getD j 0 := hm.2
  let x := 2*i+2
  have hx : x<width b l := by dsimp [x]; unfold width routingWidth; omega
  have hh : a+4<depth a := by unfold depth; omega
  have htop : Fiber a b p l (q.getD j 0) (cell x (a+4) 1) := by
    apply fiber_cell.mpr
    refine ⟨hx,hh,by decide,?_⟩
    change palette a b p l (2*i+2) (a+4) 1=_
    rw [gate_column a b p l hi,he]
    simpa only [gate,Bool.true_eq,if_true,true_and,lt_self_iff_false,if_false,row_top ha] using hm'
  have hbottom : Fiber a b p l j (cell x 0 1) := by
    apply fiber_cell.mpr
    refine ⟨hx,by unfold depth; omega,by decide,?_⟩
    change palette a b p l (2*i+2) 0 1=_
    rw [gate_column a b p l hi,he,gate]
    simp <;> omega
  have hcut : ¬Cut (width b l) (depth a) (cell (2*x+0) (2*(a+4)+1) 1) := by
    rw [cut_iff]
    simp <;> omega
  refine ⟨_,_,micro_cell htop (by decide : 0<2) (by decide : 1<2) hcut,micro_core hbottom,?_⟩
  rw [coordinates_eq]
  simp [axis,gridMap,scales,depth] <;> omega

theorem z_ports {i : ℕ} (hi : i+1<b) :
    ∃ u v, M (Rails.railLabel a i) u ∧ M (Rails.railLabel a (i+1)) v ∧
      u+axis 2=gridMap S (axis 2)+v := by
  let x := routingWidth l+1+(i+1)
  have hu : Fiber a b p l (Rails.railLabel a i) (cell x 1 1) := by
    apply fiber_cell.mpr
    refine ⟨by dsimp [x]; unfold width; omega,by unfold depth; omega,by decide,?_⟩
    change palette a b p l (routingWidth l+1+(i+1)) 1 1=_
    rw [rail_column a b p l (by omega)]
    simpa only [railColumn,show ¬((1:ℕ)=0) by decide,if_false,if_true,Nat.add_sub_cancel] using
      rail_label a b i (by omega)
  have hv : Fiber a b p l (Rails.railLabel a (i+1)) (cell x 1 0) := by
    apply fiber_cell.mpr
    refine ⟨by dsimp [x]; unfold width; omega,by unfold depth; omega,by decide,?_⟩
    change palette a b p l (routingWidth l+1+(i+1)) 1 0=_
    rw [rail_column a b p l (by omega)]
    simpa only [railColumn,if_true] using rail_label a b (i+1) hi
  exact ⟨_,_,micro_core hu,micro_core hv,by rw [coordinates_eq]; simp [axis,gridMap,scales]⟩

theorem internal_ports {i j : ℕ} (hi : i<b) (hj : j<a) (hp : TableValid a p) :
    ∃ u v, M (Rails.railLabel a i) u ∧ M j v ∧ v=u+axis 2 := by
  obtain ⟨r,hr,he⟩ := find_label (last_valid hp) hj
  let x := routingWidth l+1+i
  let y := 4+r
  have hx : x<width b l := by dsimp [x]; unfold width; omega
  have hy : y<depth a := by dsimp [y]; unfold depth; omega
  have h₀ : Fiber a b p l (Rails.railLabel a i) (cell x y 0) := by
    apply fiber_cell.mpr
    refine ⟨hx,hy,by decide,?_⟩
    change palette a b p l (routingWidth l+1+i) y 0=_
    rw [rail_column a b p l (by omega)]
    simpa only [railColumn,if_true] using rail_label a b i hi
  have h₁ : Fiber a b p l j (cell x y 1) := by
    apply fiber_cell.mpr
    refine ⟨hx,hy,by decide,?_⟩
    change palette a b p l (routingWidth l+1+i) (4+r) 1=_
    rw [rail_column a b p l (by omega),railColumn,if_neg (by decide),if_neg (by omega),
      if_neg (by omega),row_active hr,he]
  exact ⟨_,_,micro_core h₀,micro_core h₁,by rw [coordinates_eq]; simp [axis]⟩

end
end
end TranslationTiling.Rails.Thin
