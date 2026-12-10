import TranslationTiling.Rails.ThinPalette

/-! Paths through the routing columns and the rail. -/

namespace TranslationTiling.Rails.Thin
open FourLayer (Rect TableValid tablePermutation)
open scoped Classical
noncomputable section

def cell (x y z : ℕ) : Lattice 3 := point x y z

@[simp] theorem cell_x (x y z : ℕ) : cell x y z 0 = x := rfl
@[simp] theorem cell_y (x y z : ℕ) : cell x y z 1 = y := rfl
@[simp] theorem cell_z (x y z : ℕ) : cell x y z 2 = z := rfl

def Fiber (a b : ℕ) (p : List ℕ) (l : List Move) (label : ℕ) (v : Lattice 3) : Prop :=
  (∀ j : Fin 3, 0≤v j ∧ v j<(![(width b l:ℤ), (depth a:ℤ), 2] : Lattice 3) j) ∧
    color a b p l v=label

theorem fiber_cell {a b : ℕ} {p : List ℕ} {l : List Move} {j x y z : ℕ} :
    Fiber a b p l j (cell x y z) ↔
      x<width b l ∧ y<depth a ∧ z<2 ∧ palette a b p l x y z=j := by
  simp [Fiber,color,Fin.forall_fin_succ,and_assoc]

theorem fiber_coords {a b : ℕ} {p : List ℕ} {l : List Move} {j : ℕ}
    {v : Lattice 3} (hv : Fiber a b p l j v) :
    ∃ x y z, v=cell x y z ∧ x<width b l ∧ y<depth a ∧ z<2 ∧ palette a b p l x y z=j := by
  have he : v=cell (v 0).toNat (v 1).toNat (v 2).toNat := by
    ext i
    fin_cases i
    · exact (Int.toNat_of_nonneg (hv.1 0).1).symm
    · exact (Int.toNat_of_nonneg (hv.1 1).1).symm
    · exact (Int.toNat_of_nonneg (hv.1 2).1).symm
  exact ⟨_,_,_,he,fiber_cell.mp (he ▸ hv)⟩

private theorem path_x (P : Lattice 3 → Prop) (x x' y z : ℕ)
    (h : ∀ t, min x x'≤t → t≤max x x' → P (cell t y z)) :
    FacePath P (cell x y z) (cell x' y z) := by
  have he (t : ℕ) : Function.update (cell x y z) 0 (t:ℤ)=cell t y z := by
    ext i; fin_cases i <;> simp
  rw [←he x']
  apply FacePath.axis P (cell x y z) 0 (x':ℤ)
  intro t ht hu
  have hn : 0≤t := by simp at ht; omega
  rw [←Int.toNat_of_nonneg hn,he]
  apply h <;> simp at ht hu <;> omega

private theorem path_y (P : Lattice 3 → Prop) (x y y' z : ℕ)
    (h : ∀ t, min y y'≤t → t≤max y y' → P (cell x t z)) :
    FacePath P (cell x y z) (cell x y' z) := by
  have he (t : ℕ) : Function.update (cell x y z) 1 (t:ℤ)=cell x t z := by
    ext i; fin_cases i <;> simp
  rw [←he y']
  apply FacePath.axis P (cell x y z) 1 (y':ℤ)
  intro t ht hu
  have hn : 0≤t := by simp at ht; omega
  rw [←Int.toNat_of_nonneg hn,he]
  apply h <;> simp at ht hu <;> omega

private theorem step_x (P : Lattice 3 → Prop) {x y z : ℕ}
    (ha : P (cell x y z)) (hb : P (cell (x+1) y z)) :
    FacePath P (cell x y z) (cell (x+1) y z) := by
  apply FacePath.step ha hb
  refine ⟨0,Or.inl ?_⟩
  ext i
  fin_cases i <;> simp [cell,point]

private theorem step_y (P : Lattice 3 → Prop) {x y y' z : ℕ}
    (ha : P (cell x y z)) (hb : P (cell x y' z))
    (hy : y'=y ∨ y'=y+1 ∨ y=y'+1) :
    FacePath P (cell x y z) (cell x y' z) := by
  apply path_y
  intro t ht hu
  have he : t=y ∨ t=y' := by omega
  rcases he with rfl|rfl <;> assumption

private theorem step_z (P : Lattice 3 → Prop) {x y z z' : ℕ}
    (ha : P (cell x y z)) (hb : P (cell x y z')) (hz : z<2) (hz' : z'<2) :
    FacePath P (cell x y z) (cell x y z') := by
  have h : (z=0 ∧ z'=0) ∨ (z=1 ∧ z'=1) ∨ (z=0 ∧ z'=1) ∨ (z=1 ∧ z'=0) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .refl
  · exact .refl
  · refine FacePath.step ha hb ⟨2,Or.inl ?_⟩
    ext i; fin_cases i <;> simp [cell,point]
  · refine FacePath.step ha hb ⟨2,Or.inr ?_⟩
    ext i; fin_cases i <;> simp [cell,point]

section
variable {a b : ℕ} {p q : List ℕ} {l : List Move}
variable (ha : 0<a)
variable (hstep : ∀ i<l.length, Allowed a q (startOf a l i) (l.getD i (false,0)) ∧
  startOf a l (i+1) = advance a (startOf a l i) (l.getD i (false,0)))
variable (hstate : ∀ i≤l.length, TableValid a (startOf a l i))
variable (hfinal : startOf a l l.length = lastRows a p)
variable (hyPorts : ∀ j<a, ∃ i<l.length, l.getD i (false,0) = (true,j))

local notation "F" => Fiber a b p l

private theorem col_x_lt {i : ℕ} (hi : i≤l.length) : 2*i+1 < width b l := by
  unfold width routingWidth
  omega

private theorem at_normal {i r z : ℕ} (hi : i≤l.length) (hr : r<a) (hz : z<2) :
    F ((startOf a l i).getD r 0) (cell (2*i+1) (4+r) z) := by
  apply fiber_cell.mpr
  refine ⟨col_x_lt hi,by unfold depth; omega,hz,?_⟩
  rw [normal_column a b p l hi,row_active hr]

include hstep in
private theorem through_gate {i r : ℕ} (hi : i<l.length) (hr : r<a) :
    ∃ r' < a, (startOf a l (i+1)).getD r' 0 = (startOf a l i).getD r 0 ∧
      FacePath (F ((startOf a l i).getD r 0))
        (cell (2*i+1) (4+r) 0) (cell (2*(i+1)+1) (4+r') 0) := by
  let s := startOf a l i
  let m := l.getD i (false,0)
  let j := s.getD r 0
  have finish (r' z : ℕ) (hr' : r'<a) (hz : z<2)
      (hrow : r'=r ∨ r'=r+1 ∨ r=r'+1)
      (hf : (startOf a l (i+1)).getD r' 0=j)
      (hg₁ : gate a s m (4+r) z=j) (hg₂ : gate a s m (4+r') z=j) :
      ∃ r'<a, (startOf a l (i+1)).getD r' 0=j ∧
        FacePath (F j) (cell (2*i+1) (4+r) 0) (cell (2*(i+1)+1) (4+r') 0) := by
    have hm₁ : F j (cell (2*i+2) (4+r) z) := by
      apply fiber_cell.mpr
      refine ⟨by unfold width routingWidth; omega,by unfold depth; omega,hz,?_⟩
      rw [gate_column a b p l hi]; exact hg₁
    have hm₂ : F j (cell (2*i+2) (4+r') z) := by
      apply fiber_cell.mpr
      refine ⟨by unfold width routingWidth; omega,by unfold depth; omega,hz,?_⟩
      rw [gate_column a b p l hi]; exact hg₂
    have left := at_normal (a:=a) (b:=b) (p:=p) (l:=l) (i:=i) (by omega) hr hz
    have right := at_normal (a:=a) (b:=b) (p:=p) (l:=l) (i:=i+1) (by omega) hr' hz
    have right₀ := at_normal (a:=a) (b:=b) (p:=p) (l:=l) (i:=i+1) (by omega) hr' (z:=0) (by decide)
    rw [hf] at right right₀
    refine ⟨r',hr',hf,(step_z (F j) (at_normal (by omega) hr (by decide)) left (by decide) hz).trans ?_⟩
    have s₁ : FacePath (F j) (cell (2*i+1) (4+r) z) (cell (2*i+2) (4+r) z) :=
      step_x (F j) left hm₁
    have s₂ := step_y (F j) hm₁ hm₂ (by omega)
    have s₃ : FacePath (F j) (cell (2*i+2) (4+r') z) (cell (2*(i+1)+1) (4+r') z) := by
      rw [show 2*(i+1)+1=2*i+2+1 by omega]
      exact step_x (F j) hm₂ (by convert right using 2 <;> omega)
    exact s₁.trans (s₂.trans (s₃.trans (step_z (F j) right right₀ hz (by decide))))
  obtain ⟨hm,hs⟩ := hstep i hi
  change Allowed a q s m at hm
  change startOf a l (i+1)=advance a s m at hs
  by_cases hb : m.1=true
  · apply finish r 0 hr (by decide) (Or.inl rfl)
    · rw [hs,advance,if_pos hb]
    all_goals simp only [gate,if_pos hb,show ¬(0=1 ∧ 4+r<a+4) by omega,if_false,row_active hr,j]
  · have hk : m.2+1<a := by simpa only [Allowed,if_neg hb] using hm
    let r' := exchange m.2 r
    have hr' : r'<a := exchange_lt hk hr
    have eq : (startOf a l (i+1)).getD r' 0=j := by
      rw [hs,advance,if_neg hb,get_tabulate hr',exchange_twice]
    have gate_eval (u z : ℕ) (hu : u<a) :
        gate a s m (4+u) z =
          if u=m.2 ∨ u=m.2+1 then s.getD (m.2+z) 0 else s.getD u 0 := by
      simp only [gate,if_neg hb,show ¬4+u<4 by omega,show 4+u-4=u by omega,
        Nat.min_eq_left (show u≤a-1 by omega),show 4+u≠a+4 by omega,if_false]
    by_cases e : r=m.2
    · have er : r'=m.2+1 := by simp [r',exchange,e]
      apply finish r' 0 hr' (by decide) (Or.inr (Or.inl (by omega))) eq
      · rw [gate_eval _ _ hr,if_pos (Or.inl e)]
        simp only [j,e,add_zero]
      · rw [gate_eval _ _ hr',if_pos (Or.inr er)]
        simp only [j,e,add_zero]
    · by_cases e' : r=m.2+1
      · have er : r'=m.2 := by simp [r',exchange,e,e']
        apply finish r' 1 hr' (by decide) (Or.inr (Or.inr (by omega))) eq
        · rw [gate_eval _ _ hr,if_pos (Or.inr e')]
          simp only [j,e']
        · rw [gate_eval _ _ hr',if_pos (Or.inl er)]
          simp only [j,e']
      · have er : r'=r := by simp [r',exchange,e,e']
        apply finish r' 0 hr' (by decide) (Or.inl er) eq
        · rw [gate_eval _ _ hr,if_neg (not_or_intro e e')]
        · rw [er,gate_eval _ _ hr,if_neg (not_or_intro e e')]

include hstep hstate in
private theorem normal_route {i r : ℕ} (hi : i≤l.length) (hr : r<a) :
    ∃ u<a, (firstRows a).getD u 0=(startOf a l i).getD r 0 ∧
      FacePath (F ((startOf a l i).getD r 0)) (cell (2*i+1) (4+r) 0) (cell 1 (4+u) 0) := by
  induction i generalizing r with
  | zero => exact ⟨r,hr,by simp,.refl⟩
  | succ i ih =>
    let s := startOf a l i
    let t := startOf a l (i+1)
    have ht := hstate (i+1) hi
    have hs := hstate i (by omega)
    let j := tablePermutation a t ht ⟨r,hr⟩
    let u := (tablePermutation a s hs).symm j
    have he := congrArg Fin.val ((tablePermutation a s hs).apply_symm_apply j)
    change s.getD u.val 0=t.getD r 0 at he
    obtain ⟨r',hr',he',hpath⟩ := through_gate hstep (i:=i) (by omega) u.isLt
    have er : r'=r := (ht.2.2 r' (List.mem_range.mpr hr') r (List.mem_range.mpr hr)).resolve_right
      (not_not.mpr (he'.trans he))
    subst r'
    obtain ⟨v,hv,hev,hp⟩ := ih (by omega) u.isLt
    exact ⟨v,hv,hev.trans he,he ▸ hpath.reverse.trans hp⟩

private theorem gate_point {i y z j : ℕ} (hi : i<l.length) (hy : y<depth a) (hz : z<2)
    (h : gate a (startOf a l i) (l.getD i (false,0)) y z=j) :
    F j (cell (2*i+2) y z) := by
  apply fiber_cell.mpr
  refine ⟨by unfold width routingWidth; omega,hy,hz,?_⟩
  rw [gate_column a b p l hi]
  exact h

private theorem port_to_row {i j u y : ℕ} (hi : i<l.length) (hy : y<a+4)
    (hu : u<a) (hm : l.getD i (false,0)=(true,j)) (hrow : (startOf a l i).getD u 0=j) :
    FacePath (F j) (cell (2*i+2) y 1) (cell (2*i+1) (4+u) 0) := by
  have top (t : ℕ) (ht : t<a+4) : F j (cell (2*i+2) t 1) := by
    apply gate_point hi (by unfold depth; omega) (by decide)
    rw [hm,gate]
    simp [ht]
  have low : F j (cell (2*i+2) (4+u) 0) := by
    apply gate_point hi (by unfold depth; omega) (by decide)
    rw [hm]
    simpa only [gate,Bool.true_eq,if_true,show ¬(0=1 ∧ 4+u<a+4) by omega,
      if_false,row_active hu] using hrow
  have left := at_normal (a:=a) (b:=b) (p:=p) (l:=l) (i:=i) (z:=0) (by omega) hu (by decide)
  rw [hrow] at left
  exact (path_y (F j) _ _ _ _ (fun t ht ht' => top t (by omega))).trans
    ((step_z (F j) (top _ (by omega)) low (by decide) (by decide)).trans
      (step_x (F j) left low).reverse)

include hstep hstate in
private theorem active_to_row {i y z j : ℕ} (hi : i<l.length)
    (hy : 4≤y) (hy' : y<a+4) (hz : z<2)
    (hg : gate a (startOf a l i) (l.getD i (false,0)) y z=j) :
    ∃ r<a, (startOf a l i).getD r 0=j ∧
      FacePath (F j) (cell (2*i+2) y z) (cell (2*i+1) (4+r) 0) := by
  let s := startOf a l i
  let m := l.getD i (false,0)
  let u := y-4
  have hu : u<a := by dsimp [u]; omega
  have hyu : y=4+u := by dsimp [u]; omega
  have hg₀ := gate_point (a:=a) (b:=b) (p:=p) (l:=l) hi (by unfold depth; omega) hz hg
  change gate a s m y z=j at hg
  obtain ⟨hm,-⟩ := hstep i hi
  change Allowed a q s m at hm
  have finish {r : ℕ} (hr : r<a) (hrow : s.getD r 0=j)
      (hne : r=u ∨ r=u+1 ∨ u=r+1) (hgate : gate a s m (4+r) z=j) :
      ∃ r<a, s.getD r 0=j ∧ FacePath (F j) (cell (2*i+2) y z) (cell (2*i+1) (4+r) 0) := by
    have mid := gate_point (a:=a) (b:=b) (p:=p) (l:=l) hi (y:=4+r)
      (by unfold depth; omega) hz hgate
    have left := at_normal (a:=a) (b:=b) (p:=p) (l:=l) (i:=i) (by omega) hr hz
    have left₀ := at_normal (a:=a) (b:=b) (p:=p) (l:=l) (i:=i) (z:=0) (by omega) hr (by decide)
    change F (s.getD r 0) _ at left left₀
    rw [hrow] at left left₀
    exact ⟨r,hr,hrow,(step_y (F j) hg₀ mid (by omega)).trans
      ((step_x (F j) left mid).reverse.trans (step_z (F j) left left₀ hz (by decide)))⟩
  by_cases hb : m.1=true
  · have hem : m=(true,m.2) := Prod.ext hb rfl
    by_cases hz' : z=1
    · have hj : m.2<a := (show m.2<a ∧ s.getD (a-1) 0=q.getD m.2 0 by
        simpa only [Allowed,if_pos hb] using hm).1
      have he : m.2=j := by simpa [gate,hb,hz',hy'] using hg
      let t := tablePermutation a s (hstate i (by omega))
      let r := t.symm ⟨m.2,hj⟩
      have hr := congrArg Fin.val (t.apply_symm_apply ⟨m.2,hj⟩)
      change s.getD r.val 0=m.2 at hr
      refine ⟨r.val,r.isLt,hr.trans he,?_⟩
      rw [hz',←he]
      exact port_to_row hi hy' r.isLt hem hr
    · have he : s.getD u 0=j := by
        rw [gate,if_pos hb,if_neg (by omega),hyu,row_active hu] at hg
        exact hg
      exact finish hu he (Or.inl rfl) (hyu ▸ hg)
  · have hk : m.2+1<a := by simpa only [Allowed,if_neg hb] using hm
    have gate_eval (v : ℕ) (hv : v<a) :
        gate a s m (4+v) z =
          if v=m.2 ∨ v=m.2+1 then s.getD (m.2+z) 0 else s.getD v 0 := by
      simp only [gate,if_neg hb,show ¬4+v<4 by omega,show 4+v-4=v by omega,
        Nat.min_eq_left (show v≤a-1 by omega),show 4+v≠a+4 by omega,if_false]
    by_cases hin : u=m.2 ∨ u=m.2+1
    · let r := m.2+z
      have hr : r<a := by dsimp [r]; omega
      have hrr : r=m.2 ∨ r=m.2+1 := by dsimp [r]; omega
      rw [hyu,gate_eval _ hu,if_pos hin] at hg
      apply finish hr hg (by omega)
      rwa [gate_eval _ hr,if_pos hrr]
    · rw [hyu,gate_eval _ hu,if_neg hin] at hg
      apply finish hu hg (Or.inl rfl)
      rwa [gate_eval _ hu,if_neg hin]

include ha in
private theorem top_gate_to_active {i z j : ℕ} (hi : i<l.length) (hz : z<2)
    (hg : gate a (startOf a l i) (l.getD i (false,0)) (a+4) z=j) :
    FacePath (F j) (cell (2*i+2) (a+4) z) (cell (2*i+2) (a+3) 0) ∧
      gate a (startOf a l i) (l.getD i (false,0)) (a+3) 0=j := by
  let s := startOf a l i
  let m := l.getD i (false,0)
  change gate a s m (a+4) z=j at hg
  have hlow : gate a s m (a+4) 0=j := by
    by_cases hm : m.1=true
    · simpa only [gate,if_pos hm,show ¬(z=1 ∧ a+4<a+4) by omega,
        show ¬(0=1 ∧ a+4<a+4) by omega,if_false] using hg
    · simpa only [gate,if_neg hm,show ¬a+4<4 by omega,if_true] using hg
  have hhi : gate a s m (a+3) 0=j := by
    by_cases hm : m.1=true
    · rw [gate,if_pos hm,if_neg (by omega)]
      nth_rw 1 [show a+3=4+(a-1) by omega]
      rw [row_active (show a-1<a by omega)]
      simpa only [gate,if_pos hm,show ¬(0=1 ∧ a+4<a+4) by omega,if_false,row_top ha] using hlow
    · simpa only [gate,if_neg hm,show ¬a+4<4 by omega,show ¬a+3<4 by omega,
        show a+3≠a+4 by omega,if_true,if_false,
        show a+4-4=a by omega,show a+3-4=a-1 by omega,Nat.min_self,Nat.min_eq_right (show a-1≤a by omega)] using hlow
  exact ⟨(step_z (F j) (gate_point hi (by unfold depth; omega) hz hg)
    (gate_point hi (by unfold depth; omega) (by decide) hlow) hz (by decide)).trans
    (step_y (F j) (gate_point hi (by unfold depth; omega) (by decide) hlow)
      (gate_point hi (by unfold depth; omega) (by decide) hhi) (by omega)),hhi⟩

private theorem pad_bottom {x y : ℕ} (hx : x<routingWidth l) (hy : y<4) :
    F 0 (cell x y 0) := by
  apply fiber_cell.mpr
  refine ⟨by unfold width; omega,by unfold depth; omega,by decide,?_⟩
  unfold palette
  split
  · simp only [row,if_pos hy]
  · split
    · unfold gate
      split
      · simp only [show ¬(0=1 ∧ y<a+4) by omega,if_false,row,if_pos hy]
      · rfl
    · simp only [row,if_pos hy]

include ha hstep hstate hyPorts in
private theorem pad_route {x y : ℕ} (hx : x<routingWidth l) (hy : y<4) :
    ∃ r<a, (firstRows a).getD r 0=0 ∧
      FacePath (F 0) (cell x y 0) (cell 1 (4+r) 0) := by
  obtain ⟨i,hi,hm⟩ := hyPorts 0 ha
  let s := startOf a l i
  let t := tablePermutation a s (hstate i (by omega))
  let k := t.symm ⟨0,ha⟩
  have hk := congrArg Fin.val (t.apply_symm_apply ⟨0,ha⟩)
  change s.getD k.val 0=0 at hk
  have h₁ := port_to_row (a:=a) (b:=b) (p:=p) (l:=l) hi (y:=y) (by omega) k.isLt hm hk
  have h₂ : F 0 (cell (2*i+2) y 1) := by
    apply gate_point hi (by unfold depth; omega) (by decide)
    rw [hm,gate]
    simp [show y<a+4 by omega]
  have h₃ : 2*i+2<routingWidth l := by unfold routingWidth; omega
  obtain ⟨r,hr,hr',hroute⟩ := normal_route hstep hstate (i:=i) (by omega) k.isLt
  change (firstRows a).getD r 0=s.getD k.val 0 at hr'
  rw [hk] at hroute hr'
  refine ⟨r,hr,hr',(path_x (F 0) x (2*i+2) y 0 (fun t ht hu => pad_bottom (by omega) hy)).trans ?_⟩
  exact (step_z (F 0) (pad_bottom h₃ hy) h₂ (by decide) (by decide)).trans (h₁.trans hroute)

include ha hstep hstate hyPorts in
private theorem ordinary_to_start {i y z j : ℕ} (hi : i≤l.length) (hy : y<depth a) (hz : z<2)
    (hc : row a (startOf a l i) y=j) :
    ∃ r<a, (firstRows a).getD r 0=j ∧
      FacePath (F j) (cell (2*i+1) y z) (cell 1 (4+r) 0) := by
  have at_col (v w : ℕ) (hv : v<depth a) (hw : w<2) (he : row a (startOf a l i) v=j) :
      F j (cell (2*i+1) v w) := by
    exact fiber_cell.mpr ⟨col_x_lt hi,hv,hw,(normal_column a b p l hi v w).trans he⟩
  have begin := step_z (F j) (at_col y z hy hz hc) (at_col y 0 hy (by decide) hc) hz (by decide)
  by_cases h : y<4
  · have hj : j=0 := by simpa only [row,if_pos h,eq_comm] using hc
    rw [hj] at begin ⊢
    obtain ⟨r,hr,hr',hp⟩ := pad_route ha hstep hstate hyPorts
      (x:=2*i+1) (y:=y) (by unfold routingWidth; omega) h
    exact ⟨r,hr,hr',begin.trans hp⟩
  · let k := min (y-4) (a-1)
    have hk : k<a := by dsimp [k]; omega
    have hh : k=(y-4) ∨ (y=a+4 ∧ k=a-1) := by unfold depth at hy; dsimp [k]; omega
    have hj : (startOf a l i).getD k 0=j := by simpa only [row,if_neg h,k] using hc
    have ht : F j (cell (2*i+1) (4+k) 0) := by
      rw [←hj]
      exact at_normal hi hk (by decide)
    have hs := step_y (F j) (at_col y 0 hy (by decide) hc) ht (by omega)
    obtain ⟨r,hr,hr',hp⟩ := normal_route hstep hstate hi hk
    exact ⟨r,hr,hr'.trans hj,begin.trans (hs.trans (hj ▸ hp))⟩

include ha hstep hstate hyPorts in
private theorem gate_to_start {i y z j : ℕ} (hi : i<l.length) (hy : y<depth a) (hz : z<2)
    (hg : gate a (startOf a l i) (l.getD i (false,0)) y z=j) :
    ∃ r<a, (firstRows a).getD r 0=j ∧
      FacePath (F j) (cell (2*i+2) y z) (cell 1 (4+r) 0) := by
  have finish {u : ℕ} (hu : u<a) (hrow : (startOf a l i).getD u 0=j)
      (hp : FacePath (F j) (cell (2*i+2) y z) (cell (2*i+1) (4+u) 0)) :
      ∃ r<a, (firstRows a).getD r 0=j ∧
          FacePath (F j) (cell (2*i+2) y z) (cell 1 (4+r) 0) := by
    obtain ⟨r,hr,hr',h⟩ := normal_route hstep hstate (i:=i) (by omega) hu
    exact ⟨r,hr,hr'.trans hrow,hp.trans (hrow ▸ h)⟩
  by_cases hp : y<4
  · let m := l.getD i (false,0)
    let s := startOf a l i
    by_cases hb : m.1=true ∧ z=1
    · have hm : m=(true,m.2) := Prod.ext hb.1 rfl
      have hlt : y<a+4 := by omega
      have hj : m.2=j := by
        change gate a s m y z=j at hg
        rwa [gate,if_pos hb.1,if_pos ⟨hb.2,hlt⟩] at hg
      have hm' := (hstep i hi).1
      change Allowed a q s m at hm'
      rw [Allowed,if_pos hb.1] at hm'
      let t := tablePermutation a s (hstate i (by omega))
      let u := t.symm ⟨m.2,hm'.1⟩
      have hu := congrArg Fin.val (t.apply_symm_apply ⟨m.2,hm'.1⟩)
      change s.getD u.val 0=m.2 at hu
      apply finish u.isLt (hu.trans hj)
      rw [hb.2,←hj]
      exact port_to_row hi hlt u.isLt hm hu
    · have he : j=0 := by
        change gate a s m y z=j at hg
        unfold gate at hg
        split at hg
        · have hz' : z≠1 := by tauto
          simpa only [if_neg (by tauto : ¬(z=1 ∧ y<a+4)),row,if_pos hp,eq_comm] using hg
        · simpa only [if_pos hp,eq_comm] using hg
      rw [he] at hg ⊢
      have hx : 2*i+2<routingWidth l := by unfold routingWidth; omega
      obtain ⟨r,hr,hr',h⟩ := pad_route ha hstep hstate hyPorts hx hp
      exact ⟨r,hr,hr',(step_z (F 0) (gate_point hi hy hz hg) (pad_bottom hx hp) hz (by decide)).trans h⟩
  · by_cases ht : y=a+4
    · subst y
      have ⟨hp',hgc⟩ := top_gate_to_active (b:=b) (p:=p) ha hi hz hg
      obtain ⟨u,hu,hu',h⟩ := active_to_row (b:=b) (p:=p) hstep hstate hi (by omega) (by omega) (by decide) hgc
      exact finish hu hu' (hp'.trans h)
    · obtain ⟨u,hu,hu',h⟩ := active_to_row (b:=b) (p:=p) hstep hstate hi (by omega)
        (by unfold depth at hy; omega) hz hg
      exact finish hu hu' h

include ha hstep hstate hyPorts in
private theorem prefix_to_start {x y z j : ℕ} (hx : x<routingWidth l) (hy : y<depth a)
    (hz : z<2) (hc : palette a b p l x y z=j) :
    ∃ r<a, (firstRows a).getD r 0=j ∧ FacePath (F j) (cell x y z) (cell 1 (4+r) 0) := by
  by_cases h₀ : x=0
  · subst x
    have hp : row a (firstRows a) y=j := by simpa only [palette,if_pos (by decide : 0<2)] using hc
    have he : palette a b p l 1 y z=j := by simpa only [palette,if_pos (by decide : 1<2)] using hp
    obtain ⟨r,hr,hr',h⟩ := ordinary_to_start ha hstep hstate hyPorts (i:=0) (by omega) hy hz (by simpa using hp)
    have hp₁ : F j (cell 0 y z) := fiber_cell.mpr ⟨by unfold width routingWidth; omega,hy,hz,hc⟩
    have hp₂ : F j (cell 1 y z) := fiber_cell.mpr ⟨by unfold width routingWidth; omega,hy,hz,he⟩
    exact ⟨r,hr,hr',(step_x (F j) hp₁ hp₂).trans h⟩
  · by_cases h : x%2=0
    · have e : x=2*((x-2)/2)+2 := by omega
      rw [e] at hc ⊢
      have hi : (x-2)/2<l.length := by unfold routingWidth at hx; omega
      rw [gate_column a b p l hi] at hc
      exact gate_to_start ha hstep hstate hyPorts hi hy hz hc
    · have e : x=2*(x/2)+1 := by omega
      rw [e] at hc ⊢
      have hi : x/2≤l.length := by unfold routingWidth at hx; omega
      rw [normal_column a b p l hi] at hc
      exact ordinary_to_start ha hstep hstate hyPorts hi hy hz hc

private theorem at_rail_lower {k y : ℕ} (hk : k<b+2) (hy : y<depth a) :
    F (railAt a b k) (cell (routingWidth l+1+k) y 0) := by
  apply fiber_cell.mpr
  exact ⟨by unfold width; omega,hy,by decide,by rw [rail_column a b p l hk]; rfl⟩

private theorem rail_upper_shift {k y : ℕ} (hk : k<b+2) (hy : y≤2) :
    palette a b p l (routingWidth l+1+k) y 1 =
      railAt a b (k-(if y=1 then 1 else (k+y/2)%2)) := by
  rw [rail_column a b p l hk]
  have h : y=0 ∨ y=1 ∨ y=2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [railColumn]

private theorem rail_to_lower {k y j : ℕ} (hk : k<b+2) (hy : y≤2)
    (hc : palette a b p l (routingWidth l+1+k) y 1=j) :
    ∃ u<b+2, ∃ v<depth a, railAt a b u=j ∧
      FacePath (F j) (cell (routingWidth l+1+k) y 1) (cell (routingWidth l+1+u) v 0) := by
  let d := if y=1 then 1 else (k+y/2)%2
  have hd : d≤1 := by dsimp [d]; split <;> omega
  have hrd : railAt a b (k-d)=j := (rail_upper_shift (a:=a) (b:=b) (p:=p) (l:=l) hk hy).symm.trans hc
  have low (u v : ℕ) (hu : u<b+2) (hv : v≤2) (hj : railAt a b u=j)
      (hh : palette a b p l (routingWidth l+1+u) v 1=j) :
      FacePath (F j) (cell (routingWidth l+1+u) v 1) (cell (routingWidth l+1+u) v 0) := by
    have hey : v<depth a := by unfold depth; omega
    exact step_z (F j) (fiber_cell.mpr ⟨by unfold width; omega,hey,by decide,hh⟩)
      (hj ▸ at_rail_lower hu hey) (by decide) (by decide)
  by_cases h : d=0 ∨ k=0
  · have he : k-d=k := by omega
    rw [he] at hrd
    exact ⟨k,hk,y,by unfold depth; omega,hrd,low k y hk hy hrd hc⟩
  · have hd' : d=1 := by omega
    let u := k-1
    let t := 2*(u%2)
    have hu : u<b+2 := by dsimp [u]; omega
    have ht : t=0 ∨ t=2 := by dsimp [t]; omega
    have hstepu : u+1=k := by dsimp [u]; omega
    have hr : railAt a b u=j := by simpa only [u,hd'] using hrd
    have ht₁ : palette a b p l (routingWidth l+1+u) t 1=j := by
      rw [rail_upper_shift hu (by omega),if_neg (by omega),
        show (u+t/2)%2=0 by dsimp [t]; omega,Nat.sub_zero,hr]
    have ht₂ : palette a b p l (routingWidth l+1+k) t 1=j := by
      rw [rail_upper_shift hk (by omega),if_neg (by omega),
        show (k+t/2)%2=1 by dsimp [t]; omega]
      exact hr
    have middle : palette a b p l (routingWidth l+1+k) 1 1=j := by
      simpa only [rail_upper_shift (a:=a) (b:=b) (p:=p) (l:=l) hk (by decide : 1≤2),if_true] using hr
    have of_col (u v : ℕ) (hu : u<b+2) (hv : v≤2)
        (h : palette a b p l (routingWidth l+1+u) v 1=j) :
        F j (cell (routingWidth l+1+u) v 1) :=
      fiber_cell.mpr ⟨by unfold width; omega,by unfold depth; omega,by decide,h⟩
    have across : FacePath (F j) (cell (routingWidth l+1+u) t 1) (cell (routingWidth l+1+k) t 1) := by
      rw [←hstepu]
      exact step_x (F j) (of_col u t hu (by omega) ht₁) (by simpa [hstepu,Nat.add_assoc] using of_col k t hk (by omega) ht₂)
    exact ⟨u,hu,t,by unfold depth; omega,hr,
      (step_y (F j) (of_col k y hk hy hc) (of_col k 1 hk (by decide) middle) (by omega)).trans
        ((step_y (F j) (of_col k 1 hk (by decide) middle)
          (of_col k t hk (by omega) ht₂) (by omega)).trans (across.reverse.trans (low u t hu (by omega) hr ht₁)))⟩

private theorem upper_row {x y : ℕ} (hx : routingWidth l≤x) (hx' : x<width b l) (hy : 3≤y) :
    palette a b p l x y 1 = row a (lastRows a p) y := by
  by_cases h : x=routingWidth l ∨ width b l-2≤x
  · exact collar_column a b p l h y 1
  · have e : x=routingWidth l+1+(x-(routingWidth l+1)) := by omega
    nth_rw 1 [e]
    rw [rail_column a b p l (by unfold width at h; omega),railColumn,
      if_neg (by decide),if_neg (by omega),if_neg (by omega)]

include ha hstep hstate hfinal hyPorts in
private theorem upper_to_start {x y j : ℕ} (hx : routingWidth l≤x) (hx' : x<width b l)
    (hy : 3≤y) (hy' : y<depth a) (hc : row a (lastRows a p) y=j) :
    ∃ r<a, (firstRows a).getD r 0=j ∧ FacePath (F j) (cell x y 1) (cell 1 (4+r) 0) := by
  let x₀ := routingWidth l
  have htop (u : ℕ) (hu : x₀≤u) (hu' : u<width b l) : F j (cell u y 1) :=
    fiber_cell.mpr ⟨hu',hy',by decide,(upper_row hu hu' hy).trans hc⟩
  have hc₀ : F j (cell x₀ y 0) := fiber_cell.mpr ⟨by unfold width x₀; omega,hy',by decide,
    (collar_column a b p l (Or.inl rfl) y 0).trans hc⟩
  have hprev : F j (cell (2*l.length+1) y 0) := fiber_cell.mpr ⟨col_x_lt le_rfl,hy',by decide,by
    rw [normal_column a b p l le_rfl,hfinal,hc]⟩
  have adj : FacePath (F j) (cell (2*l.length+1) y 0) (cell x₀ y 0) := by
    rw [show x₀=2*l.length+1+1 by rfl]
    exact step_x (F j) hprev hc₀
  obtain ⟨r,hr,hr',hp⟩ := ordinary_to_start ha hstep hstate hyPorts (i:=l.length) (z:=0)
    le_rfl hy' (by decide) (hfinal.symm ▸ hc)
  exact ⟨r,hr,hr',
    (path_x (F j) x x₀ y 1 (fun u hu hu' => htop u (by omega) (by omega))).trans
      ((step_z (F j) (htop x₀ le_rfl (by unfold width x₀; omega)) hc₀ (by decide) (by decide)).trans
        (adj.reverse.trans hp))⟩

include ha hstep hstate hfinal hyPorts in
private theorem collar_to_start {x y z j : ℕ} (hx : x=routingWidth l ∨ width b l-2≤x)
    (hx' : x<width b l) (hy : y<depth a) (hz : z<2) (hc : row a (lastRows a p) y=j) :
    ∃ r<a, (firstRows a).getD r 0=j ∧ FacePath (F j) (cell x y z) (cell 1 (4+r) 0) := by
  have hcell (t v : ℕ) (ht : t<depth a) (hv : v<2) (hh : row a (lastRows a p) t=j) :
      F j (cell x t v) :=
    fiber_cell.mpr ⟨hx',ht,hv,(collar_column a b p l hx t v).trans hh⟩
  have init := step_z (F j) (hcell y z hy hz hc) (hcell y 1 hy (by decide) hc) hz (by decide)
  have hxc : routingWidth l≤x := by unfold width at hx; omega
  by_cases h : y<3
  · have hj : j=0 := by simpa only [row,if_pos (show y<4 by omega),eq_comm] using hc
    rw [hj] at hcell init ⊢
    have h₃ : row a (lastRows a p) 3=0 := by simp [row]
    have hp := path_y (F 0) x y 3 1 (fun t ht ht' => hcell t 1 (by unfold depth; omega)
      (by decide) (by simp [row,show t<4 by omega]))
    obtain ⟨r,hr,hr',h'⟩ := upper_to_start ha hstep hstate hfinal hyPorts hxc hx'
      (by decide : 3≤3) (by unfold depth; omega) h₃
    exact ⟨r,hr,hr',init.trans (hp.trans h')⟩
  · obtain ⟨r,hr,hr',h'⟩ := upper_to_start ha hstep hstate hfinal hyPorts hxc hx' (by omega) hy hc
    exact ⟨r,hr,hr',init.trans h'⟩

def Root (a b : ℕ) (l : List Move) (j : ℕ) (v : Lattice 3) : Prop :=
  (∃ r<a, (firstRows a).getD r 0=j ∧ v=cell 1 (4+r) 0) ∨
    ∃ k : ℕ, 0<k ∧ k<b ∧ j=a+k ∧ v=cell (routingWidth l+1+k) 3 0

private theorem root_unique {j : ℕ} {r t : Lattice 3}
    (hr : Root a b l j r) (ht : Root a b l j t) : r=t := by
  have hs := first_valid a
  rcases hr with ⟨u,hu,hu',rfl⟩ | ⟨u,hu,huB,hu',rfl⟩ <;>
    rcases ht with ⟨v,hv,hv',rfl⟩ | ⟨v,hv,hvB,hv',rfl⟩
  · have h := (hs.2.2 u (List.mem_range.mpr hu) v (List.mem_range.mpr hv)).resolve_right
        (not_not.mpr (hu'.trans hv'.symm))
    subst v; rfl
  · have h := hs.2.1 u (List.mem_range.mpr hu); omega
  · have h := hs.2.1 v (List.mem_range.mpr hv); omega
  · have e : u=v := by omega
    subst v; rfl

include ha hstep hstate hfinal hyPorts in
private theorem from_rail_lower {k y j : ℕ} (hk : k<b+2) (hy : y<depth a)
    (hc : railAt a b k=j) :
    ∃ v, Root a b l j v ∧ FacePath (F j) (cell (routingWidth l+1+k) y 0) v := by
  have h₃ : 3<depth a := by unfold depth; omega
  have hp := path_y (F j) (routingWidth l+1+k) y 3 0
    (fun t ht ht' => hc ▸ at_rail_lower hk (by omega))
  by_cases h : j=0
  · rw [h] at hc hp ⊢
    have htop : F 0 (cell (routingWidth l+1+k) 3 1) :=
      fiber_cell.mpr ⟨by unfold width; omega,h₃,by decide,by
        rw [upper_row (by omega) (by unfold width; omega) (by decide)]
        simp [row]⟩
    obtain ⟨r,hr,hr',h'⟩ := upper_to_start ha hstep hstate hfinal hyPorts
      (b:=b) (j:=0) (x:=routingWidth l+1+k) (by omega) (by unfold width; omega)
      (by decide : 3≤3) h₃ (by simp [row])
    have hlo : F 0 (cell (routingWidth l+1+k) 3 0) := by
      have hlow := at_rail_lower (l:=l) (p:=p) hk h₃
      rwa [hc] at hlow
    exact ⟨_,Or.inl ⟨r,hr,hr',rfl⟩,
      hp.trans ((step_z (F 0) hlo htop (by decide) (by decide)).trans h')⟩
  · have he : 0<k ∧ k<b ∧ j=a+k := by unfold railAt at hc; split at hc <;> omega
    exact ⟨_,Or.inr ⟨k,he.1,he.2.1,he.2.2,rfl⟩,hp⟩

include ha hstep hstate hfinal hyPorts in
private theorem route_root {j : ℕ} {v : Lattice 3} (hv : F j v) :
    ∃ t, Root a b l j t ∧ FacePath (F j) v t := by
  obtain ⟨x,y,z,rfl,hx,hy,hz,hc⟩ := fiber_coords hv
  by_cases h : x<routingWidth l
  · obtain ⟨r,hr,hr',hp⟩ := prefix_to_start ha hstep hstate hyPorts h hy hz hc
    exact ⟨_,Or.inl ⟨r,hr,hr',rfl⟩,hp⟩
  · by_cases h' : x=routingWidth l ∨ width b l-2≤x
    · rw [collar_column a b p l h'] at hc
      obtain ⟨r,hr,hr',hp⟩ := collar_to_start ha hstep hstate hfinal hyPorts h' hx hy hz hc
      exact ⟨_,Or.inl ⟨r,hr,hr',rfl⟩,hp⟩
    · let k := x-(routingWidth l+1)
      have e : routingWidth l+1+k=x := by dsimp [k]; omega
      have hk : k<b+2 := by unfold width at h'; dsimp [k]; omega
      have hz' : z=0 ∨ z=1 := by omega
      rw [←e] at hc ⊢
      rcases hz' with rfl | rfl
      · rw [rail_column a b p l hk] at hc
        exact from_rail_lower ha hstep hstate hfinal hyPorts hk hy hc
      · by_cases hY : 3≤y
        · rw [upper_row (by omega) (by unfold width; omega) hY] at hc
          obtain ⟨r,hr,hr',hp⟩ := upper_to_start ha hstep hstate hfinal hyPorts
            (b:=b) (x:=routingWidth l+1+k) (by omega) (by unfold width; omega) hY hy hc
          exact ⟨_,Or.inl ⟨r,hr,hr',rfl⟩,hp⟩
        · obtain ⟨u,hu,v,hv',hru,hpath⟩ := rail_to_lower hk (by omega) hc
          obtain ⟨t,ht,hpath'⟩ := from_rail_lower ha hstep hstate hfinal hyPorts hu hv' hru
          exact ⟨t,ht,hpath.trans hpath'⟩

include ha hstep hstate hfinal hyPorts in
theorem fiber_connected {j : ℕ} {v w : Lattice 3} (hv : F j v) (hw : F j w) :
    FacePath (F j) v w := by
  obtain ⟨r,hr,hv'⟩ := route_root ha hstep hstate hfinal hyPorts hv
  obtain ⟨t,ht,hw'⟩ := route_root ha hstep hstate hfinal hyPorts hw
  exact hv'.trans ((root_unique hr ht) ▸ hw'.reverse)

include ha hstep hstate hfinal hyPorts in
theorem used_color {j : ℕ} {v : Lattice 3} (hv : F j v) : Rails.Used a b j := by
  obtain ⟨r,hr,_⟩ := route_root ha hstep hstate hfinal hyPorts hv
  rcases hr with ⟨i,hi,he,_⟩ | ⟨k,hk,hkb,he,_⟩
  · exact Or.inl (he ▸ (first_valid a).2.1 i (List.mem_range.mpr hi))
  · exact Or.inr ⟨k,hk,hkb,he⟩

end
end
end TranslationTiling.Rails.Thin
