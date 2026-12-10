import TranslationTiling.Rails.EffectiveShape

/-! A shell with two physical planes. The horizontal defects are dominoes,
so their inner cells have a rim on both sides of the normal direction. -/

namespace TranslationTiling.Rails.Thin

open FourLayer (Rect gridMap gridCoset residue residue_self residue_grid_add)
open Compiler.Effective
open scoped Classical
noncomputable section

def scales (w h : ℕ) : Fin 3 → ℕ := ![2*w, 2*h, 2]

def block (v : Lattice 3) : Lattice 3 := point (v 0/2) (v 1/2) (v 2)

def axis (i : Fin 3) (k : ℤ := 1) : Lattice 3 := Pi.single i k

@[simp] theorem axis_zero (i : Fin 3) : axis i 0 = 0 := by
  ext j
  by_cases e : j=i <;> simp [axis,Pi.single_apply,e]

@[simp] theorem point_coord_x (x y z : ℤ) : point x y z 0 = x := rfl
@[simp] theorem point_coord_y (x y z : ℤ) : point x y z 1 = y := rfl
@[simp] theorem point_coord_z (x y z : ℤ) : point x y z 2 = z := rfl

theorem coordinates_eq (u v : Lattice 3) :
    u=v ↔ u 0=v 0 ∧ u 1=v 1 ∧ u 2=v 2 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h₀,h₁,h₂⟩
    ext i
    fin_cases i <;> assumption

def dent (w h : ℕ) (i : Fin 3) : Lattice 3 :=
  ![point (2*(w:ℤ)-2) 1 0, point 1 (2*(h:ℤ)-2) 0, point 1 1 1] i

def tip (i : Fin 3) : Lattice 3 :=
  ![point (-2) 1 0, point 1 (-2) 0, point 1 1 (-1)] i

def Cut (w h : ℕ) (r : Lattice 3) : Prop :=
  (∃ i, r = dent w h i) ∨ r = dent w h 0 + axis 0 ∨ r = dent w h 1 + axis 1

def Padded (w h : ℕ) (r : Lattice 3) : Prop :=
  (r 0 ≤ 3 ∧ r 1 ≤ 3) ∨
  (2*(w:ℤ)-4 ≤ r 0 ∧ r 1 ≤ 3) ∨
  (r 0 ≤ 3 ∧ 2*(h:ℤ)-4 ≤ r 1)

def relocate (w h : ℕ) (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) (r : Lattice 3) :=
  gridMap (scales w h) (X (c (block r))) + r

def modified (w h : ℕ) (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) (r : Lattice 3) :=
  if r = dent w h 0 then tip 0
  else if r = dent w h 1 then tip 1
  else if r = dent w h 2 then tip 2
  else if r = dent w h 0 + axis 0 then tip 0 + axis 0
  else if r = dent w h 1 + axis 1 then tip 1 + axis 1
  else relocate w h X c r

def Raw (w h : ℕ) (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) : Set (Lattice 3) :=
  {v | ∃ r, Rect (scales w h) r ∧ v = relocate w h X c r}

def Shape (w h : ℕ) (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) : Set (Lattice 3) :=
  Set.range (fun r : {r // Rect (scales w h) r} => modified w h X c r.val)

theorem rect_iff {w h : ℕ} {v : Lattice 3} :
    Rect (scales w h) v ↔
      (0 ≤ v 0 ∧ v 0 < 2*(w:ℤ)) ∧
      (0 ≤ v 1 ∧ v 1 < 2*(h:ℤ)) ∧ (0 ≤ v 2 ∧ v 2 < 2) := by
  simp [Rect, Fin.forall_fin_succ, scales]

theorem scales_pos {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h) (i : Fin 3) :
    0 < scales w h i := by
  fin_cases i <;> simp [scales] <;> omega

theorem dent_eq (w h : ℕ) (i : Fin 3) :
    dent w h i = gridMap (scales w h) (axis i) + tip i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [dent, tip, axis, scales, point, gridMap] <;> omega

theorem cut_iff {w h : ℕ} {r : Lattice 3} :
    Cut w h r ↔
      ((r 0 = 2*(w:ℤ)-2 ∨ r 0 = 2*(w:ℤ)-1) ∧ r 1 = 1 ∧ r 2 = 0) ∨
      (r 0 = 1 ∧ (r 1 = 2*(h:ℤ)-2 ∨ r 1 = 2*(h:ℤ)-1) ∧ r 2 = 0) ∨
      (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1) := by
  simp only [Cut, Fin.exists_fin_succ]
  simp only [coordinates_eq, dent, axis, Pi.add_apply, Pi.single_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num <;> omega

theorem cut_rect_pad {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
    {r : Lattice 3} (hr : Cut w h r) : Rect (scales w h) r ∧ Padded w h r := by
  rw [cut_iff] at hr
  rw [rect_iff,Padded]
  omega

macro "thin_coords" : tactic =>
  `(tactic| (simp only [rect_iff,Padded,cut_iff,dent,tip,Pi.add_apply,axis,Pi.single_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two, point_coord_x,point_coord_y,
      point_coord_z] <;> norm_num <;> omega))

theorem shape_mem_iff {w h : ℕ} {X : ℕ → Lattice 3} {c : Lattice 3 → ℕ}
    {v : Lattice 3} : v ∈ Shape w h X c ↔ ∃ r, Rect (scales w h) r ∧ v = modified w h X c r := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r.val,r.property,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨⟨r,hr⟩,rfl⟩

theorem modified_of_not_cut {w h : ℕ} {X : ℕ → Lattice 3} {c : Lattice 3 → ℕ}
    {v : Lattice 3} (hv : ¬ Cut w h v) : modified w h X c v = relocate w h X c v := by
  unfold modified
  split_ifs with h
  all_goals first | rfl | exact (hv (by subst v; unfold Cut; aesop)).elim

theorem modified_residue {w h : ℕ} {X : ℕ → Lattice 3} {c : Lattice 3 → ℕ}
    (r : Lattice 3) (hr : Rect (scales w h) r) :
    residue (scales w h) (modified w h X c r) = r := by
  have moved (i : Fin 3) (v : Lattice 3) (hv : r = dent w h i + v) :
      residue (scales w h) (tip i + v) = r := by
    have he : r = gridMap (scales w h) (axis i) + (tip i+v) := by
      rw [hv, dent_eq, add_assoc]
    rw [← residue_grid_add (scales w h) (axis i), ← he, residue_self hr]
  unfold modified
  split_ifs with h0 h1 h2 h3 h4
  · simpa only [add_zero] using moved 0 0 (by simpa using h0)
  · simpa only [add_zero] using moved 1 0 (by simpa using h1)
  · simpa only [add_zero] using moved 2 0 (by simpa using h2)
  · exact moved 0 _ h3
  · exact moved 1 _ h4
  · rw [relocate, residue_grid_add, residue_self hr]

theorem fundamental {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
    (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) :
    ExactTiling (Set.range (gridMap (scales w h))) (Shape w h X c) :=
  FourLayer.representatives_fundamental _ (scales_pos hw hh) _
    (fun r => modified_residue r.val r.property)

section
variable {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
variable (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ)
variable (hX : X 0 = 0)
variable (hc : ∀ r, Rect (scales w h) r → Padded w h r → c (block r) = 0)

include hX hc in
theorem fixed_mem {r : Lattice 3} (hr : Rect (scales w h) r)
    (hp : Padded w h r) (hd : ¬ Cut w h r) : r ∈ Shape w h X c := by
  refine shape_mem_iff.mpr ⟨r,hr,?_⟩
  rw [modified_of_not_cut hd, relocate, hc r hr hp, hX, map_zero, zero_add]

include hw hh hX hc in
theorem raw_missing {v : Lattice 3} (hv : v ∈ Raw w h X c) (hm : v ∉ Shape w h X c) :
    Cut w h v := by
  obtain ⟨r,hr,rfl⟩ := hv
  by_cases hd : Cut w h r
  · rw [relocate, hc r hr (cut_rect_pad hw hh hd).2, hX, map_zero, zero_add]
    exact hd
  · exact (hm (shape_mem_iff.mpr ⟨r,hr,(modified_of_not_cut hd).symm⟩)).elim

theorem raw_face {v : Lattice 3} (hv : v ∈ Raw w h X c) :
    ∃ dx dy : ℤ, (dx = 1 ∨ dx = -1) ∧ (dy = 1 ∨ dy = -1) ∧
      v + axis 0 dx ∈ Raw w h X c ∧ v + axis 1 dy ∈ Raw w h X c ∧
      v + axis 0 dx + axis 1 dy ∈ Raw w h X c := by
  obtain ⟨r,hr,rfl⟩ := hv
  let dx : ℤ := if r 0 % 2 = 0 then 1 else -1
  let dy : ℤ := if r 1 % 2 = 0 then 1 else -1
  have he (u v : ℤ) (hu : u = 0 ∨ u = dx) (hv : v = 0 ∨ v = dy) :
      relocate w h X c r + axis 0 u + axis 1 v ∈ Raw w h X c := by
    let t := r + axis 0 u + axis 1 v
    have h₀ : t 0 = r 0 + u := by simp [t, axis]
    have h₁ : t 1 = r 1 + v := by simp [t, axis]
    have h₂ : t 2 = r 2 := by simp [t, axis]
    have ht : Rect (scales w h) t := by
      rw [rect_iff,h₀,h₁,h₂]
      rw [rect_iff] at hr
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
        (try dsimp [dx,dy]) <;> (try split_ifs) <;> omega
    have hb : block t = block r := by
      ext i
      fin_cases i <;> simp [block, point, h₀, h₁, h₂]
      · rcases hu with rfl|rfl <;> (try dsimp [dx]) <;> (try split_ifs) <;> omega
      · rcases hv with rfl|rfl <;> (try dsimp [dy]) <;> (try split_ifs) <;> omega
    refine ⟨t,ht,?_⟩
    simp only [relocate,hb,t,← add_assoc]
  refine ⟨dx,dy,by dsimp [dx]; split <;> simp,by dsimp [dy]; split <;> simp,?_,?_,?_⟩
  · simpa [axis] using he dx 0 (Or.inr rfl) (Or.inl rfl)
  · simpa [axis] using he 0 dy (Or.inl rfl) (Or.inr rfl)
  · exact he dx dy (Or.inr rfl) (Or.inr rfl)

include hw hh hX hc in
private theorem fixed_transverse (i j : Fin 3) (hji : j ≠ i) :
    dent w h i + axis j ∈ Shape w h X c := by
  apply fixed_mem X c hX hc
  all_goals
    fin_cases i <;> fin_cases j <;> (try contradiction) <;> thin_coords

include hw hh hX hc in
private theorem fixed_inner (i : Fin 3) (hi : i ≠ 2) :
    dent w h i + axis i (-1) ∈ Shape w h X c := by
  apply fixed_mem X c hX hc
  all_goals
    fin_cases i <;> (try contradiction) <;> thin_coords

include hw hh hX hc in
private theorem fixed_rim_x (u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : v = -1 ∨ v = 1) :
    dent w h 0 + axis 0 u + axis 1 v ∈ Shape w h X c := by
  apply fixed_mem X c hX hc
  all_goals thin_coords

include hw hh hX hc in
private theorem fixed_rim_y (u v : ℤ) (hu : u = -1 ∨ u = 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    dent w h 1 + axis 0 u + axis 1 v ∈ Shape w h X c := by
  apply fixed_mem X c hX hc
  all_goals thin_coords

include hw hh hX hc in
private theorem fixed_rim_z (j : Fin 3) (hj : j ≠ 2) (v : ℤ) (hv : v = -1 ∨ v = 1) :
    dent w h 2 + axis j v ∈ Shape w h X c := by
  apply fixed_mem X c hX hc
  all_goals
    fin_cases j <;> (try contradiction) <;> thin_coords

include hw hh hX hc in
private theorem raw_cannot_cover {A : Set (Lattice 3)} (hA : ExactTiling A (Shape w h X c))
    {a b v : Lattice 3} (ha : a ∈ A) (hb : b ∈ A) (hne : b ≠ a)
    (i : Fin 3) (hv : v ∈ Raw w h X c) (he : b+v = a+dent w h i) : False := by
  obtain ⟨dx,dy,hx,hy,hvx,hvy,hvxy⟩ := raw_face X c hv
  have exclude {t : Lattice 3} (ht : dent w h i+t ∈ Shape w h X c)
      (hr : v+t ∈ Raw w h X c) : Cut w h (v+t) := by
    apply raw_missing hw hh X c hX hc hr
    intro hmem
    apply hne
    apply Kim.exactTiling_centers_eq hA hb ha hmem ht
    rw [← add_assoc,he,add_assoc]
  have avoid {t : Lattice 3} (ht : dent w h i+t ∈ Shape w h X c)
      (hr : v+t ∈ Shape w h X c) : False := by
    apply hne
    apply Kim.exactTiling_centers_eq hA hb ha hr ht
    rw [← add_assoc,he,add_assoc]
  fin_cases i
  · have h₁ := exclude (by simpa using fixed_rim_x hw hh X c hX hc 0 dy (by omega) (hy.symm)) hvy
    have h₂ := exclude (t := axis 0 dx + axis 1 dy)
      (by rw [←add_assoc]; exact fixed_rim_x hw hh X c hX hc dx dy (by omega) (hy.symm))
      (by rwa [←add_assoc])
    have hloc : 2*(w:ℤ)-2 ≤ v 0 ∧ v 0 < 2*(w:ℤ) ∧
        (v 1 = 0 ∨ v 1 = 2) ∧ v 2 = 0 := by
      simp [cut_iff,axis] at h₁ h₂
      omega
    apply avoid (fixed_transverse hw hh X c hX hc 0 2 (by decide))
    apply fixed_mem X c hX hc
    all_goals simp [rect_iff,Padded,cut_iff,axis] <;> omega
  · have h₁ := exclude (by simpa using fixed_rim_y hw hh X c hX hc dx 0 (hx.symm) (by omega)) hvx
    have h₂ := exclude (t := axis 0 dx + axis 1 dy)
      (by rw [←add_assoc]; exact fixed_rim_y hw hh X c hX hc dx dy (hx.symm) (by omega))
      (by rwa [←add_assoc])
    have hloc : (v 0 = 0 ∨ v 0 = 2) ∧ 2*(h:ℤ)-2 ≤ v 1 ∧ v 1 < 2*(h:ℤ) ∧ v 2 = 0 := by
      simp [cut_iff,axis] at h₁ h₂
      omega
    apply avoid (fixed_transverse hw hh X c hX hc 1 2 (by decide))
    apply fixed_mem X c hX hc
    all_goals simp [rect_iff,Padded,cut_iff,axis] <;> omega
  · have h₁ := exclude (fixed_rim_z hw hh X c hX hc 0 (by decide) dx (hx.symm)) hvx
    have h₂ := exclude (fixed_rim_z hw hh X c hX hc 1 (by decide) dy (hy.symm)) hvy
    simp [cut_iff,axis] at h₁ h₂
    omega

theorem modified_dent {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
    (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) (i : Fin 3) :
    modified w h X c (dent w h i) = tip i := by
  have h₁ : dent w h 1 ≠ dent w h 0 := by
    intro e
    have he := congrFun e (0 : Fin 3)
    simp [dent] at he
    omega
  have h₂ : dent w h 2 ≠ dent w h 0 := by
    intro e
    have he := congrFun e (2 : Fin 3)
    simp [dent] at he
  have h₃ : dent w h 2 ≠ dent w h 1 := by
    intro e
    have he := congrFun e (2 : Fin 3)
    simp [dent] at he
  fin_cases i
  · simp [modified]
  · change modified w h X c (dent w h 1) = tip 1
    simp only [modified,if_neg h₁,if_true]
  · change modified w h X c (dent w h 2) = tip 2
    simp only [modified,if_neg h₂,if_neg h₃,if_true]

theorem modified_outer {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
    (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) (i : Fin 3) (hi : i ≠ 2) :
    modified w h X c (dent w h i + axis i) = tip i + axis i := by
  have h₀ (i : Fin 3) (hi : i ≠ 2) (j : Fin 3) :
      dent w h i + axis i ≠ dent w h j := by
    intro e
    have ⟨e₀,e₁,e₂⟩ := (coordinates_eq _ _).mp e
    fin_cases i <;> fin_cases j <;> (try contradiction) <;>
      simp only [dent,Pi.add_apply,axis,Pi.single_apply,Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_two,point_coord_x,point_coord_y,point_coord_z] at e₀ e₁ e₂ <;>
      (try norm_num at e₀ e₁ e₂) <;> omega
  have h₁ : dent w h 1 + axis 1 ≠ dent w h 0 + axis 0 := by
    intro e
    have e₀ := congrFun e (0 : Fin 3)
    simp only [dent,Pi.add_apply,axis,Pi.single_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,point_coord_x] at e₀
    norm_num at e₀
    omega
  fin_cases i
  · change modified w h X c (dent w h 0 + axis 0) = tip 0 + axis 0
    simp only [modified,if_neg (h₀ 0 (by decide) 0),if_neg (h₀ 0 (by decide) 1),
      if_neg (h₀ 0 (by decide) 2),if_true]
  · change modified w h X c (dent w h 1 + axis 1) = tip 1 + axis 1
    simp only [modified,if_neg (h₀ 1 (by decide) 0),if_neg (h₀ 1 (by decide) 1),
      if_neg (h₀ 1 (by decide) 2),if_neg h₁,if_true]
  · exact (hi rfl).elim

theorem tip_mem {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
    (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) (i : Fin 3) :
    tip i ∈ Shape w h X c :=
  shape_mem_iff.mpr ⟨_,(cut_rect_pad hw hh (Or.inl ⟨i,rfl⟩)).1,
    (modified_dent hw hh X c i).symm⟩

theorem outer_mem {w h : ℕ} (hw : 3 ≤ w) (hh : 3 ≤ h)
    (X : ℕ → Lattice 3) (c : Lattice 3 → ℕ) (i : Fin 3) (hi : i ≠ 2) :
    tip i + axis i ∈ Shape w h X c := by
  have hd : Cut w h (dent w h i + axis i) := by
    fin_cases i <;> first | contradiction | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  exact shape_mem_iff.mpr ⟨_,(cut_rect_pad hw hh hd).1,(modified_outer hw hh X c i hi).symm⟩

include hw hh hX hc in
private theorem modified_forward (i : Fin 3) {A : Set (Lattice 3)}
    (hA : ExactTiling A (Shape w h X c)) {a : Lattice 3} (ha : a ∈ A) :
    a+gridMap (scales w h) (axis i) ∈ A := by
  have hr : Rect (scales w h) (dent w h i) :=
    (cut_rect_pad hw hh (Or.inl ⟨i,rfl⟩)).1
  have hd : dent w h i ∉ Shape w h X c := by
    intro hm
    obtain ⟨r,hr',he⟩ := shape_mem_iff.mp hm
    have ee := congrArg (residue (scales w h)) he
    rw [residue_self hr, modified_residue r hr'] at ee
    rw [←ee, modified_dent hw hh] at he
    have hcoord := congrFun he i
    fin_cases i <;> simp [dent,tip,point] at hcoord <;> omega
  obtain ⟨⟨b,v⟩,he⟩ := hA.2 (a+dent w h i)
  have he : b.val+v.val = a+dent w h i := he
  have hne : b.val ≠ a := by
    intro eb
    rw [eb] at he
    exact hd (add_left_cancel he ▸ v.property)
  have overlap {t : Lattice 3} (hv : v.val+t ∈ Shape w h X c)
      (ha' : dent w h i+t ∈ Shape w h X c) : False := by
    apply hne
    apply Kim.exactTiling_centers_eq hA b.property ha hv ha'
    rw [←add_assoc,he,add_assoc]
  have next_mem (j : Fin 3) : tip j + axis j ∈ Shape w h X c := by
    by_cases hj : j = 2
    · subst j
      apply fixed_mem X c hX hc
      all_goals thin_coords
    · exact outer_mem hw hh X c j hj
  have next_outer (j : Fin 3) (hj : j ≠ 2) : tip j+axis j+axis j ∈ Shape w h X c := by
    apply fixed_mem X c hX hc
    all_goals
      fin_cases j <;> (try contradiction) <;> thin_coords
  have from_tip (j : Fin 3) (hv : v.val = tip j) : b.val = a+gridMap (scales w h) (axis i) := by
    have eq : j=i := by
      by_contra hji
      apply overlap (t := axis j) ?_ (fixed_transverse hw hh X c hX hc i j hji)
      rw [hv]
      exact next_mem j
    rw [hv,eq,dent_eq,←add_assoc] at he
    exact add_right_cancel he
  have from_outer (j : Fin 3) (hj : j ≠ 2) (hv : v.val = tip j+axis j) : False := by
    by_cases eq : j=i
    · subst j
      apply overlap (t := axis i (-1)) ?_ (fixed_inner hw hh X c hX hc i hj)
      rw [hv,add_assoc]
      have hz : axis i+axis i (-1) = 0 := by
        ext k
        by_cases hki : k=i <;> simp [axis,Pi.single_apply,hki]
      rw [hz,add_zero]
      exact tip_mem hw hh X c i
    · apply overlap (t := axis j) ?_ (fixed_transverse hw hh X c hX hc i j eq)
      rw [hv]
      exact next_outer j hj
  obtain ⟨r,hr',hv⟩ := shape_mem_iff.mp v.property
  unfold modified at hv
  split_ifs at hv
  · exact from_tip 0 hv ▸ b.property
  · exact from_tip 1 hv ▸ b.property
  · exact from_tip 2 hv ▸ b.property
  · exact (from_outer 0 (by decide) hv).elim
  · exact (from_outer 1 (by decide) hv).elim
  · exact (raw_cannot_cover hw hh X c hX hc hA ha b.property hne i ⟨r,hr',hv⟩ he).elim

include hw hh hX hc in
theorem rigidity (A : Set (Lattice 3)) (hA : ExactTiling A (Shape w h X c)) :
    ∃ t, A=gridCoset (scales w h) t := by
  refine FourLayer.coset_of_positive (scales_pos hw hh) (fundamental hw hh X c) ?_ A hA ?_
  · classical
    let F := (FourLayer.boxFinset (scales w h)).image (modified w h X c)
    have hf : ∀ v∈Shape w h X c, v∈F := by
      intro v hv
      obtain ⟨r,hr,rfl⟩ := shape_mem_iff.mp hv
      exact Finset.mem_image.mpr ⟨r,(FourLayer.mem_boxFinset _ _).mpr hr,rfl⟩
    refine ⟨(F.sup (fun v => ∑ i : Fin 3, (v i).natAbs):ℕ), fun v hv i => ?_⟩
    have h₁ := Finset.le_sup (f := fun v => ∑ i : Fin 3, (v i).natAbs) (hf v hv)
    have h₂ := Finset.single_le_sum (f := fun i : Fin 3 => (v i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Int.le_natAbs.trans (by exact_mod_cast h₂.trans h₁)
  · exact fun _ ha i => modified_forward hw hh X c hX hc i hA ha

end
end
end TranslationTiling.Rails.Thin
