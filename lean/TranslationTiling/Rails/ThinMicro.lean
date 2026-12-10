import TranslationTiling.Rails.ThinPaths

/-! Lifting the two-layer palette through the horizontal 2-by-2 blocks. -/

namespace TranslationTiling.Rails.Thin
open scoped Classical
noncomputable section

def core (v : Lattice 3) : Lattice 3 := point (2*v 0) (2*v 1) (v 2)

@[simp] theorem core_x (v : Lattice 3) : core v 0 = 2*v 0 := rfl
@[simp] theorem core_y (v : Lattice 3) : core v 1 = 2*v 1 := rfl
@[simp] theorem core_z (v : Lattice 3) : core v 2 = v 2 := rfl

@[simp] theorem block_x (v : Lattice 3) : block v 0 = v 0/2 := rfl
@[simp] theorem block_y (v : Lattice 3) : block v 1 = v 1/2 := rfl
@[simp] theorem block_z (v : Lattice 3) : block v 2 = v 2 := rfl

@[simp] theorem block_core (v : Lattice 3) : block (core v) = v := by
  rw [coordinates_eq]
  simp

theorem block_rect_iff {a b : ℕ} {l : List Move} {v : Lattice 3} :
    FourLayer.Rect (scales (width b l) (depth a)) v ↔
      ∀ j : Fin 3, 0≤block v j ∧
        block v j<(![(width b l:ℤ),(depth a:ℤ),2] : Lattice 3) j := by
  rw [rect_iff]
  constructor
  · intro h i
    fin_cases i
    · change 0≤v 0/2 ∧ v 0/2<(width b l:ℤ); omega
    · change 0≤v 1/2 ∧ v 1/2<(depth a:ℤ); omega
    · exact h.2.2
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    change 0≤v 0/2 ∧ v 0/2<(width b l:ℤ) at h₀
    change 0≤v 1/2 ∧ v 1/2<(depth a:ℤ) at h₁
    change 0≤v 2 ∧ v 2<2 at h₂
    omega

def MicroFiber (a b : ℕ) (p : List ℕ) (l : List Move) (j : ℕ) (v : Lattice 3) : Prop :=
  Fiber a b p l j (block v) ∧ ¬ Cut (width b l) (depth a) v

theorem micro_iff {a b : ℕ} {p : List ℕ} {l : List Move} {j : ℕ} {v : Lattice 3} :
    MicroFiber a b p l j v ↔ FourLayer.Rect (scales (width b l) (depth a)) v ∧
      color a b p l (block v)=j ∧ ¬ Cut (width b l) (depth a) v := by
  rw [block_rect_iff]
  exact and_assoc

theorem core_safe (w h : ℕ) (v : Lattice 3) : ¬ Cut w h (core v) := by
  simp only [cut_iff,core_x,core_y,core_z]
  omega

theorem micro_core {a b : ℕ} {p : List ℕ} {l : List Move} {j : ℕ} {v : Lattice 3}
    (hv : Fiber a b p l j v) : MicroFiber a b p l j (core v) :=
  ⟨by simpa using hv,core_safe _ _ v⟩

private theorem path_of_delta (P : Lattice 3 → Prop) {u v : Lattice 3}
    (hu : P u) (hv : P v) (i : Fin 3) (e : ℤ) (he : e=0 ∨ e=1 ∨ e= -1)
    (hd : v=u+axis i e) : FacePath P u v := by
  rcases he with rfl|rfl|rfl
  · simpa [hd] using (Relation.ReflTransGen.refl : FacePath P u u)
  · exact FacePath.step hu hv ⟨i,Or.inl hd⟩
  · refine FacePath.step hu hv ⟨i,Or.inr ?_⟩
    rw [hd, add_assoc]
    have h₀ : axis i (-1)+axis i 1=0 := by
      ext j
      by_cases h : j=i <;> simp [axis,Pi.single_apply,h]
    change u=u+(axis i (-1)+axis i)
    rw [h₀,add_zero]

theorem to_core {a b : ℕ} {p : List ℕ} {l : List Move} {j : ℕ} {v : Lattice 3}
    (hv : MicroFiber a b p l j v) :
    FacePath (MicroFiber a b p l j) v (core (block v)) := by
  let u := point (2*(v 0/2)) (v 1) (v 2)
  have hu : block u=block v := by rw [coordinates_eq]; simp [u]
  have hsafe : ¬ Cut (width b l) (depth a) u := by
    intro hc
    apply hv.2
    rw [cut_iff] at hc ⊢
    simp only [u,point_coord_x,point_coord_y,point_coord_z] at hc
    omega
  have hp : MicroFiber a b p l j u := ⟨hu.symm ▸ hv.1,hsafe⟩
  have hstep : u = v+axis 0 (-(v 0%2)) := by
    rw [coordinates_eq]
    simp [u,axis]
    omega
  have hstep' : core (block v)=u+axis 1 (-(v 1%2)) := by
    rw [coordinates_eq]
    simp [u,axis]
    omega
  exact (path_of_delta _ hv hp 0 _ (by omega) hstep).trans
    (path_of_delta _ hp (micro_core hv.1) 1 _ (by omega) hstep')

private theorem lifted_step {a b : ℕ} {p : List ℕ} {l : List Move} {j : ℕ}
    {u v : Lattice 3} (ha : 0<a) (hu : Fiber a b p l j u) (hv : Fiber a b p l j v)
    (i : Fin 3) (he : v=u+axis i) :
    FacePath (MicroFiber a b p l j) (core u) (core v) := by
  let w := width b l
  let h := depth a
  let C := MicroFiber a b p l j
  by_cases hz : i=2
  · subst i
    apply path_of_delta C (micro_core hu) (micro_core hv) 2 1 (by simp)
    rw [he,coordinates_eq]
    simp [axis]
  have hvcore : core v=core u+axis i+axis i := by
    rw [he,coordinates_eq]
    fin_cases i <;> (try contradiction) <;> simp [axis] <;> omega
  let t := core u+axis i
  have hblock : block t=u := by
    rw [coordinates_eq]
    fin_cases i <;> (try contradiction) <;> simp [t,axis] <;> omega
  by_cases hc : Cut w h t
  · have hcase :
        (i=0 ∧ u 0=0 ∧ u 1=(h:ℤ)-1 ∧ u 2=0) ∨
        (i=1 ∧ u 0=(w:ℤ)-1 ∧ u 1=0 ∧ u 2=0) := by
      rw [cut_iff] at hc
      fin_cases i <;> (try contradiction) <;> simp [t,axis] at hc ⊢ <;> omega
    have hu0 : u 2=0 := by rcases hcase with h'|h' <;> exact h'.2.2.2
    have hv0 : v 2=0 := by rw [he]; simp [axis,Pi.single_apply,hz,Ne.symm hz,hu0]
    have huc : Padded w h (core u) := by
      rcases hcase with h'|h' <;> simp only [Padded,core_x,core_y] <;> omega
    have hut : Padded w h (core u+axis 2) := by
      simpa only [Padded,Pi.add_apply,core_x,core_y,show axis 2 1 0=0 by decide,
        show axis 2 1 1=0 by decide,add_zero] using huc
    have hvt : Padded w h (core v+axis 2) := by
      rw [he]
      rcases hcase with ⟨rfl,hu₀,hu₁,_⟩|⟨rfl,hu₀,hu₁,_⟩ <;> simp [Padded,axis,hu₀,hu₁] <;> omega
    have htt : Padded w h (t+axis 2) := by
      rcases hcase with ⟨rfl,hu₀,hu₁,_⟩|⟨rfl,hu₀,hu₁,_⟩ <;>
        simp [t,Padded,axis,hu₀,hu₁] <;> omega
    have hrt : FourLayer.Rect (scales w h) (core u) :=
      (micro_iff.mp (micro_core hu)).1
    have hj : j=0 := by
      rw [←hu.2]
      simpa using padded_zero a b p l (by
        exact ha) (core u) hrt huc
    subst j
    have upper (r : Lattice 3) (hr : FourLayer.Rect (scales w h) r) (hz : r 2=0)
        (hp : Padded w h (r+axis 2)) (hs : ¬ (r 0=1 ∧ r 1=1)) :
        MicroFiber a b p l 0 (r+axis 2) := by
      have hh : FourLayer.Rect (scales w h) (r+axis 2) := by
        rw [rect_iff] at hr ⊢
        simp [axis,hz,hr]
      exact micro_iff.mpr ⟨hh,padded_zero a b p l ha _ hh hp,
        by simp [cut_iff,axis,hz,hs]⟩
    have ht0 : FourLayer.Rect (scales w h) t := block_rect_iff.mpr (hblock ▸ hu.1)
    have htz : t 2=0 := by simp [t,axis,Pi.single_apply,hz,Ne.symm hz,hu0]
    have up₁ := upper (core u) hrt hu0 hut (by simp; omega)
    have up₂ := upper t ht0 htz htt (by fin_cases i <;> (try contradiction) <;> simp [t,axis] <;> omega)
    have up₃ := upper (core v) (micro_iff.mp (micro_core hv)).1 hv0 hvt (by simp; omega)
    have p₀ := path_of_delta C (micro_core hu) up₁ 2 1 (by simp) rfl
    have p₁ := path_of_delta C up₁ up₂ i 1 (by simp) (by dsimp [t]; abel)
    have p₂ := path_of_delta C up₂ up₃ i 1 (by simp) (by rw [hvcore]; dsimp [t]; abel)
    have p₃ := path_of_delta C (micro_core hv) up₃ 2 1 (by simp) rfl
    exact p₀.trans (p₁.trans (p₂.trans p₃.reverse))
  · have ht : C t := ⟨hblock.symm ▸ hu,hc⟩
    exact (path_of_delta C (micro_core hu) ht i 1 (by simp) rfl).trans
      (path_of_delta C ht (micro_core hv) i 1 (by simp) hvcore)

theorem lift_path {a b : ℕ} {p : List ℕ} {l : List Move} {j : ℕ}
    (ha : 0<a) {u v : Lattice 3} (hp : FacePath (Fiber a b p l j) u v) :
    FacePath (MicroFiber a b p l j) (core u) (core v) := by
  induction hp with
  | refl => exact .refl
  | @tail x y _ hh ih =>
    obtain ⟨hx,hy,i,he|he⟩ := hh
    · exact ih.trans (lifted_step ha hx hy i he)
    · exact ih.trans (lifted_step ha hy hx i he).reverse

end
end TranslationTiling.Rails.Thin
