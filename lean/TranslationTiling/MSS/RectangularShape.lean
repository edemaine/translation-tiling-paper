import TranslationTiling.MSS.FrameConnectivity

/-! The rectangular version of the five-marker rigidity gadget. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

def point (x y z : ℤ) : Lattice 3 := ![x, y, z]

@[simp] theorem point_x (x y z : ℤ) : point x y z 0 = x := rfl
@[simp] theorem point_y (x y z : ℤ) : point x y z 1 = y := rfl
@[simp] theorem point_z (x y z : ℤ) : point x y z 2 = z := rfl

theorem eq_coords {u v : Lattice 3} (hx : u 0 = v 0) (hy : u 1 = v 1) (hz : u 2 = v 2) :
    u = v := by
  ext i
  fin_cases i <;> assumption

def dilation : Lattice 3 →+ Lattice 3 where
  toFun p := point (24*p 0) (4*p 1) (4*p 2)
  map_zero' := by apply eq_coords <;> simp
  map_add' u v := by apply eq_coords <;> simp <;> omega

@[simp] theorem dilation_x (u : Lattice 3) : dilation u 0 = 24*u 0 := rfl
@[simp] theorem dilation_y (u : Lattice 3) : dilation u 1 = 4*u 1 := rfl
@[simp] theorem dilation_z (u : Lattice 3) : dilation u 2 = 4*u 2 := rfl

theorem dilation_injective : Function.Injective dilation := by
  intro u v h
  apply eq_coords
  · have := congrFun h 0; simp at this; omega
  · have := congrFun h 1; simp at this; omega
  · have := congrFun h 2; simp at this; omega

def lo (i : Fin 5) : ℤ := (![1, 5, 10, 16, 16] : Fin 5 → ℤ) i
def hi (i : Fin 5) : ℤ := (![3, 8, 14, 21, 22] : Fin 5 → ℤ) i

def special (b : Bool) : Fin 5 := if b then 4 else 3

def brick (a b c d : ℤ) : Finset (Lattice 3) :=
  (Finset.Icc a b ×ˢ (Finset.Icc c d ×ˢ Finset.Icc c d)).image
    (fun p : ℤ × ℤ × ℤ => point p.1 p.2.1 p.2.2)

theorem mem_brick {x : Lattice 3} {a b c d : ℤ} :
    x ∈ brick a b c d ↔ (a ≤ x 0 ∧ x 0 ≤ b) ∧
      (c ≤ x 1 ∧ x 1 ≤ d) ∧ (c ≤ x 2 ∧ x 2 ≤ d) := by
  simp only [brick, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨i,j,k⟩, h, rfl⟩
    exact h
  · intro h
    exact ⟨(x 0,x 1,x 2),h,eq_coords rfl rfl rfl⟩

def box : Finset (Lattice 3) := brick 0 23 (-1) 2

theorem mem_box {x : Lattice 3} :
    x ∈ box ↔ (0 ≤ x 0 ∧ x 0 ≤ 23) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 2) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 2) :=
  mem_brick

def shell (i : Fin 5) : Finset (Lattice 3) :=
  brick (lo i) (hi i) (-1) 1 \ brick (lo i+1) (hi i-1) 0 0

theorem mem_shell {i : Fin 5} {x : Lattice 3} :
    x ∈ shell i ↔ ((lo i ≤ x 0 ∧ x 0 ≤ hi i) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧
      (-1 ≤ x 2 ∧ x 2 ≤ 1)) ∧
      (x 0 = lo i ∨ x 0 = hi i ∨ x 1 = -1 ∨ x 1 = 1 ∨ x 2 = -1 ∨ x 2 = 1) := by
  simp only [shell, Finset.mem_sdiff, mem_brick]
  omega

def active (b : Bool) (i : Fin 5) : Prop := i.val < 3 ∨ i = special b

instance (b : Bool) (i : Fin 5) : Decidable (active b i) := inferInstanceAs (Decidable (_ ∨ _))

def holes (b : Bool) : Finset (Lattice 3) :=
  (Finset.univ.filter (active b)).biUnion shell

theorem mem_holes {b : Bool} {x : Lattice 3} :
    x ∈ holes b ↔ ∃ i, active b i ∧ x ∈ shell i := by
  simp [holes]

theorem shell_bounds (i : Fin 5) : 1 ≤ lo i ∧ lo i + 2 ≤ hi i ∧ hi i ≤ 22 := by
  fin_cases i <;> decide

theorem shell_width_injective : Function.Injective (fun i : Fin 5 => hi i - lo i) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem shell_separated {b : Bool} {i j : Fin 5} (ai : active b i) (aj : active b j)
    (h : i ≠ j) : hi i + 1 < lo j ∨ hi j + 1 < lo i := by
  cases b <;> fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | exact (by decide : ¬ active _ _) ai |>.elim
    | exact (by decide : ¬ active _ _) aj |>.elim
    | decide

theorem holes_bounds {b : Bool} {x : Lattice 3} (h : x ∈ holes b) :
    (1 ≤ x 0 ∧ x 0 ≤ 22) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 1) := by
  obtain ⟨i, _, hi⟩ := mem_holes.mp h
  have hb := (mem_shell.mp hi).1
  have hl := shell_bounds i
  omega

def body (b : Bool) : Finset (Lattice 3) := box \ holes b

def bumpStep (Q : ℕ) (i : Fin 5) : Lattice 3 :=
  if i = 0 then point 24 0 0 else if i = 1 then point 0 4 0
  else if i = 2 then point 0 0 4 else point 0 0 (4*Q)

def component (Q : ℕ) (b : Bool) : Finset (Lattice 3) :=
  body b ∪ (Finset.univ.filter (active b)).biUnion
    (fun i => (shell i).image (bumpStep Q i + ·))

theorem mem_component {Q : ℕ} {b : Bool} {x : Lattice 3} :
    x ∈ component Q b ↔ x ∈ body b ∨
      ∃ i, active b i ∧ ∃ t ∈ shell i, x = bumpStep Q i + t := by
  simp only [component, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, eq_comm]

theorem body_mem {Q : ℕ} {b : Bool} {x : Lattice 3} (hx : x ∈ body b) :
    x ∈ component Q b := mem_component.mpr (Or.inl hx)

theorem bump_mem {Q : ℕ} {b : Bool} {i : Fin 5} (ha : active b i) {x : Lattice 3}
    (hx : x ∈ shell i) : bumpStep Q i + x ∈ component Q b :=
  mem_component.mpr (Or.inr ⟨i, ha, x, hx, rfl⟩)

theorem outer_row {b : Bool} {x : Lattice 3} (h : x ∈ box)
    (hr : x 0 = 0 ∨ x 1 = 2) : x ∈ body b := by
  refine Finset.mem_sdiff.mpr ⟨h, ?_⟩
  intro hh
  have := holes_bounds hh
  omega

theorem origin_mem (Q : ℕ) (b : Bool) : 0 ∈ component Q b :=
  body_mem (outer_row (mem_box.mpr (by decide)) (Or.inl rfl))

theorem shell_path_to_corner (i : Fin 5) (x : Lattice 3) (hx : x ∈ shell i) :
    let upper : Lattice 3 := point (hi i) 1 1
    FacePath (fun v => v ∈ shell i) x upper := by
  let lower := point (lo i) (-1) (-1)
  let upper := point (hi i) 1 1
  have hb (v : Lattice 3) : v ∈ shell i ↔
      (∀ k, lower k ≤ v k ∧ v k ≤ upper k) ∧
        ∃ k, v k = lower k ∨ v k = upper k := by
    rw [mem_shell]
    constructor
    · rintro ⟨⟨h₀,h₁,h₂⟩, h⟩
      refine ⟨?_, ?_⟩
      · intro k; fin_cases k <;> assumption
      · rcases h with h|h|h|h|h|h
        · exact ⟨0, Or.inl h⟩
        · exact ⟨0, Or.inr h⟩
        · exact ⟨1, Or.inl h⟩
        · exact ⟨1, Or.inr h⟩
        · exact ⟨2, Or.inl h⟩
        · exact ⟨2, Or.inr h⟩
    · rintro ⟨h, k, hk⟩
      refine ⟨⟨h 0, h 1, h 2⟩, ?_⟩
      fin_cases k
      · exact hk.elim Or.inl (fun z => Or.inr (Or.inl z))
      · exact hk.elim (fun z => Or.inr (Or.inr (Or.inl z)))
          (fun z => Or.inr (Or.inr (Or.inr (Or.inl z))))
      · exact hk.elim (fun z => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
          (fun z => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  obtain ⟨hxb, j, hj⟩ := (hb x).mp hx
  let a : Lattice 3 := fun k => if k=j then x j else lower k
  let b : Lattice 3 := fun k => if k=j then x j else upper k
  have ha (k) : a k ≤ x k ∧ x k ≤ b k := by
    by_cases hk : k=j
    · subst k; simp [a,b]
    · simpa [a,b,hk] using hxb k
  have hface (v : Lattice 3) (hv : ∀ k, a k ≤ v k ∧ v k ≤ b k) : v ∈ shell i := by
    have he : v j = x j := by have := hv j; simp [a,b] at this; omega
    apply (hb v).mpr
    refine ⟨?_, j, he ▸ hj⟩
    intro k
    by_cases hk : k=j
    · subst k; rw [he]; exact hxb j
    · simpa [a,b,hk] using hv k
  have first := FacePath.box3 (fun v => v ∈ shell i) a b x b ha
    (fun k => ⟨(ha k).1.trans (ha k).2, le_rfl⟩) hface
  obtain ⟨j', hj'⟩ : ∃ k : Fin 3, k ≠ j := by
    by_cases he : j = 0
    · exact ⟨1, by rw [he]; decide⟩
    · exact ⟨0, Ne.symm he⟩
  have last : FacePath (fun v => v ∈ shell i) b (Function.update b j (upper j)) := by
    apply FacePath.axis
    intro t ht ht'
    have hjb := hxb j
    have hhij : b j = x j := by simp [b]
    simp only [hhij, min_eq_left hjb.2, max_eq_right hjb.2] at ht ht'
    apply (hb _).mpr
    refine ⟨?_, j', Or.inr ?_⟩
    · intro k
      by_cases hk : k=j
      · subst k; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hk, b, ite_eq_right hk]
        exact ⟨(hxb k).1.trans (hxb k).2, le_rfl⟩
    · simp [b, hj']
  have he : Function.update b j (upper j) = upper := by
    funext k
    by_cases hk : k=j
    · subst k; simp
    · simp [b, hk]
  rw [he] at last
  exact first.trans last

theorem shell_path (i : Fin 5) {x y : Lattice 3} (hx : x ∈ shell i) (hy : y ∈ shell i) :
    FacePath (fun v => v ∈ shell i) x y :=
  (shell_path_to_corner i x hx).trans (shell_path_to_corner i y hy).reverse

end TranslationTiling.MSS.Rectangular
