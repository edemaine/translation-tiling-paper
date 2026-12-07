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
  toFun p := point (5*p 0) (3*p 1) (3*p 2)
  map_zero' := by apply eq_coords <;> simp
  map_add' u v := by apply eq_coords <;> simp <;> omega

@[simp] theorem dilation_x (u : Lattice 3) : dilation u 0 = 5*u 0 := rfl
@[simp] theorem dilation_y (u : Lattice 3) : dilation u 1 = 3*u 1 := rfl
@[simp] theorem dilation_z (u : Lattice 3) : dilation u 2 = 3*u 2 := rfl

theorem dilation_injective : Function.Injective dilation := by
  intro u v h
  apply eq_coords
  · have := congrFun h 0; simp at this; omega
  · have := congrFun h 1; simp at this; omega
  · have := congrFun h 2; simp at this; omega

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

def box : Finset (Lattice 3) := brick 0 4 (-1) 1

theorem mem_box {x : Lattice 3} :
    x ∈ box ↔ (0 ≤ x 0 ∧ x 0 ≤ 4) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 1) :=
  mem_brick

def yMarker : Finset (Lattice 3) := {point 3 (-1) (-1), point 3 (-1) 0}
def zMarker : Finset (Lattice 3) := {point 1 (-1) (-1), point 1 0 (-1), point 2 (-1) (-1)}
def specialMarker (z : ℤ) : Finset (Lattice 3) := {point 4 (-1) z, point 4 0 z}

def shell (i : Fin 5) : Finset (Lattice 3) :=
  (![brick 1 3 (-1) 1 \ ({point 2 0 0} ∪ yMarker ∪ zMarker),
    yMarker, zMarker, specialMarker (-1), specialMarker 0] : Fin 5 → Finset (Lattice 3)) i

/-- The holes left after the first marker has filled its own cavity. -/
def residual (b : Bool) : Finset (Lattice 3) := yMarker ∪ zMarker ∪ shell (special b)

def active (b : Bool) (i : Fin 5) : Prop := i.val < 3 ∨ i = special b

instance (b : Bool) (i : Fin 5) : Decidable (active b i) := inferInstanceAs (Decidable (_ ∨ _))

def holes (b : Bool) : Finset (Lattice 3) :=
  (Finset.univ.filter (active b)).biUnion shell

theorem mem_holes {b : Bool} {x : Lattice 3} :
    x ∈ holes b ↔ ∃ i, active b i ∧ x ∈ shell i := by
  simp [holes]

theorem holes_eq (b : Bool) : holes b = shell 0 ∪ residual b := by cases b <;> decide

theorem shell_disjoint (i j : Fin 5) (h : i ≠ j) : Disjoint (shell i) (shell j) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

theorem shell_subset_box {i x} (h : x ∈ shell i) : x ∈ box :=
  (show ∀ i : Fin 5, shell i ⊆ box by decide) i h

theorem shell_bounds {i x} (h : x ∈ shell i) : 1 ≤ x 0 ∧ x 0 ≤ 4 :=
  (show ∀ i : Fin 5, ∀ x ∈ shell i, 1 ≤ x 0 ∧ x 0 ≤ 4 by decide) i x h

theorem first_bounds {x} (h : x ∈ shell 0) : x 0 ≤ 3 :=
  (show ∀ x ∈ shell 0, x 0 ≤ 3 by decide) x h

theorem residual_bounds {b x} (h : x ∈ residual b) :
    (1 ≤ x 0 ∧ x 0 ≤ 4) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 0) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 0) :=
  (show ∀ b, ∀ x ∈ residual b,
    (1 ≤ x 0 ∧ x 0 ≤ 4) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 0) ∧ (-1 ≤ x 2 ∧ x 2 ≤ 0) by decide) b x h

theorem mem_residual {i x} (ha : active b i) (hi : i ≠ 0) (hx : x ∈ shell i) :
    x ∈ residual b := by
  cases b <;> fin_cases i <;> first
    | exact (hi rfl).elim
    | exact ((by decide : ¬ active _ _) ha).elim
    | exact (show shell _ ⊆ residual _ by decide) hx

def body (b : Bool) : Finset (Lattice 3) := box \ holes b

def bumpStep (Q : ℕ) (i : Fin 5) : Lattice 3 :=
  if i = 0 then point 5 0 0 else if i = 1 then point 0 3 0
  else if i = 2 then point 0 0 3 else point 0 0 (3*Q)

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
    (hr : x 0 = 0) : x ∈ body b := by
  refine Finset.mem_sdiff.mpr ⟨h, ?_⟩
  intro hh
  obtain ⟨i,_,hi⟩ := mem_holes.mp hh
  have := shell_bounds hi
  omega

theorem origin_mem (Q : ℕ) (b : Bool) : 0 ∈ component Q b :=
  body_mem (outer_row (mem_box.mpr (by decide)) rfl)

private def HasNeighbor (F : Finset (Lattice 3)) (v : Lattice 3) : Prop :=
  ∃ w ∈ F, ∃ i : Fin 3, w = v + Pi.single i 1 ∨ v = w + Pi.single i 1

private instance (F : Finset (Lattice 3)) (v : Lattice 3) : Decidable (HasNeighbor F v) :=
  inferInstanceAs (Decidable (∃ w ∈ F, ∃ i : Fin 3, w = v + Pi.single i 1 ∨ v = w + Pi.single i 1))

theorem shell_neighbor {i v} (hv : v ∈ shell i) :
    ∃ w ∈ shell i, FaceAdjacent v w :=
  (show ∀ i : Fin 5, ∀ v ∈ shell i, HasNeighbor (shell i) v by decide) i v hv

theorem body_neighbor {b v} (hv : v ∈ body b) (hne : v ≠ point 2 0 0) :
    ∃ w ∈ body b, FaceAdjacent v w :=
  (show ∀ b, ∀ v ∈ body b, v ≠ point 2 0 0 → HasNeighbor (body b) v by decide) b v hv hne

end TranslationTiling.MSS.Rectangular
