import TranslationTiling.MSS.RectangularShape
import TranslationTiling.MSS.ComponentIsolation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! The first marker forces horizontal rows, which fill every transverse position. -/

namespace TranslationTiling.MSS.Rectangular

open scoped Classical

structure Cover (Q : ℕ) (C : Bool → Set (Lattice 3)) : Prop where
  covers : ∀ p, ∃ b c v, c ∈ C b ∧ v ∈ component Q b ∧ c + v = p
  unique : ∀ {b a c d v w}, c ∈ C b → d ∈ C a →
    v ∈ component Q b → w ∈ component Q a → c + v = d + w → c = d ∧ b = a

abbrev centers (C : Bool → Set (Lattice 3)) := {c | ∃ b, c ∈ C b}

theorem first_neighbors {Q b} {v : Lattice 3} (h : FaceAdjacent (point 26 0 0) v) :
    v ∈ component Q b := by
  obtain ⟨i, h | h⟩ := h <;> first | rw [h] | rw [eq_sub_of_add_eq h.symm]
  all_goals fin_cases i
  all_goals
    have ha : active b 0 := Or.inl (by decide)
  · convert bump_mem (Q := Q) ha (mem_shell.mpr (by decide) : point 3 0 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (mem_shell.mpr (by decide) : point 2 1 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (mem_shell.mpr (by decide) : point 2 0 1 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (mem_shell.mpr (by decide) : point 1 0 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (mem_shell.mpr (by decide) : point 2 (-1) 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (mem_shell.mpr (by decide) : point 2 0 (-1) ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]

theorem first_midpoint_absent {Q b} (_hQ : 0 < Q) : point 26 0 0 ∉ component Q b := by
  intro h
  rcases mem_component.mp h with h | ⟨i, _, t, ht, he⟩
  · have := (mem_box.mp (Finset.mem_sdiff.mp h).1).1.2
    simp at this
  · have hx := congrFun he 0
    have hy := congrFun he 1
    have hz := congrFun he 2
    have hc := mem_shell.mp ht
    fin_cases i <;> norm_num [bumpStep, lo, hi] at hx hy hz hc <;> omega

private theorem body_isolated {b : Bool} {v : Lattice 3} (hv : v ∈ body b)
    (h : ∀ w ∈ body b, ¬ FaceAdjacent v w) : v = point 2 0 0 := by
  have hb := Finset.mem_sdiff.mp hv
  have hvb := mem_box.mp hb.1
  have blocked (w : Lattice 3) (hw : w ∈ box) (ha : FaceAdjacent v w) : w ∈ holes b := by
    by_contra hn
    exact h w (Finset.mem_sdiff.mpr ⟨hw,hn⟩) ha
  have htop : v 1 ≠ 2 := by
    intro hy
    let dx : ℤ := if v 0 = 23 then -1 else 1
    let w := point (v 0+dx) (v 1) (v 2)
    have hw : w ∈ box := by
      apply mem_box.mpr
      simp only [w,point_x,point_y,point_z]
      unfold dx; split <;> omega
    have ha : FaceAdjacent v w := by
      refine ⟨0,?_⟩
      unfold w dx
      split
      · right; apply eq_coords <;> simp
      · left; apply eq_coords <;> simp
    have hhh := holes_bounds (blocked w hw ha)
    simp [w,hy] at hhh
  let w := point (v 0) (v 1+1) (v 2)
  have hw : w ∈ box := mem_box.mpr (by simp only [w,point_x,point_y,point_z]; omega)
  have ha : FaceAdjacent v w := ⟨1,Or.inl (by apply eq_coords <;> simp [w])⟩
  obtain ⟨i,hi,hs⟩ := mem_holes.mp (blocked w hw ha)
  have hpos := (mem_shell.mp hs).1
  have hneg : v 1 ≠ -1 := by
    intro he
    apply hb.2
    refine mem_holes.mpr ⟨i,hi,mem_shell.mpr ⟨?_, Or.inr (Or.inr (Or.inl he))⟩⟩
    simp only [w,point_x,point_y,point_z] at hpos
    omega
  have hy : v 1 = 0 := by simp only [w,point_y] at hpos; omega
  have hins : lo i < v 0 ∧ v 0 < Rectangular.hi i ∧ v 2 = 0 := by
    by_contra hn
    apply hb.2
    refine mem_holes.mpr ⟨i,hi,mem_shell.mpr ?_⟩
    simp only [w,point_x,point_y,point_z] at hpos
    omega
  have he : i = 0 := by
    by_contra hn
    have hlen : lo i + 3 ≤ Rectangular.hi i := by
      fin_cases i <;> first | exact (hn rfl).elim | decide
    let dx : ℤ := if v 0 = lo i+1 then 1 else -1
    let p := point (v 0+dx) 0 0
    have hp : lo i < p 0 ∧ p 0 < Rectangular.hi i := by
      simp only [p,point_x]
      unfold dx; split <;> omega
    have hz : v 2 = 0 := hins.2.2
    have hadj : FaceAdjacent v p := by
      refine ⟨0,?_⟩
      unfold p dx
      split
      · left; apply eq_coords <;> simp [hy,hz]
      · right; apply eq_coords <;> simp [hy,hz]
    have hbox : p ∈ box := by
      have := shell_bounds i
      apply mem_box.mpr
      change (0 ≤ p 0 ∧ p 0 ≤ 23) ∧ (-1 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 2) ∧ (-1 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 2)
      omega
    obtain ⟨j,hj,hm⟩ := mem_holes.mp (blocked p hbox hadj)
    have hmb := mem_shell.mp hm
    have hij : i = j := by
      by_contra hd
      have := shell_separated hi hj hd
      omega
    subst j
    have hp₁ : p 1 = 0 := rfl
    have hp₂ : p 2 = 0 := rfl
    rw [hp₁,hp₂] at hmb
    omega
  subst i
  have hx : v 0 = 2 := by change 1 < v 0 ∧ v 0 < 3 ∧ v 2 = 0 at hins; omega
  exact eq_coords hx hy hins.2.2

theorem component_isolated {Q b} {v : Lattice 3} (hv : v ∈ component Q b)
    (h : ∀ w ∈ component Q b, ¬ FaceAdjacent v w) : v = point 2 0 0 := by
  rcases mem_component.mp hv with hb | ⟨i, hi, t, ht, rfl⟩
  · exact body_isolated hb (fun w hw => h w (body_mem hw))
  · let u := if t 1 = 1 then point (lo i) (-1) (-1) else point (lo i) 1 1
    have hu : u ∈ shell i := by
      have := shell_bounds i
      apply mem_shell.mpr
      unfold u; split <;> simp <;> omega
    have hne : t ≠ u := by
      intro he
      have hy := congrFun he 1
      unfold u at hy; split at hy <;> simp_all
    rcases (shell_path i ht hu).cases_head with he | ⟨r, hr, _⟩
    · exact (hne he).elim
    · exact (h _ (bump_mem hi hr.2.1) (adjacent_add _ hr.2.2)).elim

theorem forward_x {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c + point 24 0 0 ∈ centers C := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨a,d,v,hd,hv,hpos⟩ := h.covers (c + point 26 0 0)
  have hv0 : v = point 2 0 0 := by
    apply component_isolated hv
    intro w hw hadj
    let u := d + w - c
    have he : -c + (d + v) = point 26 0 0 := by rw [hpos]; abel
    have he' : -c + (d + w) = u := by unfold u; abel
    have ha := adjacent_add (-c) (adjacent_add d hadj)
    rw [he,he'] at ha
    have hm := first_neighbors (Q := Q) (b := b) ha
    have heq : c + u = d + w := by unfold u; abel
    obtain ⟨rfl,rfl⟩ := h.unique hb hd hm hw heq
    have hv' : v = point 26 0 0 := add_left_cancel hpos
    exact first_midpoint_absent hQ (hv' ▸ hv)
  have he : d = c + point 24 0 0 := by
    rw [hv0] at hpos
    apply eq_coords <;> [have := congrFun hpos 0; have := congrFun hpos 1;
      have := congrFun hpos 2] <;> simp_all <;> omega
  exact ⟨a, he ▸ hd⟩

theorem forward_ray {C : Bool → Set (Lattice 3)} {v : Lattice 3}
    (step : ∀ c ∈ centers C, c + v ∈ centers C) {c} (hc : c ∈ centers C) (k : ℕ) :
    c + (k : ℤ) • v ∈ centers C := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    convert step _ ih using 1
    rw [Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]

def transverse (c : Lattice 3) (y z : ℤ) : Prop :=
  (-1 ≤ y-c 1 ∧ y-c 1 ≤ 2) ∧ (-1 ≤ z-c 2 ∧ z-c 2 ≤ 2)

/-- The upper boundary row of the lower rectangle runs uninterrupted along its x ray. -/
theorem near_packing {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c d : Lattice 3} (hc : c ∈ centers C) (hd : d ∈ centers C)
    (hy : c 1 - d 1 ≤ 3) (hy' : d 1 - c 1 ≤ 3)
    (hz : c 2 - d 2 ≤ 3) (hz' : d 2 - c 2 ≤ 3) :
    c 1 = d 1 ∧ c 2 = d 2 ∧ 24 ∣ c 0 - d 0 := by
  have run {c d : Lattice 3} (hc : c ∈ centers C) (hd : d ∈ centers C)
      (hy : c 1 ≤ d 1) (hdy : d 1 - c 1 ≤ 3)
      (hz : c 2 - d 2 ≤ 3) (hz' : d 2 - c 2 ≤ 3) :
      c 1 = d 1 ∧ c 2 = d 2 ∧ 24 ∣ c 0 - d 0 := by
    let y := c 1 + 2
    let z := max (c 2 - 1) (d 2 - 1)
    let n := (c 0 - d 0).toNat
    let m := ((d 0 + 24*n - c 0) / 24).toNat
    let c' := c + (m : ℤ) • point 24 0 0
    let d' := d + (n : ℤ) • point 24 0 0
    obtain ⟨b,hb⟩ := forward_ray (fun _ => forward_x h hQ) hc m
    obtain ⟨a,ha⟩ := forward_ray (fun _ => forward_x h hQ) hd n
    let v := point (d' 0-c' 0) (y-c 1) (z-c 2)
    let w := point 0 (y-d 1) (z-d 2)
    have hdiff : 0 ≤ d' 0-c' 0 ∧ d' 0-c' 0 ≤ 23 := by
      change 0 ≤ d 0 + (n:ℤ)*24 - (c 0 + (m:ℤ)*24) ∧
        d 0 + (n:ℤ)*24 - (c 0 + (m:ℤ)*24) ≤ 23
      dsimp [m,n]
      omega
    have hv : v ∈ component Q b := by
      apply body_mem
      apply outer_row _ (Or.inr (by simp [v,y]))
      apply mem_box.mpr
      simp only [v,point_x,point_y,point_z,y,z]
      omega
    have hw : w ∈ component Q a := by
      apply body_mem
      apply outer_row _ (Or.inl rfl)
      apply mem_box.mpr
      simp only [w,point_x,point_y,point_z,y,z]
      omega
    have hh : c' = d' := (h.unique hb ha hv hw (by
      apply eq_coords <;> simp [c',d',v,w] <;> omega)).1
    refine ⟨?_,?_, ⟨(n:ℤ)-m,?_⟩⟩
    · simpa [c',d'] using congrFun hh 1
    · simpa [c',d'] using congrFun hh 2
    · have hx := congrFun hh 0
      change c 0 + (m:ℤ)*24 = d 0 + (n:ℤ)*24 at hx
      omega
  by_cases hy0 : c 1 ≤ d 1
  · exact run hc hd hy0 hy' hz hz'
  · obtain ⟨h₁,h₂,h₃⟩ := run hd hc (by omega) hy hz' hz
    exact ⟨h₁.symm,h₂.symm,by rwa [← neg_sub, dvd_neg]⟩

end TranslationTiling.MSS.Rectangular
