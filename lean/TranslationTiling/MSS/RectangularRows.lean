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

theorem first_neighbors {Q b} {v : Lattice 3} (h : FaceAdjacent (point 7 0 0) v) :
    v ∈ component Q b := by
  obtain ⟨i, h | h⟩ := h <;> first | rw [h] | rw [eq_sub_of_add_eq h.symm]
  all_goals fin_cases i
  all_goals
    have ha : active b 0 := Or.inl (by decide)
  · convert bump_mem (Q := Q) ha (by decide : point 3 0 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (by decide : point 2 1 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (by decide : point 2 0 1 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (by decide : point 1 0 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (by decide : point 2 (-1) 0 ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]
  · convert bump_mem (Q := Q) ha (by decide : point 2 0 (-1) ∈ shell 0) using 1 <;> apply eq_coords <;> norm_num [bumpStep, Pi.single_apply]

theorem first_midpoint_absent {Q b} (_hQ : 0 < Q) : point 7 0 0 ∉ component Q b := by
  intro h
  rcases mem_component.mp h with h | ⟨i, _, t, ht, he⟩
  · have := (mem_box.mp (Finset.mem_sdiff.mp h).1).1.2
    simp at this
  · have hx := congrFun he 0
    have hc := shell_bounds ht
    fin_cases i <;> norm_num [bumpStep] at hx hc
    · have hn : t = point 2 0 0 := by
        have hy := congrFun he 1
        have hz := congrFun he 2
        norm_num [bumpStep] at hy hz
        apply eq_coords <;> simp <;> omega
      exact (by decide : point 2 0 0 ∉ shell 0) (hn ▸ ht)
    all_goals omega

theorem component_isolated {Q b} {v : Lattice 3} (hv : v ∈ component Q b)
    (h : ∀ w ∈ component Q b, ¬ FaceAdjacent v w) : v = point 2 0 0 := by
  rcases mem_component.mp hv with hb | ⟨i, hi, t, ht, rfl⟩
  · by_contra hn
    obtain ⟨w,hw,he⟩ := body_neighbor hb hn
    exact h _ (body_mem hw) he
  · obtain ⟨w,hw,he⟩ := shell_neighbor ht
    exact (h _ (bump_mem hi hw) (adjacent_add _ he)).elim

theorem forward_x {Q C} (h : Cover Q C) (hQ : 0 < Q) {c} (hc : c ∈ centers C) :
    c + point 5 0 0 ∈ centers C := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨a,d,v,hd,hv,hpos⟩ := h.covers (c + point 7 0 0)
  have hv0 : v = point 2 0 0 := by
    apply component_isolated hv
    intro w hw hadj
    let u := d + w - c
    have he : -c + (d + v) = point 7 0 0 := by rw [hpos]; abel
    have he' : -c + (d + w) = u := by unfold u; abel
    have ha := adjacent_add (-c) (adjacent_add d hadj)
    rw [he,he'] at ha
    have hm := first_neighbors (Q := Q) (b := b) ha
    have heq : c + u = d + w := by unfold u; abel
    obtain ⟨rfl,rfl⟩ := h.unique hb hd hm hw heq
    have hv' : v = point 7 0 0 := add_left_cancel hpos
    exact first_midpoint_absent hQ (hv' ▸ hv)
  have he : d = c + point 5 0 0 := by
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
  (-1 ≤ y-c 1 ∧ y-c 1 ≤ 1) ∧ (-1 ≤ z-c 2 ∧ z-c 2 ≤ 1)

/-- The upper boundary row of the lower rectangle runs uninterrupted along its x ray. -/
theorem near_packing {Q C} (h : Cover Q C) (hQ : 0 < Q)
    {c d : Lattice 3} (hc : c ∈ centers C) (hd : d ∈ centers C)
    (hy : c 1 - d 1 ≤ 2) (hy' : d 1 - c 1 ≤ 2)
    (hz : c 2 - d 2 ≤ 2) (hz' : d 2 - c 2 ≤ 2) :
    c 1 = d 1 ∧ c 2 = d 2 ∧ 5 ∣ c 0 - d 0 := by
  have run {c d : Lattice 3} (hc : c ∈ centers C) (hd : d ∈ centers C)
      (hy : c 1 ≤ d 1) (hdy : d 1 - c 1 ≤ 2)
      (hz : c 2 - d 2 ≤ 2) (hz' : d 2 - c 2 ≤ 2) :
      c 1 = d 1 ∧ c 2 = d 2 ∧ 5 ∣ c 0 - d 0 := by
    let y := c 1 + 1
    let z := max (c 2 - 1) (d 2 - 1)
    let n := (c 0 - d 0).toNat + 1
    let m := ((d 0 + 5*n - c 0) / 5).toNat
    let c' := c + (m : ℤ) • point 5 0 0
    let d' := d + (n : ℤ) • point 5 0 0
    obtain ⟨b,hb⟩ := forward_ray (fun _ => forward_x h hQ) hc m
    obtain ⟨a,ha⟩ := forward_ray (fun _ => forward_x h hQ) hd n
    let v := point (d' 0-c' 0) (y-c 1) (z-c 2)
    let w := point 0 (y-d 1) (z-d 2)
    have hdiff : 0 ≤ d' 0-c' 0 ∧ d' 0-c' 0 ≤ 4 := by
      change 0 ≤ d 0 + (n:ℤ)*5 - (c 0 + (m:ℤ)*5) ∧
        d 0 + (n:ℤ)*5 - (c 0 + (m:ℤ)*5) ≤ 4
      dsimp [m,n]
      omega
    have hvbox : v ∈ box := by
      apply mem_box.mpr
      simp only [v,point_x,point_y,point_z,y,z]
      omega
    have hvtop : v 1 = 1 := by simp [v,y]
    have hclass : v ∈ shell 0 ∨ v ∈ body b := by
      by_cases hh : v ∈ shell 0
      · exact Or.inl hh
      · refine Or.inr (Finset.mem_sdiff.mpr ⟨hvbox,?_⟩)
        rw [holes_eq,Finset.mem_union]
        rintro (hn | hn)
        · exact hh hn
        · have := (residual_bounds hn).2.1.2
          omega
    have hw : w ∈ component Q a := by
      apply body_mem
      apply outer_row _ rfl
      apply mem_box.mpr
      simp only [w,point_x,point_y,point_z,y,z]
      omega
    have equal_point : c' + v = d' + w := by
      apply eq_coords <;> simp [c',d',v,w] <;> omega
    have finish {k : ℕ} (he : c + (k:ℤ) • point 5 0 0 = d') :
        c 1 = d 1 ∧ c 2 = d 2 ∧ 5 ∣ c 0 - d 0 := by
      refine ⟨?_,?_, ⟨(n:ℤ)-k,?_⟩⟩
      · simpa [d'] using congrFun he 1
      · simpa [d'] using congrFun he 2
      · have hx := congrFun he 0
        change c 0 + (k:ℤ)*5 = d 0 + (n:ℤ)*5 at hx
        omega
    rcases hclass with ht | ht
    · let e := c + ((m-1:ℕ):ℤ) • point 5 0 0
      have hm : 1 ≤ m := by dsimp [m,n]; omega
      have hes : e + point 5 0 0 = c' := by
        apply eq_coords <;> simp [e,c'] <;> omega
      obtain ⟨a',ha'⟩ := forward_ray (fun _ => forward_x h hQ) hc (m-1)
      have hcollision : e + (bumpStep Q 0 + v) = d' + w := by
        rw [show bumpStep Q 0 = point 5 0 0 from rfl,← add_assoc,hes,equal_point]
      exact finish (h.unique ha' ha (bump_mem (Or.inl (by decide)) ht) hw hcollision).1
    · exact finish (h.unique hb ha (body_mem ht) hw equal_point).1
  by_cases hy0 : c 1 ≤ d 1
  · exact run hc hd hy0 hy' hz hz'
  · obtain ⟨h₁,h₂,h₃⟩ := run hd hc (by omega) hy hz' hz
    exact ⟨h₁.symm,h₂.symm,by rwa [← neg_sub, dvd_neg]⟩

end TranslationTiling.MSS.Rectangular
