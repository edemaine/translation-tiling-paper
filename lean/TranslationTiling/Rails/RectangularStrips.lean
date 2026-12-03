import TranslationTiling.Rails.CompactStrips
import TranslationTiling.MSS.RectangularShape

/-! Planar slots for the rectangular lift. Long displacements are joined by staircases. -/

namespace TranslationTiling.Rails.RectangularStrips

open Compiler.Effective
open MSS.Rectangular (point_x point_y point_z)
local notation "point" => MSS.Rectangular.point
open scoped Classical

noncomputable section

def interval (a b : ℤ) : List ℤ :=
  (List.range (b+1-a).toNat).map (fun (k : ℕ) => a+(k:ℤ))

private theorem mem_interval {a b x} : x ∈ interval a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨k,hk,rfl⟩; omega
  · intro h
    exact ⟨(x-a).toNat,by omega,by omega⟩

def rect (a b c d : ℤ) : Tile 3 :=
  (interval a b).flatMap fun x => (interval c d).map (fun y => point x y 0)

private theorem mem_rect {a b c d : ℤ} {v : Lattice 3} :
    v ∈ rect a b c d ↔ (a ≤ v 0 ∧ v 0 ≤ b) ∧ (c ≤ v 1 ∧ v 1 ≤ d) ∧ v 2 = 0 := by
  simp only [rect,List.mem_flatMap,List.mem_map,mem_interval]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨hx,hy,rfl⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨v 0,hx,v 1,hy,MSS.Rectangular.eq_coords rfl rfl hz.symm⟩

private theorem rect_length (a b c d : ℤ) :
    (rect a b c d).length = (b+1-a).toNat * (d+1-c).toNat := by
  simp [rect,interval,List.length_flatMap,Function.comp_def,List.sum_replicate]

def advance (s : ℕ) : ℤ := 4*(3-(s:ℤ))
def halfWidth (s : ℕ) : ℤ := if s=0 then 140 else 0

def patch (s : ℕ) (j : ℤ) : Tile 3 :=
  rect (24*j-1) (24*j+1) (advance s*j-halfWidth s) (advance s*j+halfWidth s)

def step (s : ℕ) (j : ℤ) : Tile 3 :=
  rect (24*j) (24*(j+1)) (advance s*j) (advance s*j) ++
  rect (24*(j+1)) (24*(j+1)) (min (advance s*j) (advance s*(j+1)))
    (max (advance s*j) (advance s*(j+1)))

def raw (H : ℕ → ℕ) : Tile 3 :=
  rect (-15) 15 (-6) 6 ++ (List.range 17).flatMap fun s =>
    ((List.range (2*H s+1)).flatMap fun (i : ℕ) => patch s ((i:ℤ)-H s)) ++
    ((List.range (2*H s)).flatMap fun (i : ℕ) => step s ((i:ℤ)-H s))

def slots (H : ℕ → ℕ) : Tile 3 := 0 :: (raw H).dedup.filter (· ≠ 0)

instance (H : ℕ → ℕ) : NeZero (slots H).length := ⟨by simp [slots]⟩

private theorem mem_slots {H} {v : Lattice 3} : v ∈ slots H ↔ v=0 ∨ v ∈ raw H := by
  simp only [slots,List.mem_cons,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
  tauto

theorem valid (H : ℕ → ℕ) : SlotAssembly.Valid (slots H) := by
  refine ⟨rfl,by unfold slots; exact List.mem_cons_self,?_,?_⟩
  · unfold slots
    exact List.nodup_cons.mpr ⟨by simp,(List.nodup_dedup _).filter _⟩
  · intro v hv
    rcases mem_slots.mp hv with rfl|hv
    · rfl
    unfold raw at hv
    simp only [List.mem_append,List.mem_flatMap] at hv
    rcases hv with hv|⟨s,_,⟨i,_,hv⟩|⟨i,_,hv⟩⟩
    · exact (mem_rect.mp hv).2.2
    · exact (mem_rect.mp hv).2.2
    · unfold step at hv
      rcases List.mem_append.mp hv with hv|hv <;> exact (mem_rect.mp hv).2.2

theorem local_mem (H : ℕ → ℕ) {x y : ℤ} (hx : x.natAbs ≤ 15) (hy : y.natAbs ≤ 6) :
    point x y 0 ∈ slots H := mem_slots.mpr (Or.inr (List.mem_append_left _
      (mem_rect.mpr (by change (-15 ≤ x ∧ x ≤ 15) ∧ (-6 ≤ y ∧ y ≤ 6) ∧ (0:ℤ)=0; omega))))

private theorem patch_mem {H : ℕ → ℕ} {s : ℕ} (hs : s<17) {j : ℤ}
    (hj : j.natAbs ≤ H s) {v : Lattice 3} (hv : v ∈ patch s j) : v ∈ slots H := by
  apply mem_slots.mpr
  refine Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,List.mem_range.mpr hs,List.mem_append_left _ (List.mem_flatMap.mpr ?_)⟩))
  refine ⟨(j+H s).toNat,List.mem_range.mpr (by omega),?_⟩
  rwa [show (((j+H s).toNat:ℕ):ℤ)-H s=j by omega]

private theorem step_mem {H : ℕ → ℕ} {s : ℕ} (hs : s<17) {i : ℕ}
    (hi : i<2*H s) {v : Lattice 3} (hv : v ∈ step s ((i:ℤ)-H s)) : v ∈ slots H := by
  apply mem_slots.mpr
  exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨s,List.mem_range.mpr hs,List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,hv⟩)⟩))

theorem long_mem (H : ℕ → ℕ) {s : ℕ} (hs : s<17) {j c d : ℤ} (hj : j.natAbs ≤ H s)
    (hc : c.natAbs ≤ 1) (hd : d.natAbs ≤ if s=0 then 140 else 0) :
    point (24*j+c) (advance s*j+d) 0 ∈ slots H := by
  apply patch_mem hs hj
  apply mem_rect.mpr
  simp only [point_x,point_y,point_z]
  have hh : halfWidth s = ((if s=0 then 140 else 0 : ℕ):ℤ) := by unfold halfWidth; split <;> simp_all
  have hx : -1 ≤ c ∧ c ≤ 1 := by omega
  have hy : -halfWidth s ≤ d ∧ d ≤ halfWidth s := by rw [hh]; omega
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,trivial⟩
  · exact Int.add_le_add_left hx.1 _
  · exact Int.add_le_add_left hx.2 _
  · simpa only [sub_eq_add_neg] using Int.add_le_add_left hy.1 (advance s*j)
  · exact Int.add_le_add_left hy.2 _

private theorem rect_path {a b c d : ℤ} {x y : Lattice 3}
    (hx : x ∈ rect a b c d) (hy : y ∈ rect a b c d) :
    FacePath (fun v => v ∈ rect a b c d) x y := by
  have ha {v : Lattice 3} : v ∈ rect a b c d ↔
      ∀ i, point a c 0 i ≤ v i ∧ v i ≤ point b d 0 i := by
    rw [mem_rect]
    constructor
    · rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i <;> simp_all
    · intro h
      have hz := h 2
      exact ⟨h 0,h 1,by simp at hz; omega⟩
  exact FacePath.box3 _ _ _ _ _ (ha.mp hx) (ha.mp hy) (fun _ => ha.mpr)

private def site (s : ℕ) (j : ℤ) := point (24*j) (advance s*j) 0

private theorem site_in_patch (s : ℕ) (j : ℤ) : site s j ∈ patch s j := by
  apply mem_rect.mpr
  have hh : 0 ≤ halfWidth s := by unfold halfWidth; split <;> decide
  simp only [site,point_x,point_y,point_z]
  refine ⟨by omega,⟨?_,?_⟩,trivial⟩
  · exact sub_le_self _ hh
  · exact le_add_of_nonneg_right hh

private theorem step_paths {H : ℕ → ℕ} {s i : ℕ} (hs : s<17) (hi : i<2*H s) :
    let j : ℤ := (i:ℤ)-H s
    FacePath (fun v => v ∈ slots H) (site s j) (site s (j+1)) ∧
      ∀ v ∈ step s j, FacePath (fun v => v ∈ slots H) v (site s j) := by
  dsimp only
  let j : ℤ := (i:ℤ)-H s
  let bend := point (24*(j+1)) (advance s*j) 0
  let X := rect (24*j) (24*(j+1)) (advance s*j) (advance s*j)
  let Y := rect (24*(j+1)) (24*(j+1)) (min (advance s*j) (advance s*(j+1)))
    (max (advance s*j) (advance s*(j+1)))
  have hsite : site s j ∈ X := mem_rect.mpr (by simp [site])
  have hb₁ : bend ∈ X := mem_rect.mpr (by simp [bend])
  have hb₂ : bend ∈ Y := mem_rect.mpr (by simp [bend])
  have hnext : site s (j+1) ∈ Y := mem_rect.mpr (by simp [site])
  have Xpath {u v} (hu : u ∈ X) (hv : v ∈ X) :
      FacePath (fun v => v ∈ slots H) u v :=
    FacePath.mono (rect_path hu hv) (fun _ hw => step_mem hs hi (List.mem_append_left Y hw))
  have Ypath {u v} (hu : u ∈ Y) (hv : v ∈ Y) :
      FacePath (fun v => v ∈ slots H) u v :=
    FacePath.mono (rect_path hu hv) (fun _ hw => step_mem hs hi (List.mem_append_right X hw))
  refine ⟨(Xpath hsite hb₁).trans (Ypath hb₂ hnext),?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hx|hy
  · exact Xpath hx hsite
  · exact (Ypath hy hb₂).trans (Xpath hb₁ hsite)

private theorem site_path {H : ℕ → ℕ} {s : ℕ} (hs : s<17) (i : ℕ) (hi : i≤2*H s) :
    FacePath (fun v => v ∈ slots H) (site s ((i:ℤ)-H s)) 0 := by
  have chain (k : ℕ) (hk : k≤2*H s) :
      FacePath (fun v => v ∈ slots H) (site s (-(H s:ℤ))) (site s ((k:ℤ)-H s)) := by
    induction k with
    | zero => simp only [Nat.cast_zero,zero_sub]; exact Relation.ReflTransGen.refl
    | succ k ih =>
      have hh := (step_paths (H := H) hs (i := k) (by omega)).1
      have hs' : (k:ℤ)-H s+1 = ((k+1:ℕ):ℤ)-H s := by omega
      rw [hs'] at hh
      exact (ih (by omega)).trans hh
  have hzero := chain (H s) (by omega)
  have hident : site s ((H s:ℤ)-H s) = 0 := by apply MSS.Rectangular.eq_coords <;> simp [site]
  rw [hident] at hzero
  exact (chain i hi).reverse.trans hzero

theorem path (H : ℕ → ℕ) (v : Lattice 3) (hv : v ∈ slots H) :
    FacePath (fun v => v ∈ slots H) v 0 := by
  rcases mem_slots.mp hv with rfl|hv
  · exact Relation.ReflTransGen.refl
  unfold raw at hv
  simp only [List.mem_append,List.mem_flatMap] at hv
  rcases hv with hv|⟨s,hs,⟨i,hi,hv⟩|⟨i,hi,hv⟩⟩
  · exact FacePath.mono (rect_path hv (mem_rect.mpr (by decide)))
      (fun _ hh => mem_slots.mpr (Or.inr (List.mem_append_left _ hh)))
  · have hs := List.mem_range.mp hs
    have hi := List.mem_range.mp hi
    let j : ℤ := (i:ℤ)-H s
    have hj : j.natAbs ≤ H s := by unfold j; omega
    exact (FacePath.mono (rect_path hv (site_in_patch s j)) (fun _ hh => patch_mem hs hj hh)).trans
      (site_path hs i (by omega))
  · have hs := List.mem_range.mp hs
    have hi := List.mem_range.mp hi
    exact ((step_paths hs hi).2 v hv).trans (site_path hs i (by omega))

def countCap (H : ℕ → ℕ) : ℕ :=
  1+31*13+((List.range 17).map fun s =>
    (2*H s+1)*3*(if s=0 then 281 else 1)+2*H s*(26+4*((3:ℤ)-s).natAbs)).sum

theorem length_le (H : ℕ → ℕ) : (slots H).length ≤ countCap H := by
  have hp (s : ℕ) (j : ℤ) : (patch s j).length = 3*(if s=0 then 281 else 1) := by
    unfold patch
    rw [rect_length]
    have he : ((24*j+1)+1-(24*j-1)).toNat = 3 := by omega
    rw [he]
    by_cases hz : s=0
    · rw [if_pos hz]
      have hh : halfWidth s = 140 := by simp [halfWidth,hz]
      rw [hh]
      have he' : (advance s*j+140+1-(advance s*j-140)).toNat = 281 := by omega
      rw [he']
    · rw [if_neg hz]
      have hh : halfWidth s = 0 := by simp [halfWidth,hz]
      rw [hh]
      simp
  have ht (s : ℕ) (j : ℤ) : (step s j).length = 26+4*((3:ℤ)-s).natAbs := by
    unfold step
    rw [List.length_append,rect_length,rect_length]
    have h₁ : (24*(j+1)+1-24*j).toNat = 25 := by omega
    have h₂ : (advance s*j+1-advance s*j).toNat = 1 := by omega
    have h₃ : (24*(j+1)+1-24*(j+1)).toNat = 1 := by omega
    rw [h₁,h₂,h₃]
    have hd : advance s*(j+1)-advance s*j = advance s := by ring
    have ha : (advance s).natAbs = 4*((3:ℤ)-s).natAbs := Int.natAbs_mul .. 
    have he : (max (advance s*j) (advance s*(j+1))+1-
        min (advance s*j) (advance s*(j+1))).toNat = (advance s).natAbs+1 := by omega
    rw [he,ha]
    omega
  have hraw : (raw H).length+1 = countCap H := by
    unfold raw countCap
    rw [List.length_append,rect_length,List.length_flatMap]
    simp only [List.length_append,List.length_flatMap,hp,ht,List.map_const',List.sum_replicate,
      List.length_range, Nat.nsmul_eq_mul, Nat.mul_assoc, Int.reduceAdd, Int.reduceSub,
      Int.reduceNeg, Int.reduceToNat]
    omega
  rw [← hraw]
  rw [slots,List.length_cons]
  apply Nat.add_le_add_right
  apply (List.length_filter_le ..).trans
  rw [← List.card_toFinset]
  exact List.toFinset_card_le _

theorem countCap_le (H : ℕ → ℕ) : countCap H ≤ Strips.shearCountCap 35 H := by
  let new (s : ℕ) := (2*H s+1)*3*(if s=0 then 281 else 1)+2*H s*(26+4*((3:ℤ)-s).natAbs)
  let old (s : ℕ) :=
    (402*H s+931)*((Strips.shearSlope s).natAbs+1)+
      7*((402*H s+1131)/201)*(2*Strips.shearWidth 35 s+1)
  have hone (s : ℕ) : new s ≤ old s := by
    have hwidth : (if s=0 then 281 else 1) ≤ 2*Strips.shearWidth 35 s+1 := by
      by_cases h : s=0
      · subst s; decide
      · simp [h]
    have hcols : (2*H s+1)*3 ≤ 7*((402*H s+1131)/201) := by omega
    have hpatch := Nat.mul_le_mul hcols hwidth
    have he : ((3:ℤ)-s).natAbs = (Strips.shearSlope s).natAbs := by
      rw [Strips.shearSlope,← neg_sub,Int.natAbs_neg]
    have hstep : 2*H s*(26+4*((3:ℤ)-s).natAbs) ≤
        (402*H s+931)*((Strips.shearSlope s).natAbs+1) := by
      rw [he]
      have hh : 26+4*(Strips.shearSlope s).natAbs ≤ 201*((Strips.shearSlope s).natAbs+1) := by omega
      calc
        _ ≤ (2*H s)*(201*((Strips.shearSlope s).natAbs+1)) := Nat.mul_le_mul_left _ hh
        _ = (402*H s)*((Strips.shearSlope s).natAbs+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    unfold new old
    omega
  have hsum (l : List ℕ) : (l.map new).sum ≤ (l.map old).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => exact Nat.add_le_add (hone i) ih
  have hold : (List.range 17).map old = (List.range 17).map (fun s =>
      (2*Strips.radius (H s)+1)*((Strips.shearSlope s).natAbs+1)+
        7*((2*Strips.radius (H s)+1+200)/201)*(2*Strips.shearWidth 35 s+1)) := by
    apply List.map_congr_left
    intro s _
    unfold old Strips.radius
    rw [show 2*(201*H s+465)+1 = 402*H s+931 by omega,
      show 402*H s+931+200 = 402*H s+1131 by omega]
  have ht : Strips.shearCountCap 35 H = 931*(2*(400+35)+1)+((List.range 17).map old).sum+1 := by
    unfold Strips.shearCountCap
    rw [hold]
    rfl
  rw [ht]
  change 1+31*13+((List.range 17).map new).sum ≤ _
  have := hsum (List.range 17)
  omega

end

end TranslationTiling.Rails.RectangularStrips
