import TranslationTiling.Compiler.RectangularEffective
import TranslationTiling.FiniteCompiler.ShearedCyclicTile
import TranslationTiling.Rails.RectangularStrips

/-! The short planar and vertical jumps suffice to connect the rectangular lift. -/

namespace TranslationTiling.Compiler.RectangularLattice

open MSS.Rectangular Rails.RectangularStrips FiniteCompiler.Effective
open scoped Classical
local notation "point" => MSS.Rectangular.point

noncomputable section

def height (U : ℕ) : ℕ := 3*U+401

private def level (b : Bool) : ℕ := if b then 1 else 0

private def repOffset (b k : Bool) : ℤ :=
  if k then if b then 0 else -1 else 1

private theorem repOffset_bounds (b k : Bool) : -1 ≤ repOffset b k ∧ repOffset b k ≤ 1 := by
  cases b <;> cases k <;> decide

private def representative (Q : ℕ) (b k : Bool) : Lattice 3 :=
  point 4 (-1) (3*((level k:ℤ)*Q)+repOffset b k)

private theorem level_le (b : Bool) : level b ≤ 1 := by cases b <;> decide

private theorem rep_mem (Q : ℕ) (b k : Bool) : representative Q b k ∈ component Q b := by
  cases k
  · apply body_mem
    simpa [representative,level,repOffset] using
      (show point 4 (-1) 1 ∈ body b by cases b <;> decide)
  · have h : point 4 (-1) (repOffset b true) ∈ shell (special b) := by cases b <;> decide
    convert bump_mem (Or.inr rfl : active b (special b)) h using 1
    rw [special_step]
    apply eq_coords <;> simp [representative,level]

private theorem rep_near {Q b v} (hv : v ∈ component Q b) :
    ∃ k, (v 0-representative Q b k 0).natAbs ≤ 15 ∧
      (v 1-representative Q b k 1).natAbs ≤ 6 ∧
      (v 2-representative Q b k 2).natAbs ≤ 6 := by
  rcases mem_component.mp hv with hv | ⟨i,ha,r,hr,rfl⟩
  · have hb := mem_box.mp (Finset.mem_sdiff.mp hv).1
    exact ⟨false, by simp [representative,level,repOffset]; omega⟩
  · have h := mem_box.mp (shell_subset_box hr)
    fin_cases i
    · refine ⟨false,?_⟩
      norm_num [representative,level,repOffset,bumpStep] at h ⊢
      omega
    · refine ⟨false,?_⟩
      norm_num [representative,level,repOffset,bumpStep] at h ⊢
      omega
    · refine ⟨false,?_⟩
      norm_num [representative,level,repOffset,bumpStep] at h ⊢
      omega
    · refine ⟨true,?_⟩
      have hh := repOffset_bounds b true
      norm_num [representative,level,bumpStep] at h ⊢
      omega
    · refine ⟨true,?_⟩
      have hh := repOffset_bounds b true
      norm_num [representative,level,bumpStep] at h ⊢
      omega

private theorem short_hop (H : ℕ → ℕ) {B : ℕ} (u v : Lattice 3)
    (hx : (u 0-v 0).natAbs≤15) (hy : (u 1-v 1).natAbs≤6) (hz : (v 2-u 2).natAbs≤B) :
    Rails.SlotAssembly.Hop (slots H) B u v := by
  refine ⟨hz,local_mem H hx hy,local_mem H ?_ ?_⟩
  · rwa [← neg_sub,Int.natAbs_neg]
  · rwa [← neg_sub,Int.natAbs_neg]

private theorem long_hop (H : ℕ → ℕ) {B s : ℕ} {j d : ℤ} {u v : Lattice 3}
    (hs : s<17) (hj : j.natAbs≤H s)
    (hd : d.natAbs≤ if s=0 then 105 else 0)
    (hx : u 0-v 0=5*j) (hy : u 1-v 1=advance s*j+d) (hz : (v 2-u 2).natAbs≤B) :
    Rails.SlotAssembly.Hop (slots H) B u v := by
  refine ⟨hz,?_,?_⟩
  · rw [hx,hy]; exact long_mem H hs hj hd
  · have hx' : v 0-u 0=5*(-j) := by omega
    have hy' : v 1-u 1=advance s*(-j)+(-d) := by rw [mul_neg]; omega
    rw [hx',hy']
    exact long_mem H hs (by simpa) (by simpa)

private theorem rep_coords {d : CyclicTileData} (hQ : 0<d.1) {u : Lattice 3}
    (hu : u ∈ latticeRepresentatives d.1 d.2) :
    ∃ f ∈ d.2, u 0=f.1.1-(d.2.headD ((0,0),0)).1.1 ∧
      u 1=f.1.2-(d.2.headD ((0,0),0)).1.2 ∧ 0≤u 2 ∧ u 2<(d.1:ℤ) := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
  refine ⟨f,hf,rfl,rfl,?_⟩
  change 0≤((f.2:ℤ)-(d.2.headD ((0,0),0)).2)%(d.1:ℤ) ∧
    ((f.2:ℤ)-(d.2.headD ((0,0),0)).2)%(d.1:ℤ)<(d.1:ℤ)
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

private theorem center_point_mem {d : CyclicTileData} {u : Lattice 3}
    (hu : u ∈ latticeRepresentatives d.1 d.2) (b : Bool) :
    dilation u+representative d.1 (decide (u=0)) b ∈ integerTile d :=
  integer_mem.mpr ⟨u,hu,_,rep_mem _ _ _,rfl⟩

private theorem samples_hop_connected (d : CyclicTileData) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (a : Fin (2*d.1) → ℕ) (ha : ∀ k, a k<2*d.1)
    (hsample : ∀ k, point (-(d.2.headD ((0,0),0)).1.1)
      (-(d.2.headD ((0,0),0)).1.2) (a k%d.1:ℕ) ∈ latticeRepresentatives d.1 d.2)
    (hstep : ∀ k l, l.val=k.val+1 → ((a l:ℤ)-a k).natAbs≤U)
    (hnear : ∀ k, ((a k:ℤ)-k.val).natAbs≤U)
    (hsup : ∀ f∈d.2, StripLift.OrientedSupport 35 H Rails.Strips.shearSlope f.1) :
    ∀ u∈integerTile d, ∀ v∈integerTile d, Relation.ReflTransGen
      (fun u v => u∈integerTile d ∧ v∈integerTile d ∧
        Rails.SlotAssembly.Hop (slots H) (height U) u v) u v := by
  let E := integerTile d
  let Rel (u v : Lattice 3) := u ∈ E ∧ v ∈ E ∧ Rails.SlotAssembly.Hop (slots H) (height U) u v
  let src (k : Fin (2*d.1)) := point (-(d.2.headD ((0,0),0)).1.1)
    (-(d.2.headD ((0,0),0)).1.2) (a k%d.1:ℕ)
  let kind (k : Fin (2*d.1)) : Bool := decide (d.1≤a k)
  let anchor (k : Fin (2*d.1)) := dilation (src k)+representative d.1 (decide (src k=0)) (kind k)
  have anchor_mem (k) : anchor k ∈ E := center_point_mem (hsample k) (kind k)
  have anchor_height (k) : anchor k 2 = 3*(a k:ℤ) + repOffset (decide (src k=0)) (kind k) := by
    have hk := ha k
    let off := repOffset (decide (src k=0)) (kind k)
    change 3*((a k%d.1:ℕ):ℤ)+(3*((level (kind k):ℤ)*d.1)+off)=3*(a k:ℤ)+off
    unfold kind level
    by_cases ht : d.1≤a k
    · simp only [ht,decide_true,ite_true,Nat.cast_one,one_mul]
      have hdiv : a k/d.1 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm := Nat.mod_add_div (a k) d.1
      rw [hdiv,mul_one] at hm
      omega
    · simp [ht,Nat.mod_eq_of_lt (by omega : a k<d.1)]
  have anchor_step (k l) (hkl : l.val=k.val+1) : Rel (anchor k) (anchor l) := by
    refine ⟨anchor_mem k,anchor_mem l,short_hop H _ _ ?_ ?_ ?_⟩
    · simp only [anchor,src,representative,Pi.add_apply,dilation_x,point_x]
      omega
    · simp [anchor,src,representative]
    · rw [anchor_height,anchor_height]
      have := hstep k l hkl
      have := repOffset_bounds (decide (src k=0)) (kind k)
      have := repOffset_bounds (decide (src l=0)) (kind l)
      unfold height
      omega
  have attach {v} (hv : v∈E) : ∃ k, Relation.ReflTransGen Rel v (anchor k) := by
    obtain ⟨u,hu,w,hw,rfl⟩ := integer_mem.mp hv
    obtain ⟨f,hf,hx,hy,hz,hzu⟩ := rep_coords hQ hu
    obtain ⟨b,hpx,hpy,hpz⟩ := rep_near hw
    let p := dilation u+representative d.1 (decide (u=0)) b
    have hp := center_point_mem hu b
    let t := (u 2).toNat+level b*d.1
    have ht : (t:ℤ)=u 2+(level b:ℤ)*d.1 := by simp [t,Int.toNat_of_nonneg hz]
    have htu : t<2*d.1 := by
      cases b <;> simp [t,level] <;> omega
    let k : Fin (2*d.1) := ⟨t,htu⟩
    have hloc : Rel (dilation u+w) p := by
      refine ⟨hv,hp,short_hop H _ _ ?_ ?_ ?_⟩
      · simpa [p] using hpx
      · simpa [p] using hpy
      · have hzz : (representative d.1 (decide (u=0)) b 2-w 2).natAbs≤height U := by
          rw [← neg_sub,Int.natAbs_neg]
          unfold height
          omega
        simpa [p] using hzz
    obtain ⟨s,hs,hj,hline⟩ := hsup f hf
    let j := f.1.1
    let delta := 3*(f.1.2+(Rails.Strips.shearSlope s)*f.1.1)
    have hdelta : delta.natAbs≤ if s=0 then 105 else 0 := by
      unfold delta
      rw [Int.natAbs_mul]
      by_cases he : s=0 <;> simp [he] at hline ⊢ <;> omega
    have hxx : p 0-anchor k 0=5*j := by
      simp only [p,anchor,src,representative,Pi.add_apply,dilation_x,point_x]
      dsimp [j]; omega
    have hyy : p 1-anchor k 1=advance s*j+delta := by
      simp only [p,anchor,src,representative,Pi.add_apply,dilation_y,point_y]
      unfold advance delta j Rails.Strips.shearSlope
      rw [hy]; ring
    have hzz : (anchor k 2-p 2).natAbs≤height U := by
      rw [anchor_height]
      change (3*(a k:ℤ) + repOffset (decide (src k=0)) (kind k) -
        (3*(u 2)+(3*((level b:ℤ)*d.1)+repOffset (decide (u=0)) b))).natAbs ≤ height U
      have hh := hnear k
      change ((a k:ℤ)-t).natAbs≤U at hh
      have := repOffset_bounds (decide (src k=0)) (kind k)
      have := repOffset_bounds (decide (u=0)) b
      unfold height
      omega
    exact ⟨k,(Relation.ReflTransGen.single hloc).tail
      ⟨hp,anchor_mem k,long_hop H hs hj hdelta hxx hyy hzz⟩⟩
  change ∀ u∈E, ∀ v∈E, Relation.ReflTransGen Rel u v
  intro u hu v hv
  have hSym : Symmetric Rel := fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩
  have rev {u v : Lattice 3} (h : Relation.ReflTransGen Rel u v) : Relation.ReflTransGen Rel v u := by
    induction h with
    | refl => exact .refl
    | tail _ hh ih => exact (Relation.ReflTransGen.single (hSym hh)).trans ih
  have chain (k : Fin (2*d.1)) : Relation.ReflTransGen Rel (anchor ⟨0,by omega⟩) (anchor k) := by
    induction heq : k.val using Nat.strong_induction_on generalizing k with
    | h n ih =>
      by_cases hz : k.val=0
      · have he : k=⟨0,by omega⟩ := Fin.ext hz
        rw [he]
      · let k' : Fin (2*d.1) := ⟨k.val-1,by omega⟩
        have h' : k'.val<n := by dsimp [k']; omega
        exact (ih _ h' k' rfl).tail (anchor_step k' k (by dsimp [k']; omega))
  obtain ⟨k,hk⟩ := attach hu
  obtain ⟨l,hl⟩ := attach hv
  exact hk.trans ((rev (chain k)).trans ((chain l).trans (rev hl)))

theorem forward_hop_connected (d : CyclicTileData) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, StripLift.OrientedSupport 35 H Rails.Strips.shearSlope f.1) :
    ∀ u∈integerTile d, ∀ v∈integerTile d, Relation.ReflTransGen
      (fun u v => u∈integerTile d ∧ v∈integerTile d ∧
        Rails.SlotAssembly.Hop (slots H) (height (U+1)) u v) u v := by
  letI : NeZero d.1 := ⟨hQ.ne'⟩
  let f₀ := cyclicPoint d.1 (d.2.headD ((0,0),0))
  let P (z : ℕ) := (((0:Plane),(z:ZMod d.1)+f₀.2) : Plane × ZMod d.1)∈cyclicTileSet d.1 d.2
  have hP (z : ℕ) : ∃ v, z≤v ∧ v≤z+U ∧ P (v%d.1) := by
    obtain ⟨v,hlo,hhi,hmem⟩ := hc (z+f₀.2.val)
    let t := v-f₀.2.val
    have ht : t+f₀.2.val=v := by dsimp [t]; omega
    have he : ((t%d.1:ℕ):ZMod d.1)+f₀.2=(v:ZMod d.1) := by
      rw [←ZMod.val_natCast,ZMod.natCast_zmod_val,←ZMod.natCast_zmod_val f₀.2,←Nat.cast_add,ht]
    refine ⟨t,by dsimp [t]; omega,by dsimp [t]; omega,?_⟩
    change ((0:Plane),_)∈_
    rwa [he]
  obtain ⟨a,ha,hstep,hnear⟩ := StripLift.samples d.1 U hU P hP
  apply samples_hop_connected d H (U+1) hQ a (fun k => (ha k).1)
  · intro k
    let z := a k%d.1
    have hm : ((0:Plane),(z:ZMod d.1)+f₀.2)-f₀ ∈
        (cyclicTileSet d.1 d.2).image (fun f => f-f₀) :=
      Finset.mem_image.mpr ⟨_,(ha k).2,rfl⟩
    have hx := CyclicQuotient.lift_mem_representatives d.1 hm
    have he : CyclicQuotient.lift d.1 (((0:Plane),(z:ZMod d.1)+f₀.2)-f₀) =
        point (-(d.2.headD ((0,0),0)).1.1) (-(d.2.headD ((0,0),0)).1.2) z := by
      apply eq_coords
      · change 0-f₀.1.1= -f₀.1.1
        simp
      · change 0-f₀.1.2= -f₀.1.2
        simp
      · change (((z:ZMod d.1)+f₀.2-f₀.2).val:ℤ)=(z:ℤ)
        rw [add_sub_cancel_right,ZMod.val_natCast_of_lt (Nat.mod_lt _ hQ)]
    rw [he] at hx
    apply List.mem_toFinset.mp
    rw [latticeRepresentatives_toFinset d.1 hQ d.2]
    exact hx
  · exact hstep
  · exact fun k => (hnear k).trans (Nat.le_succ _)
  · exact hsup

theorem connected_forward (d : CyclicTileData) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (hU : U<2*d.1) (hc : HasForwardColumn d U)
    (hsup : ∀ f∈d.2, StripLift.OrientedSupport 35 H Rails.Strips.shearSlope f.1) :
    FaceConnected (Rails.SlotAssembly.assemble (integerTile d) (slots H) (height (U+1))) :=
  Rails.SlotAssembly.connected (slots H) (valid H) _ _ (path H)
    (forward_hop_connected d H U hQ hU hc hsup)

end

end TranslationTiling.Compiler.RectangularLattice
