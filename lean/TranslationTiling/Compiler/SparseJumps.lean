import TranslationTiling.FiniteCompiler.RectangularLift
import TranslationTiling.FiniteCompiler.ShearedCyclicTile
import TranslationTiling.Rails.RectangularStrips

/-! The short planar and vertical jumps suffice to connect the rectangular lift. -/

namespace TranslationTiling.Rails.SparseResidues

open scoped BigOperators

variable {I : Type*} [DecidableEq I] [Fintype I]

def OnlyOne (r : I → ℕ) (u : ℤ) : Prop :=
  ∃ i : I, ∀ j : I, j ≠ i → (r j : ℤ) ∣ u

def otherProduct (r : I→ℕ) (i : I) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, r j

theorem otherProduct_mul (r : I→ℕ) (i : I) :
    otherProduct r i*r i = ∏ j, r j := by
  unfold otherProduct
  rw [mul_comm, Finset.mul_prod_erase _ r (Finset.mem_univ i)]

theorem onlyOne_dvd_other {r : I→ℕ} (hcop : Pairwise (fun i j => (r i).Coprime (r j)))
    {u : ℤ} (hu : OnlyOne r u) : ∃ i, (otherProduct r i : ℤ) ∣ u := by
  obtain ⟨i,hi⟩ := hu
  refine ⟨i,?_⟩
  unfold otherProduct
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro j hj k hk hjk
    exact (Int.isCoprime_iff_nat_coprime).mpr (by simpa using hcop hjk)
  · intro j hj
    exact hi j (Finset.mem_erase.mp hj).1

def jumps (r : I→ℕ) (i : I) : Finset ℕ :=
  Finset.image (fun p : ℤ × ℤ => (3*(otherProduct r i:ℤ)*p.1+p.2).natAbs)
    ((Finset.Icc (-(5*(r i:ℤ))) (5*(r i:ℤ))).product (Finset.Icc (-2:ℤ) 2))


def exceptional (r : I→ℕ) : Finset ℕ :=
  Finset.range 7 ∪ (Finset.univ.biUnion (jumps r))

theorem abs_mem_exceptional {r : I→ℕ}
    (hr : ∀ i, 0<r i) (hcop : Pairwise (fun i j => (r i).Coprime (r j)))
    {u e : ℤ} (hbound : u.natAbs≤4*(∏ i,r i)+1) (he : e.natAbs≤2)
    (hu : OnlyOne r u) : (3*u+e).natAbs ∈ exceptional r := by
  obtain ⟨i,v,rfl⟩ := onlyOne_dvd_other hcop hu
  have hp : 0<otherProduct r i := Finset.prod_pos (by intro i hi; exact hr i)
  have hm := otherProduct_mul r i
  have hv : v.natAbs ≤ 5*r i := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,← hm] at hbound
    by_contra! hh
    have hgood : 4*otherProduct r i*r i+1 < otherProduct r i*(5*r i+1) := by
      have h₁ : 1≤otherProduct r i := hp
      have h₂ := Nat.mul_pos hp (hr i)
      nlinarith
    have hi := Nat.mul_le_mul_left (otherProduct r i) (show 5*r i+1≤v.natAbs by omega)
    exact ((hgood.trans_le hi).not_ge (by simpa only [Nat.mul_assoc] using hbound))
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨(v,e),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,Finset.mem_Icc.mpr ?_⟩,?_⟩
  · constructor <;> omega
  · constructor <;> omega
  · ring_nf

theorem exceptional_card (r : I→ℕ) (hr : ∀ i, 0<r i) :
    (exceptional r).card ≤ 55*(∑ i,r i)+7 := by
  have hj (i : I) : (jumps r i).card ≤ 55*r i := by
    unfold jumps
    apply Finset.card_image_le.trans
    change ((Finset.Icc (-(5*(r i:ℤ))) (5*(r i:ℤ))) ×ˢ (Finset.Icc (-2:ℤ) 2)).card ≤ _
    rw [Finset.card_product,Int.card_Icc,Int.card_Icc]
    have hf := hr i
    have he : (5*(r i:ℤ) + 1 - -(5*(r i:ℤ))).toNat = 10*r i+1 := by omega
    rw [he]
    simp only [sub_neg_eq_add]
    norm_num
    omega
  unfold exceptional
  calc
    _ ≤ (Finset.range 7).card + (Finset.univ.biUnion (jumps r)).card := Finset.card_union_le ..
    _ ≤ 7+∑ i,(jumps r i).card := by
      rw [Finset.card_range]
      exact Nat.add_le_add_left (Finset.card_biUnion_le) _
    _ ≤ 7+∑ i,55*r i := Nat.add_le_add_left (Finset.sum_le_sum fun i _ => hj i) _
    _ = _ := by rw [Finset.mul_sum,add_comm]

end TranslationTiling.Rails.SparseResidues

namespace TranslationTiling.Compiler.RectangularLattice

open MSS.Rectangular Rails.RectangularStrips FiniteCompiler.Effective
open scoped Classical
local notation "point" => MSS.Rectangular.point

noncomputable section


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
      u 1=f.1.2-(d.2.headD ((0,0),0)).1.2 ∧
      u 2=((f.2:ℤ)-(d.2.headD ((0,0),0)).2)%(d.1:ℤ) ∧ 0≤u 2 ∧ u 2<(d.1:ℤ) := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hu
  refine ⟨f,hf,rfl,rfl,rfl,?_⟩
  change 0≤((f.2:ℤ)-(d.2.headD ((0,0),0)).2)%(d.1:ℤ) ∧
    ((f.2:ℤ)-(d.2.headD ((0,0),0)).2)%(d.1:ℤ)<(d.1:ℤ)
  exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

private theorem center_point_mem {d : CyclicTileData} {u : Lattice 3}
    (hu : u ∈ latticeRepresentatives d.1 d.2) (b : Bool) :
    dilation u+representative d.1 (decide (u=0)) b ∈ integerTile d :=
  integer_mem.mpr ⟨u,hu,_,rep_mem _ _ _,rfl⟩

/-- Only designated heights require a contact between a rail and a nonzero planar slot. -/
def RestrictedHop (X : Tile 3) [NeZero X.length] (B : ℕ) (J : Set ℕ) (u v : Lattice 3) : Prop :=
  Rails.SlotAssembly.Hop X B u v ∧
    ((u 0=v 0 ∧ u 1=v 1) ∨ (v 2-u 2).natAbs∈J)

theorem RestrictedHop.symm {X : Tile 3} [NeZero X.length] {B : ℕ} {J : Set ℕ} {u v : Lattice 3}
    (h : RestrictedHop X B J u v) : RestrictedHop X B J v u := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with ⟨hx,hy⟩ | hz
  · exact Or.inl ⟨hx.symm,hy.symm⟩
  · right
    rwa [← neg_sub,Int.natAbs_neg]

private theorem samples_restricted_hop_connected (d : CyclicTileData) (H : ℕ → ℕ) (U : ℕ)
    (hQ : 0<d.1) (a : Fin (2*d.1) → ℕ) (ha : ∀ k, a k<2*d.1)
    (hsample : ∀ k, point (-(d.2.headD ((0,0),0)).1.1)
      (-(d.2.headD ((0,0),0)).1.2) (a k%d.1:ℕ) ∈ latticeRepresentatives d.1 d.2)
    (hstep : ∀ k l, l.val=k.val+1 → ((a l:ℤ)-a k).natAbs≤U)
    (hnear : ∀ k, ((a k:ℤ)-k.val).natAbs≤U)
    (hsup : ∀ f∈d.2, StripLift.OrientedSupport 35 H Rails.Strips.shearSlope f.1)
    (J : Set ℕ) (hshort : ∀ i : ℕ, i≤6 → i∈J)
    (hlong : ∀ f∈d.2, f.1≠0 → ∀ (k : Fin (2*d.1)) (e : ℤ), e.natAbs≤2 →
      (k.val:ℤ)%(d.1:ℤ)=((f.2:ℤ)-(d.2.headD ((0,0),0)).2)%(d.1:ℤ) →
      (3*((a k:ℤ)-k.val)+e).natAbs∈J)
    :
    ∀ u∈integerTile d, ∀ v∈integerTile d, Relation.ReflTransGen
      (fun u v => u∈integerTile d ∧ v∈integerTile d ∧
        RestrictedHop (slots H) (height U) J u v) u v := by
  let E := integerTile d
  let Rel (u v : Lattice 3) := u ∈ E ∧ v ∈ E ∧ RestrictedHop (slots H) (height U) J u v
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
    refine ⟨anchor_mem k,anchor_mem l,⟨short_hop H _ _ ?_ ?_ ?_,Or.inl ?_⟩⟩
    · simp only [anchor,src,representative,Pi.add_apply,dilation_x,point_x]
      omega
    · simp [anchor,src,representative]
    · rw [anchor_height,anchor_height]
      have := hstep k l hkl
      have := repOffset_bounds (decide (src k=0)) (kind k)
      have := repOffset_bounds (decide (src l=0)) (kind l)
      unfold height
      omega
    · simp [anchor,src,representative]
  have attach {v} (hv : v∈E) : ∃ k, Relation.ReflTransGen Rel v (anchor k) := by
    obtain ⟨u,hu,w,hw,rfl⟩ := integer_mem.mp hv
    obtain ⟨f,hf,hx,hy,hzmod,hz,hzu⟩ := rep_coords hQ hu
    obtain ⟨b,hpx,hpy,hpz⟩ := rep_near hw
    let p := dilation u+representative d.1 (decide (u=0)) b
    have hp := center_point_mem hu b
    let t := (u 2).toNat+level b*d.1
    have ht : (t:ℤ)=u 2+(level b:ℤ)*d.1 := by simp [t,Int.toNat_of_nonneg hz]
    have htu : t<2*d.1 := by
      cases b <;> simp [t,level] <;> omega
    let k : Fin (2*d.1) := ⟨t,htu⟩
    have hloc : Rel (dilation u+w) p := by
      refine ⟨hv,hp,⟨short_hop H _ _ ?_ ?_ ?_,Or.inr (hshort _ ?_)⟩⟩
      · simpa [p] using hpx
      · simpa [p] using hpy
      · have hzz : (representative d.1 (decide (u=0)) b 2-w 2).natAbs≤height U := by
          rw [← neg_sub,Int.natAbs_neg]
          unfold height
          omega
        simpa [p] using hzz
      · have he : p 2-(dilation u+w) 2=-(w 2-representative d.1 (decide (u=0)) b 2) := by
          simp only [p,Pi.add_apply]
          omega
        rwa [he,Int.natAbs_neg]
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
    have hrest : (p 0=anchor k 0 ∧ p 1=anchor k 1) ∨ (anchor k 2-p 2).natAbs∈J := by
      by_cases hf₀ : f.1=0
      · left
        dsimp [j,delta] at hxx hyy
        rw [hf₀] at hxx hyy
        constructor <;> simp_all only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_eq_zero]
      · right
        let e := repOffset (decide (src k=0)) (kind k) - repOffset (decide (u=0)) b
        have he : e.natAbs≤2 := by
          have := repOffset_bounds (decide (src k=0)) (kind k)
          have := repOffset_bounds (decide (u=0)) b
          dsimp [e]
          omega
        have hk : (k.val:ℤ)=u 2+(level b:ℤ)*d.1 := ht
        have hdiff : anchor k 2-p 2 = 3*((a k:ℤ)-k.val)+e := by
          rw [anchor_height,hk]
          change _ - (3*(u 2)+(3*((level b:ℤ)*d.1)+repOffset (decide (u=0)) b)) = _
          dsimp [e]
          ring
        rw [hdiff]
        apply hlong f hf hf₀ k e he
        rw [hk,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hz hzu]
        exact hzmod
    exact ⟨k,(Relation.ReflTransGen.single hloc).tail
      ⟨hp,anchor_mem k,⟨long_hop H hs hj hdelta hxx hyy hzz,hrest⟩⟩⟩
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

theorem forward_restricted_hop_connected (d : CyclicTileData) (H : ℕ → ℕ) (R : ℕ)
    (hQ : 0<d.1) (hRQ : R∣d.1) (hU : 4*R<2*d.1)
    (hc : ∀ z : ℕ, ∃ v : ℕ, z≤v ∧ v≤z+4*R ∧ R∣v ∧
      ((0:Plane),(v:ZMod d.1))∈cyclicTileSet d.1 d.2)
    (hsup : ∀ f∈d.2, StripLift.OrientedSupport 35 H Rails.Strips.shearSlope f.1)
    (J : Set ℕ) (hshort : ∀ i : ℕ, i≤6 → i∈J)
    (hlong : ∀ f∈d.2, f.1≠0 → ∀ u e : ℤ, u.natAbs≤4*R+1 → e.natAbs≤2 →
      (R:ℤ)∣u+f.2 → (3*u+e).natAbs∈J) :
    ∀ u∈integerTile d, ∀ v∈integerTile d, Relation.ReflTransGen
      (fun u v => u∈integerTile d ∧ v∈integerTile d ∧
        RestrictedHop (slots H) (height (4*R+1)) J u v) u v := by
  letI : NeZero d.1 := ⟨hQ.ne'⟩
  let f₀ := cyclicPoint d.1 (d.2.headD ((0,0),0))
  let P (z : ℕ) := R∣z+f₀.2.val ∧
    (((0:Plane),(z:ZMod d.1)+f₀.2) : Plane × ZMod d.1)∈cyclicTileSet d.1 d.2
  have hRd : (R:ℤ)∣(d.1:ℤ) := Int.natCast_dvd_natCast.mpr hRQ
  have hP (z : ℕ) : ∃ v, z≤v ∧ v≤z+4*R ∧ P (v%d.1) := by
    obtain ⟨v,hlo,hhi,hv,hmem⟩ := hc (z+f₀.2.val)
    let t := v-f₀.2.val
    have ht : t+f₀.2.val=v := by dsimp [t]; omega
    have he : ((t%d.1:ℕ):ZMod d.1)+f₀.2=(v:ZMod d.1) := by
      rw [←ZMod.val_natCast,ZMod.natCast_zmod_val,←ZMod.natCast_zmod_val f₀.2,←Nat.cast_add,ht]
    refine ⟨t,by dsimp [t]; omega,by dsimp [t]; omega,?_⟩
    constructor
    · have hm := (Int.mod_modEq (t:ℤ) (d.1:ℤ)).of_dvd hRd
      have ha := hm.add (Int.ModEq.refl (f₀.2.val:ℤ))
      rw [←Int.natCast_emod,←Int.natCast_add,←Int.natCast_add,ht] at ha
      exact Int.natCast_dvd_natCast.mp
        (Int.modEq_zero_iff_dvd.mp (ha.trans (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hv))))
    · change ((0:Plane),_)∈_
      rwa [he]
  obtain ⟨a,ha,hstep,hnear⟩ := StripLift.samples d.1 (4*R) hU P hP
  apply samples_restricted_hop_connected d H (4*R+1) hQ a (fun k => (ha k).1)
  · intro k
    let z := a k%d.1
    have hm : ((0:Plane),(z:ZMod d.1)+f₀.2)-f₀ ∈
        (cyclicTileSet d.1 d.2).image (fun f => f-f₀) :=
      Finset.mem_image.mpr ⟨_,(ha k).2.2,rfl⟩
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
  · exact hshort
  · intro f hf hf₀ k e he hmod
    apply hlong f hf hf₀ _ e ((hnear k).trans (Nat.le_succ _)) he
    have hr : (R:ℤ)∣((a k%d.1:ℕ)+f₀.2.val:ℕ) := Int.natCast_dvd_natCast.mpr (ha k).2.1
    have ha' := ((Int.mod_modEq (a k:ℤ) (d.1:ℤ)).of_dvd hRd).add (Int.ModEq.refl (f₀.2.val:ℤ))
    rw [←Int.natCast_emod,←Int.natCast_add] at ha'
    have has : (R:ℤ)∣(a k:ℤ)+f₀.2.val := by
      exact Int.modEq_zero_iff_dvd.mp (ha'.symm.trans (Int.modEq_zero_iff_dvd.mpr hr))
    have hhead : (f₀.2.val:ℤ) ≡ (d.2.headD ((0,0),0)).2 [ZMOD (R:ℤ)] := by
      simp only [f₀,cyclicPoint,ZMod.val_natCast,Int.natCast_emod]
      exact (Int.mod_modEq _ _).of_dvd hRd
    have has' : (R:ℤ)∣(a k:ℤ)+(d.2.headD ((0,0),0)).2 :=
      Int.modEq_zero_iff_dvd.mp (((Int.ModEq.refl (a k:ℤ)).add hhead).symm.trans
        (Int.modEq_zero_iff_dvd.mpr has))
    have hk : (R:ℤ)∣(f.2:ℤ)-(d.2.headD ((0,0),0)).2-k.val :=
      Int.ModEq.dvd ((show (k.val:ℤ) ≡ (f.2:ℤ)-(d.2.headD ((0,0),0)).2 [ZMOD (d.1:ℤ)] from hmod).of_dvd hRd)
    convert dvd_add has' hk using 1 <;> ring


end
end TranslationTiling.Compiler.RectangularLattice

namespace TranslationTiling.Compiler.RectangularLattice

open Compiler.Effective
open scoped Classical

/-- The jumps used by the sampled connection graph. The initial seven
heights also cover the bounded offsets inside each integer component. -/
def observedJumps (R : ℕ) (F : CyclicTile) : List ℕ :=
  List.range 7 ++ F.flatMap fun f =>
    if f.1=0 then [] else
      ((List.range (8*R+3)).filter fun (j : ℕ) => decide
        ((((j:ℤ)-(4*R+1:ℕ)) + f.2)%(R:ℤ)=0)).flatMap fun (j : ℕ) =>
          (List.range 5).map fun (k : ℕ) => (3*((j:ℤ)-(4*R+1:ℕ)) + ((k:ℤ)-2)).natAbs

theorem observedJumps_short (R : ℕ) (F : CyclicTile) {i : ℕ} (hi : i≤6) :
    i∈observedJumps R F := List.mem_append_left _ (List.mem_range.mpr (by omega))

theorem observedJumps_long (R : ℕ) (F : CyclicTile) {f : CyclicPoint}
    (hf : f∈F) (hplane : f.1≠0) {u e : ℤ} (hu : u.natAbs≤4*R+1)
    (he : e.natAbs≤2) (hd : (R:ℤ)∣u+f.2) :
    (3*u+e).natAbs∈observedJumps R F := by
  let j := (u+(4*R+1:ℕ)).toNat
  let k := (e+2).toNat
  have hj : (j:ℤ)-(4*R+1:ℕ)=u := by unfold j; omega
  have hk : (k:ℤ)-2=e := by unfold k; omega
  have hj' : j<8*R+3 := by omega
  have hk' : k<5 := by omega
  unfold observedJumps
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨f,hf,?_⟩
  rw [if_neg hplane]
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj',?_⟩,?_⟩
  · exact decide_eq_true (by rw [hj]; exact Int.emod_eq_zero_of_dvd hd)
  · exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk',by rw [hj,hk]⟩

open scoped BigOperators in
theorem observedJumps_subset {I : Type*} [Fintype I] [DecidableEq I]
    (r : I→ℕ) (hr : ∀ i, 0<r i) (hcop : Pairwise (fun i j => (r i).Coprime (r j)))
    (F : CyclicTile) (hm : ∀ f∈F, f.1≠0 → Rails.SparseResidues.OnlyOne r f.2) :
    (observedJumps (∏ i, r i) F).toFinset ⊆ Rails.SparseResidues.exceptional r := by
  let R := ∏ i, r i
  intro k hk
  rw [List.mem_toFinset,observedJumps,List.mem_append] at hk
  rcases hk with h|h
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (List.mem_range.mp h))
  obtain ⟨f,hf,hk⟩ := List.mem_flatMap.mp h
  split at hk
  · exact (List.not_mem_nil hk).elim
  rename_i hne
  obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
  obtain ⟨hj₀,hj₁⟩ := List.mem_filter.mp hj
  let u := (j:ℤ)-(4*R+1:ℕ)
  let e := (l:ℤ)-2
  have hu : u.natAbs≤4*R+1 := by unfold u; have := List.mem_range.mp hj₀; omega
  have he : e.natAbs≤2 := by unfold e; have := List.mem_range.mp hl; omega
  have hd : (R:ℤ)∣u+f.2 := Int.dvd_of_emod_eq_zero (of_decide_eq_true hj₁)
  have hp : Rails.SparseResidues.OnlyOne r u := by
    obtain ⟨i,hi⟩ := hm f hf hne
    refine ⟨i,fun j hj => ?_⟩
    have hRd : (r j:ℤ)∣(R:ℤ) := Int.natCast_dvd_natCast.mpr
      (Finset.dvd_prod_of_mem r (Finset.mem_univ j))
    simpa only [add_sub_cancel_right] using dvd_sub (hRd.trans hd) (hi j hj)
  exact Rails.SparseResidues.abs_mem_exceptional hr hcop hu he hp

end TranslationTiling.Compiler.RectangularLattice
