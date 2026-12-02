import TranslationTiling.Rails.SlotAssembly

namespace TranslationTiling.Rails.Strips
open Compiler.Effective
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def widthAt (M s : ℕ) : ℕ := if s=0 then 201*M+400 else 465*s+400

def radius (H : ℕ) : ℕ := 201*H+465

def bandWith (W : ℕ → ℕ) (H s : ℕ) (v : Lattice 3) : Prop :=
  v 2=0 ∧ (v 0).natAbs≤radius H ∧ (v 1+(s:ℤ)*v 0).natAbs≤W s

private def stripRows (W : ℕ → ℕ) (H s : ℕ) : Tile 3 :=
  (List.range (2*radius H+1)).flatMap fun (i : ℕ) =>
    (List.range (2*W s+1)).map fun (j : ℕ) =>
      let x := (i:ℤ)-radius H
      point x ((j:ℤ)-W s-(s:ℤ)*x) 0

private def stripEnum (W H : ℕ → ℕ) : Tile 3 :=
  (List.range 17).flatMap fun s => stripRows W (H s) s

def slotsWith (W H : ℕ → ℕ) : Tile 3 :=
  0 :: (stripEnum W H).dedup.filter (fun v => decide (v≠0))

instance (W H : ℕ → ℕ) : NeZero (slotsWith W H).length := ⟨by simp [slotsWith]⟩

theorem mem_slotsWith (W H : ℕ → ℕ) (v : Lattice 3) : v∈slotsWith W H ↔ ∃ s<17, bandWith W (H s) s v := by
  simp only [slotsWith,stripEnum,stripRows,List.mem_cons,List.mem_filter,List.mem_dedup,List.mem_flatMap,
    List.mem_range,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨⟨s,hs,i,hi,j,hj,rfl⟩,_⟩)
    · exact ⟨0,by decide,by simp [bandWith]⟩
    · have hi' : (i:ℤ) < 2*(radius (H s):ℤ)+1 := by exact_mod_cast hi
      have hj' : (j:ℤ) < 2*(W s:ℤ)+1 := by exact_mod_cast hj
      refine ⟨s,hs,rfl,?_,?_⟩
      · change ((i:ℤ)-radius (H s)).natAbs≤radius (H s)
        omega
      · change ((j:ℤ)-W s-(s:ℤ)*((i:ℤ)-radius (H s))+(s:ℤ)*((i:ℤ)-radius (H s))).natAbs≤W s
        rw [show (j:ℤ)-W s-(s:ℤ)*((i:ℤ)-radius (H s))+(s:ℤ)*((i:ℤ)-radius (H s))=(j:ℤ)-W s by ring]
        omega
  · rintro ⟨s,hs,hz,hx,hy⟩
    by_cases he : v=0
    · exact Or.inl he
    · have hx' : ( (v 0+radius (H s)).toNat : ℤ)=v 0+radius (H s) := Int.toNat_of_nonneg (by omega)
      have hy' : ((v 1+(s:ℤ)*v 0+W s).toNat:ℤ)=v 1+(s:ℤ)*v 0+W s :=
        Int.toNat_of_nonneg (by omega)
      have hi : (v 0+radius (H s)).toNat<2*radius (H s)+1 := by omega
      have hj : (v 1+(s:ℤ)*v 0+W s).toNat<2*W s+1 := by omega
      refine Or.inr ⟨⟨s,hs,_,hi,_,hj,?_⟩,he⟩
      ext k
      fin_cases k
      · change ((v 0+radius (H s)).toNat:ℤ)-radius (H s)=v 0
        omega
      · change ((v 1+(s:ℤ)*v 0+W s).toNat:ℤ)-W s-
          (s:ℤ)*(((v 0+radius (H s)).toNat:ℤ)-radius (H s))=v 1
        rw [hx',hy']
        ring
      · exact hz.symm

theorem validWith (W H : ℕ → ℕ) : SlotAssembly.Valid (slotsWith W H) := by
  refine ⟨rfl,by simp [slotsWith],?_,fun v hv => ?_⟩
  · unfold slotsWith
    exact List.nodup_cons.mpr ⟨by simp, (List.nodup_dedup _).filter _⟩
  · obtain ⟨_,_,hv⟩ := (mem_slotsWith W H v).mp hv
    exact hv.1

private theorem vertical (W : ℕ → ℕ) (H s : ℕ) (x y : ℤ) (hx : x.natAbs≤radius H)
    (hy : (y+(s:ℤ)*x).natAbs≤W s) :
    FacePath (bandWith W H s) (point x y 0) (point x (-(s:ℤ)*x) 0) := by
  apply FacePath.box3 _ (point x (min y (-(s:ℤ)*x)) 0)
    (point x (max y (-(s:ℤ)*x)) 0)
  · intro i; fin_cases i <;> simp [point]
  · intro i; fin_cases i <;> simp [point]
  · intro v hv
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    simp [point] at h0 h1 h2
    have he : v 0=x := by omega
    refine ⟨by omega,by simpa [he] using hx,?_⟩
    rw [he]
    omega

private theorem center_path (W : ℕ → ℕ) (H s : ℕ) (hw : s≤W s) (x : ℤ) (hx : x.natAbs≤radius H) :
    FacePath (bandWith W H s) (point x (-(s:ℤ)*x) 0) 0 := by
  induction hnEq : x.natAbs using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h0 : x=0
    · subst x
      have he : point 0 0 0 = (0:Lattice 3) := by
        ext i; fin_cases i <;> rfl
      simpa [he] using (Relation.ReflTransGen.refl (a:=(0:Lattice 3)) :
        FacePath (bandWith W H s) 0 0)
    let x' := if 0<x then x-1 else x+1
    have hn : x'.natAbs<n := by dsimp only [x']; split <;> omega
    have hx' : x'.natAbs≤radius H := by omega
    have hstep : x'=x+1 ∨ x=x'+1 := by dsimp only [x']; split <;> omega
    have hy : (-(s:ℤ)*x+(s:ℤ)*x').natAbs≤W s := by
      rcases hstep with h | h
      · rw [h]
        rw [show -(s:ℤ)*x+(s:ℤ)*(x+1)=s by ring,Int.natAbs_natCast]
        exact hw
      · rw [h]
        rw [show -(s:ℤ)*(x'+1)+(s:ℤ)*x'=-(s:ℤ) by ring,Int.natAbs_neg,Int.natAbs_natCast]
        exact hw
    have hadj : FaceAdjacent (point x (-(s:ℤ)*x) 0) (point x' (-(s:ℤ)*x) 0) := by
      refine ⟨0,?_⟩
      rcases hstep with h | h
      · left
        ext i; fin_cases i <;> simp [point,h]
      · right
        ext i; fin_cases i <;> simp [point,h]
    exact (FacePath.step ⟨rfl,hx,by change (-(s:ℤ)*x+(s:ℤ)*x).natAbs≤_; rw [show -(s:ℤ)*x+(s:ℤ)*x=0 by ring]; simp⟩
      ⟨rfl,hx',hy⟩ hadj).trans ((vertical W H s x' _ hx' hy).trans (ih _ hn x' hx' rfl))

theorem pathWith (W H : ℕ → ℕ) (hw : ∀ s, s ≤ W s) (v : Lattice 3) (hv : v∈slotsWith W H) :
    FacePath {v | v∈slotsWith W H} v 0 := by
  obtain ⟨s,hs,hz,hx,hy⟩ := (mem_slotsWith W H v).mp hv
  have he : point (v 0) (v 1) 0=v := by ext i; fin_cases i <;> simp [point,hz]
  exact FacePath.mono (he ▸ (vertical W (H s) s (v 0) (v 1) hx hy).trans
      (center_path W (H s) s (hw s) (v 0) hx)) (fun w hw => (mem_slotsWith W H w).mpr ⟨s,hs,hw⟩)

def countCapWith (W H : ℕ → ℕ) : ℕ :=
  ((List.range 17).map fun s => (2*radius (H s)+1)*(2*W s+1)).sum

theorem length_leWith (W H : ℕ → ℕ) : (slotsWith W H).length≤countCapWith W H := by
  let l := stripEnum W H
  have hzero : (0:Lattice 3)∈l := by
    simp only [l,stripEnum,stripRows,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨0,by decide,radius (H 0),by omega,W 0,by omega,by
        ext i; fin_cases i <;> simp [point]⟩
  have he : (slotsWith W H).toFinset=l.toFinset := by
    ext v
    change v ∈ (0::l.dedup.filter (fun v => decide (v≠0))).toFinset ↔ v∈l.toFinset
    simp only [List.mem_toFinset,List.mem_cons,List.mem_filter,List.mem_dedup,decide_eq_true_eq]
    constructor
    · rintro (rfl|⟨hv,_⟩)
      · exact hzero
      · exact hv
    · intro hv
      by_cases h : v=0
      · exact Or.inl h
      · exact Or.inr ⟨hv,h⟩
  rw [←List.toFinset_card_of_nodup (validWith W H).2.2.1,he]
  apply (List.toFinset_card_le l).trans
  have inner (s : ℕ) : (stripRows W (H s) s).length=(2*radius (H s)+1)*(2*W s+1) := by
    rw [stripRows,List.length_flatMap]
    simp [List.length_map,List.sum_replicate]
  change (stripEnum W H).length≤_
  rw [stripEnum,List.length_flatMap]
  simp [countCapWith,inner]

def narrowWidth (M s : ℕ) : ℕ := if s=0 then 201*M+400 else max s (3*s-9)

theorem le_narrowWidth (M s : ℕ) : s ≤ narrowWidth M s := by
  unfold narrowWidth
  split
  · omega
  · exact le_max_left ..

theorem narrowWidth_le (M s : ℕ) : narrowWidth M s ≤ widthAt M s := by
  unfold narrowWidth widthAt
  split
  · exact le_rfl
  · exact max_le (by omega) (by omega)

abbrev bandAt (M H s : ℕ) := bandWith (widthAt M) H s
abbrev slotsAt (M : ℕ) := slotsWith (widthAt M)
abbrev mem_slotsAt (M : ℕ) := mem_slotsWith (widthAt M)
abbrev validAt (M : ℕ) := validWith (widthAt M)
def countCapAt (M : ℕ) (H : ℕ → ℕ) : ℕ :=
  ((List.range 17).map fun s => (2*radius (H s)+1)*(2*widthAt M s+1)).sum
abbrev length_leAt (M : ℕ) := length_leWith (widthAt M)

theorem pathAt (M : ℕ) (H : ℕ → ℕ) (v : Lattice 3) (hv : v ∈ slotsAt M H) :
    FacePath {v | v ∈ slotsAt M H} v 0 :=
  pathWith (widthAt M) H (fun s => (le_narrowWidth M s).trans (narrowWidth_le M s)) v hv

abbrev width := widthAt 175
def slots (H : ℕ) := slotsAt 175 (fun _ => H)

instance (H : ℕ) : NeZero (slots H).length := by unfold slots; infer_instance

theorem listSlots_primrec :
    Primrec (fun z : ℕ × List ℕ => slotsAt z.1 (fun s => z.2.getD s 0)) := by
  unfold slotsAt slotsWith
  have he : Primrec (fun z : ℕ × List ℕ => stripEnum (widthAt z.1) (fun s => z.2.getD s 0)) := by
    unfold stripEnum stripRows widthAt radius point
    have h : Primrec (fun z : (ℕ × List ℕ) × ℕ => z.1.2.getD z.2 0) :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    fun_prop
  exact Primrec.list_cons.comp (Primrec.const 0)
    (filterList (dedup_primrec.comp he) (by fun_prop))

theorem narrowSlots_primrec :
    Primrec (fun z : ℕ × List ℕ => slotsWith (narrowWidth z.1) (fun s => z.2.getD s 0)) := by
  unfold slotsWith
  have he : Primrec (fun z : ℕ × List ℕ => stripEnum (narrowWidth z.1) (fun s => z.2.getD s 0)) := by
    unfold stripEnum stripRows narrowWidth radius point
    have h : Primrec (fun z : (ℕ × List ℕ) × ℕ => z.1.2.getD z.2 0) :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    simp only [show ∀ a b : ℕ, max a b = a+(b-a) by omega]
    fun_prop
  exact Primrec.list_cons.comp (Primrec.const 0)
    (filterList (dedup_primrec.comp he) (by fun_prop))

theorem uniformSlots_primrec :
    Primrec (fun z : ℕ × ℕ => slotsAt z.1 (fun _ => z.2)) := by
  unfold slotsAt slotsWith
  have he : Primrec (fun z : ℕ × ℕ => stripEnum (widthAt z.1) (fun _ => z.2)) := by
    unfold stripEnum stripRows widthAt radius point
    fun_prop
  exact Primrec.list_cons.comp (Primrec.const 0)
    (filterList (dedup_primrec.comp he) (by fun_prop))

theorem narrowUniformSlots_primrec :
    Primrec (fun z : ℕ × ℕ => slotsWith (narrowWidth z.1) (fun _ => z.2)) := by
  unfold slotsWith
  have he : Primrec (fun z : ℕ × ℕ => stripEnum (narrowWidth z.1) (fun _ => z.2)) := by
    unfold stripEnum stripRows narrowWidth radius point
    simp only [show ∀ a b : ℕ, max a b = a+(b-a) by omega]
    fun_prop
  exact Primrec.list_cons.comp (Primrec.const 0)
    (filterList (dedup_primrec.comp he) (by fun_prop))

@[fun_prop] theorem slots_primrec : Primrec slots := by
  unfold slots slotsAt slotsWith
  have he : Primrec (fun H => stripEnum (widthAt 175) (fun _ => H)) := by
    unfold stripEnum stripRows widthAt radius point
    fun_prop
  exact Primrec.list_cons.comp (Primrec.const 0)
    (filterList (dedup_primrec.comp he) (by fun_prop))

abbrev mem_slots (H : ℕ) (v : Lattice 3) := mem_slotsAt 175 (fun _ => H) v
abbrev valid (H : ℕ) := validAt 175 (fun _ => H)
abbrev path (H : ℕ) := pathAt 175 (fun _ => H)

def countCap (H : ℕ) : ℕ := (402*H+931)*210447

theorem countCapAt_uniform (H : ℕ) : countCapAt 175 (fun _ => H)=countCap H := by
  unfold countCapAt
  rw [List.sum_map_mul_left]
  have he : ((List.range 17).map fun s => 2*widthAt 175 s+1).sum=210447 := by decide +kernel
  rw [he]
  unfold countCap radius
  have h : 2*(201*H+465)+1=402*H+931 := by omega
  rw [h]

theorem length_le (H : ℕ) : (slots H).length≤countCap H :=
  (length_leAt 175 (fun _ => H)).trans_eq (countCapAt_uniform H)

def railHeight (U : ℕ) : ℕ := 201*U+401

def assemble (E : Tile 3) (H U : ℕ) : Tile 3 :=
  SlotAssembly.assemble E (slots H) (railHeight U)

theorem assemble_computable : Computable (fun z : Tile 3 × ℕ × ℕ =>
    assemble z.1 z.2.1 z.2.2) := by
  have ht : Primrec (fun z : Tile 3 × ℕ × ℕ => (z.1,slots z.2.1,railHeight z.2.2)) := by
    unfold railHeight
    fun_prop
  exact Computable.comp
    (f:=fun z : Tile 3 × Tile 3 × ℕ => SlotAssembly.assemble z.1 z.2.1 z.2.2)
    (g:=fun z : Tile 3 × ℕ × ℕ => (z.1,slots z.2.1,railHeight z.2.2))
    SlotAssembly.assemble_computable ht.to_comp

end
end TranslationTiling.Rails.Strips
