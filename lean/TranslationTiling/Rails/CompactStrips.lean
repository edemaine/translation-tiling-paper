import TranslationTiling.Rails.Strips
import TranslationTiling.Proofs.IntegerResidues

namespace TranslationTiling.Rails.Strips

open Compiler.Effective
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def columnCount (H : ℕ) := 2*radius H+1

private def column (H i : ℕ) : ℤ := (i:ℤ)-radius H

@[irreducible] private def central (M H : ℕ) : List (ℤ × ℤ) :=
  (List.range (2*min (radius H) 465+1)).flatMap fun (i : ℕ) =>
    (List.range (2*(400+M)+1)).map fun (j : ℕ) => ((i:ℤ)-465,(j:ℤ)-(400+M))

/-- Every long hop has horizontal displacement congruent to one of
the seven integers from −3 to 3 modulo the lattice dilation. -/
private def extraColumns (H : ℕ) : List ℤ :=
  (((List.range ((columnCount H+200)/201)).flatMap fun (i : ℕ) =>
    (List.range 7).map fun (j : ℕ) =>
      let c := (j:ℤ)-3
      column H (201*i+((c+radius H)%201).toNat)).filter
        fun x => decide (x ≤ radius H))

private theorem mem_extraColumns (H : ℕ) (x : ℤ) :
    x ∈ extraColumns H ↔ x.natAbs≤radius H ∧
      ∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c := by
  simp only [extraColumns,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    decide_eq_true_eq,column]
  constructor
  · rintro ⟨⟨i,hi,j,hj,rfl⟩,hle⟩
    let c := (j:ℤ)-3
    let r : ℤ := radius H
    have hm : (0:ℤ) ≤ (c+r)%201 := Int.emod_nonneg _ (by decide)
    have ht := Int.toNat_of_nonneg hm
    refine ⟨?_,(i:ℤ)-(c+r)/201,c,by dsimp [c]; omega,?_⟩
    · change ((↑(201*i+((c+r)%201).toNat):ℤ)-r).natAbs≤_
      push_cast
      omega
    · change (↑(201*i+((c+r)%201).toNat):ℤ)-r=_
      push_cast
      omega
  · rintro ⟨hx,k,c,hc,he⟩
    let t := x+(radius H:ℤ)
    have ht : 0≤t := by dsimp [t]; omega
    have hi := Int.toNat_of_nonneg (show 0≤t/201 by omega)
    have hj := Int.toNat_of_nonneg (show 0≤c+3 by omega)
    have hm : (c+(radius H:ℤ))%201=t%201 := by
      dsimp [t]
      omega
    have hz := Int.toNat_of_nonneg (Int.emod_nonneg t (by decide : (201:ℤ) ≠ 0))
    have hdiv : (t/201).toNat < (columnCount H+200)/201 := by
      unfold columnCount
      omega
    refine ⟨⟨(t/201).toNat,hdiv,(c+3).toNat,by omega,?_⟩,by omega⟩
    rw [show ((c+3).toNat:ℤ)-3+(radius H:ℤ)=c+radius H by omega,hm]
    push_cast
    dsimp [t] at *
    omega

private theorem extraColumns_length (H : ℕ) :
    (extraColumns H).length ≤ 7*((columnCount H+200)/201) := by
  apply (List.length_filter_le ..).trans
  simp [List.length_flatMap,List.sum_replicate,mul_comm]

private def stairOffsets (s : ℕ) (x : ℤ) : List ℤ :=
  (List.range (s+1)).map fun (j : ℕ) => if x<0 then (j:ℤ) else (j:ℤ)-s

private def compactStrip (W H s : ℕ) : List (ℤ × ℤ) :=
  ((List.range (columnCount H)).flatMap fun (i : ℕ) =>
    let x := column H i
    (stairOffsets s x).map fun y => (x,y-(s:ℤ)*x)) ++
  ((extraColumns H).flatMap fun x =>
    (List.range (2*W+1)).map fun (j : ℕ) =>
      (x,(j:ℤ)-W-(s:ℤ)*x))

private def compactSupport (M : ℕ) (H : ℕ → ℕ) : List (ℤ × ℤ) :=
  central M (H 0) ++ (List.range 17).flatMap (fun s => compactStrip (narrowWidth M s) (H s) s)

def compactSlots (M : ℕ) (H : ℕ → ℕ) : Tile 3 :=
  0 :: ((compactSupport M H).map fun (x,y) => point x y 0).dedup.filter (· ≠ 0)

private def Stair (s : ℕ) (x y : ℤ) : Prop :=
  if x<0 then 0≤y ∧ y≤s else -(s:ℤ)≤y ∧ y≤0

private def CompactBand (W H s : ℕ) (x y : ℤ) : Prop :=
  x.natAbs≤radius H ∧
    (Stair s x (y+s*x) ∨
      ((∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) ∧ (y+s*x).natAbs≤W))

private theorem mem_stairOffsets (s : ℕ) (x y : ℤ) :
    y ∈ stairOffsets s x ↔ Stair s x y := by
  simp only [stairOffsets,List.mem_map,List.mem_range,Stair]
  split_ifs with hx
  · constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · intro hy; exact ⟨y.toNat,by omega,Int.toNat_of_nonneg hy.1⟩
  · constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · intro hy
      refine ⟨(y+s).toNat,by omega,?_⟩
      omega

private theorem mem_compactStrip (W H s : ℕ) (x y : ℤ) :
    (x,y) ∈ compactStrip W H s ↔ CompactBand W H s x y := by
  simp only [compactStrip,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,
    Prod.mk.injEq,mem_stairOffsets,CompactBand]
  constructor
  · rintro (⟨i,hi,z,hz,he₁,he₂⟩|⟨t,ht,j,hj,he₁,he₂⟩)
    · subst x
      subst y
      have he : z-(s:ℤ)*column H i+s*column H i=z := by ring
      rw [he]
      exact ⟨by unfold column columnCount at *; omega,Or.inl hz⟩
    · subst t
      subst y
      obtain ⟨h,hm⟩ := (mem_extraColumns H x).mp ht
      refine ⟨h,Or.inr ⟨hm,?_⟩⟩
      rw [show (j:ℤ)-W-(s:ℤ)*x+s*x=j-W by ring]
      omega
  · rintro ⟨hx,hy|⟨hm,hy⟩⟩
    · left
      let i := (x+radius H).toNat
      have hi : column H i=x := by unfold i column; omega
      exact ⟨i,by unfold i columnCount; omega,y+s*x,by simpa only [hi] using hy,hi,by rw [hi]; ring⟩
    · right
      refine ⟨x,(mem_extraColumns H x).mpr ⟨hx,hm⟩,(y+s*x+W).toNat,by omega,rfl,?_⟩
      have he := Int.toNat_of_nonneg (show 0≤y+s*x+W by omega)
      rw [he]
      ring

private theorem mem_central (M H : ℕ) (x y : ℤ) : (x,y) ∈ central M H ↔ x.natAbs≤465 ∧ y.natAbs≤400+M := by
    have hr : min (radius H) 465=465 := min_eq_right (by unfold radius; omega)
    simp only [central,hr,Nat.reduceMul,Nat.reduceAdd,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨i,hi,j,hj,he₁,he₂⟩
      omega
    · intro h
      exact ⟨(x+465).toNat,by omega,(y+(400+M:ℕ)).toNat,by omega,by omega,by omega⟩

theorem mem_compactSlots (M : ℕ) (H : ℕ → ℕ) (x y : ℤ) :
    point x y 0 ∈ compactSlots M H ↔
      (x.natAbs≤465 ∧ y.natAbs≤400+M) ∨ ∃ s<17, CompactBand (narrowWidth M s) (H s) s x y := by
  have he (x y : ℤ) : (x,y) ∈ compactSupport M H ↔
      (x.natAbs≤465 ∧ y.natAbs≤400+M) ∨ ∃ s<17, CompactBand (narrowWidth M s) (H s) s x y := by
    simp only [compactSupport,List.mem_append,mem_central,List.mem_flatMap,List.mem_range,mem_compactStrip]
  have hp (x y : ℤ) : point x y 0 ∈ (compactSupport M H).map (fun (x,y) => point x y 0) ↔
      (x,y) ∈ compactSupport M H := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨v,w⟩,h,h'⟩
      have h₁ := congrFun h' 0
      have h₂ := congrFun h' 1
      simp [point] at h₁ h₂
      simpa only [h₁,h₂] using h
    · intro h
      exact ⟨(x,y),h,rfl⟩
  simp only [compactSlots,List.mem_cons,List.mem_filter,List.mem_dedup,decide_eq_true_eq,hp,he]
  constructor
  · rintro (h|⟨h,_⟩)
    · have h₁ := congrFun h 0
      have h₂ := congrFun h 1
      left
      simp [point] at h₁ h₂
      simp [h₁,h₂]
    · exact h
  · intro h
    by_cases hn : point x y 0 = 0
    · exact Or.inl hn
    · exact Or.inr ⟨h,hn⟩

private theorem cons_length_neZero {α : Type} (x : α) (xs : List α) :
    NeZero (x::xs).length := ⟨by simp⟩

instance (M : ℕ) (H : ℕ → ℕ) : NeZero (compactSlots M H).length :=
  cons_length_neZero (0 : Lattice 3) _

theorem validCompact (M : ℕ) (H : ℕ → ℕ) : SlotAssembly.Valid (compactSlots M H) := by
  refine ⟨rfl,by unfold compactSlots; exact List.mem_cons_self,?_,?_⟩
  · unfold compactSlots
    exact List.nodup_cons.mpr ⟨by simp, (List.nodup_dedup _).filter _⟩
  · intro v hv
    simp only [compactSlots,List.mem_cons,List.mem_filter,List.mem_dedup,List.mem_map] at hv
    rcases hv with rfl|⟨⟨⟨x,y⟩,_,rfl⟩,_⟩ <;> rfl

theorem compact_local (M : ℕ) (H : ℕ → ℕ) (x y : ℤ)
    (hx : x.natAbs≤465) (hy : y.natAbs≤400) : point x y 0 ∈ compactSlots M H :=
  (mem_compactSlots M H x y).mpr (Or.inl ⟨hx,hy.trans (Nat.le_add_right ..)⟩)

theorem compact_long (M : ℕ) (H : ℕ → ℕ) (s : ℕ) (hs : s<17) (x y : ℤ)
    (hx : x.natAbs≤radius (H s)) (hy : (y+s*x).natAbs≤narrowWidth M s)
    (hmod : ∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) : point x y 0 ∈ compactSlots M H :=
  (mem_compactSlots M H x y).mpr (Or.inr ⟨s,hs,hx,Or.inr ⟨hmod,hy⟩⟩)

private theorem center_mem_band (W H s : ℕ) (x : ℤ) (hx : x.natAbs≤radius H) :
    CompactBand W H s x (-(s:ℤ)*x) := by
  refine ⟨hx,Or.inl ?_⟩
  rw [show -(s:ℤ)*x+s*x=0 by ring]
  unfold Stair
  split <;> omega

private theorem band_columnPath (P : Lattice 3 → Prop) (W H s : ℕ)
    (hP : ∀ x y, CompactBand W H s x y → P (point x y 0))
    (x y : ℤ) (h : CompactBand W H s x y) :
    FacePath P (point x y 0) (point x (-(s:ℤ)*x) 0) := by
  apply FacePath.box3 _ (point x (min y (-(s:ℤ)*x)) 0) (point x (max y (-(s:ℤ)*x)) 0)
  · intro i; fin_cases i <;> simp [point]
  · intro i; fin_cases i <;> simp [point]
  · intro v hv
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    simp [point] at h0 h1 h2
    have hv' : v = point x (v 1) 0 := by ext i; fin_cases i <;> simp [point] <;> omega
    rw [hv']
    refine hP x _ ⟨h.1,?_⟩
    change _ ∨ _
    rcases h.2 with hst|⟨hm,hy⟩
    · left
      unfold Stair at *
      split_ifs at * <;> omega
    · exact Or.inr ⟨hm,by omega⟩

private theorem band_centerPath (P : Lattice 3 → Prop) (W H s : ℕ) (hW : s≤W)
    (hP : ∀ x y, CompactBand W H s x y → P (point x y 0))
    (x : ℤ) (hx : x.natAbs≤radius H) :
    FacePath P (point x (-(s:ℤ)*x) 0) 0 := by
  induction he : x.natAbs using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hz : x=0
    · subst x
      have hz' : point 0 0 0 = (0 : Lattice 3) := by ext i; fin_cases i <;> rfl
      simpa [hz'] using (Relation.ReflTransGen.refl (a:=(0:Lattice 3)) :
        FacePath P 0 0)
    let x' := if 0<x then x-1 else x+1
    have hlt : x'.natAbs<n := by dsimp [x']; split <;> omega
    have hx' : x'.natAbs≤radius H := by omega
    have hc : CompactBand W H s x' (-(s:ℤ)*x) := by
      refine ⟨hx',?_⟩
      by_cases hzero : x'=0
      · refine Or.inr ⟨⟨0,0,by decide,by simp [hzero]⟩,?_⟩
        have hu : s ≤ W := hW
        by_cases hp : 0<x
        · have hxx : x=1 := by simp [x',hp] at hzero; omega
          simpa [hxx,hzero] using hu
        · have hxx : x=-1 := by simp [x',hp] at hzero; omega
          simpa [hxx,hzero] using hu
      · left
        by_cases hp : 0<x
        · have hxp : 0≤x' := by simp [x',hp]; omega
          have hv : -(s:ℤ)*x+s*x'=-(s:ℤ) := by simp [x',hp]; ring
          rw [hv]; simp [Stair,not_lt.mpr hxp]
        · have hxn : x'<0 := by simp [x',hp] at *; omega
          have hv : -(s:ℤ)*x+s*x'=(s:ℤ) := by simp [x',hp]; ring
          rw [hv]; simp [Stair,hxn]
    have hadj : FaceAdjacent (point x (-(s:ℤ)*x) 0) (point x' (-(s:ℤ)*x) 0) := by
      refine ⟨0,?_⟩
      by_cases hp : 0<x
      · right; ext i; fin_cases i <;> simp [point,x',hp]
      · left; ext i; fin_cases i <;> simp [point,x',hp]
    exact (FacePath.step (hP _ _ (center_mem_band W H s x hx))
      (hP _ _ hc) hadj).trans
      ((band_columnPath P W H s hP x' _ hc).trans (ih _ hlt x' hx' rfl))

theorem pathCompact (M : ℕ) (H : ℕ → ℕ) (v : Lattice 3) (hv : v∈compactSlots M H) :
    FacePath {v | v∈compactSlots M H} v 0 := by
  have hz := (validCompact M H).2.2.2 v hv
  have he : point (v 0) (v 1) 0 = v := by ext i; fin_cases i <;> simp [point,hz]
  rw [←he] at hv ⊢
  rcases (mem_compactSlots M H _ _).mp hv with h | ⟨s,hs,h⟩
  · apply FacePath.box3 _ (point (-465) (-(400+M:ℕ)) 0) (point 465 (400+M:ℕ) 0)
    · intro i; fin_cases i <;> simp [point] <;> omega
    · intro i; fin_cases i <;> simp [point] <;> omega
    · intro w hw
      have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
      simp [point] at h0 h1 h2
      have hw' : point (w 0) (w 1) 0 = w := by ext i; fin_cases i <;> simp [point] <;> omega
      rw [←hw']
      exact (mem_compactSlots M H _ _).mpr (Or.inl ⟨by omega,by omega⟩)
  · have hP (x y : ℤ) (h : CompactBand (narrowWidth M s) (H s) s x y) :
        point x y 0 ∈ compactSlots M H := (mem_compactSlots M H x y).mpr (Or.inr ⟨s,hs,h⟩)
    exact (band_columnPath _ _ _ _ hP _ _ h).trans
      (band_centerPath _ _ _ _ (le_narrowWidth M s) hP _ h.1)

def compactCountCap (M : ℕ) (H : ℕ → ℕ) : ℕ :=
  (931*(2*(400+M)+1) + ((List.range 17).map fun s =>
    columnCount (H s)*(s+1)+7*((columnCount (H s)+200)/201)*(2*narrowWidth M s+1)).sum)+1

private theorem filtered_length_le {α : Type} [DecidableEq α] (a : α) (L : List α) :
    (a :: L.dedup.filter (· ≠ a)).length≤L.length+1 := by
  rw [List.length_cons]
  apply Nat.add_le_add_right
  apply (List.length_filter_le ..).trans
  rw [←List.card_toFinset]
  exact List.toFinset_card_le _

private theorem central_length (M H : ℕ) :
    (central M H).length = 931*(2*(400+M)+1) := by
  have h (w h : ℕ) :
      ((List.range w).flatMap fun (i : ℕ) =>
        (List.range h).map fun (j : ℕ) => ((i:ℤ)-465,(j:ℤ)-(400+M))).length = w*h := by
    simp [List.length_flatMap,List.map_const,List.sum_replicate]
  have hr : min (radius H) 465=465 := min_eq_right (by unfold radius; omega)
  unfold central
  rw [h,hr]

private theorem support_length_le (M : ℕ) (H : ℕ → ℕ) :
    (compactSupport M H).length+1≤compactCountCap M H := by
  unfold compactCountCap
  refine Nat.add_le_add_right ?_ 1
  rw [compactSupport,List.length_append,List.length_flatMap]
  rw [central_length]
  apply Nat.add_le_add_left
  generalize List.range 17 = xs
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    unfold compactStrip
    simp only [List.length_append,List.length_flatMap,List.length_map,stairOffsets,
      List.length_range]
    simpa using Nat.add_le_add_left (Nat.mul_le_mul_right (2*narrowWidth M s+1) (extraColumns_length (H s))) (columnCount (H s)*(s+1))

theorem length_leCompact (M : ℕ) (H : ℕ → ℕ) :
    (compactSlots M H).length≤compactCountCap M H := by
  let L : Tile 3 := (compactSupport M H).map fun (x,y) => point x y 0
  have hlo : (compactSlots M H).length ≤ L.length+1 := filtered_length_le (0 : Lattice 3) L
  have hlen : L.length=(compactSupport M H).length := List.length_map ..
  exact hlo.trans (hlen.symm ▸ support_length_le M H)

theorem length_leCompact_old (M : ℕ) (H : ℕ → ℕ) :
    (compactSlots M H).length ≤ countCapWith (narrowWidth M) H := by
  have hsub : (compactSlots M H).toFinset ⊆ (slotsWith (narrowWidth M) H).toFinset := by
    intro v hv
    have hh := List.mem_toFinset.mp hv
    have hz := (validCompact M H).2.2.2 v hh
    have he : point (v 0) (v 1) 0 = v := by ext i; fin_cases i <;> simp [point,hz]
    rw [←he] at hh ⊢
    apply List.mem_toFinset.mpr
    apply (mem_slotsWith _ _ _).mpr
    rcases (mem_compactSlots M H _ _).mp hh with ⟨hx,hy⟩|⟨s,hs,hx,hy⟩
    · exact ⟨0,by decide,rfl,by simp [point,radius]; omega,by simpa [point,narrowWidth] using
        (hy.trans (show 400+M ≤ 201*M+400 by omega))⟩
    · refine ⟨s,hs,rfl,hx,?_⟩
      rcases hy with h|⟨_,h⟩
      · apply Nat.le_trans _ (le_narrowWidth M s)
        change (v 1+(s:ℤ)*v 0).natAbs ≤ s
        unfold Stair at h
        split_ifs at h <;> omega
      · exact h
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (validWith (narrowWidth M) H).2.2.1,
    List.toFinset_card_of_nodup (validCompact M H).2.2.1] at hle
  exact hle.trans (length_leWith (narrowWidth M) H)


theorem compactSlots_primrec :
    Primrec (fun z : ℕ × List ℕ => compactSlots z.1 (fun s => z.2.getD s 0)) := by
  unfold compactSlots
  refine Primrec.list_cons.comp (Primrec.const 0) (filterList (dedup_primrec.comp ?_) (by fun_prop))
  apply mapList _ (by fun_prop)
  unfold compactSupport
  have hc : Primrec (fun z : ℕ × ℕ => central z.1 z.2) := by
    unfold central radius
    simp only [Nat.min_def]
    fun_prop
  have hH : Primrec (fun z : ℕ × List ℕ => z.2.getD 0 0) :=
    (Primrec.list_getD (0:ℕ)).comp Primrec.snd (Primrec.const 0)
  refine appendList (hc.comp (Primrec.fst.pair hH)) ?_
  apply flatMapList (Primrec.const (List.range 17))
  unfold compactStrip extraColumns stairOffsets column columnCount radius narrowWidth
  have h : Primrec (fun z : List ℕ × ℕ => z.1.getD z.2 0) :=
    (Primrec.list_getD 0).comp Primrec.fst Primrec.snd
  have hm : Primrec (fun x : ℤ => x%201) :=
    int_emod_nat_primrec.comp Primrec.id (Primrec.const 201)
  have hmax : ∀ a b : ℕ, max a b = a+(b-a) := by omega
  simp only [hmax]
  apply appendList <;> fun_prop

theorem compactUniformSlots_primrec :
    Primrec (fun z : ℕ × ℕ => compactSlots z.1 (fun _ => z.2)) := by
  have hrep : Primrec (fun z : ℕ × ℕ => List.replicate 17 z.2) := by
    rw [show (fun z : ℕ × ℕ => List.replicate 17 z.2) =
        fun z => (List.range 17).map (fun _ => z.2) by funext z; simp]
    exact mapList (Primrec.const _) (Primrec.snd.comp Primrec.fst)
  have h : Primrec (fun z : ℕ × ℕ => (z.1, List.replicate 17 z.2)) := Primrec.fst.pair hrep
  exact (compactSlots_primrec.comp h).of_eq (by
    intro z
    have he : (List.range 17).flatMap
        (fun s => compactStrip (narrowWidth z.1 s) ((List.replicate 17 z.2).getD s 0) s) =
        (List.range 17).flatMap (fun s => compactStrip (narrowWidth z.1 s) z.2 s) := by
      apply List.flatMap_congr
      intro s hs
      rw [List.getD_replicate _ (List.mem_range.mp hs)]
    unfold compactSlots compactSupport
    rw [he]
    simp only [Prod.fst, Prod.snd, List.getD_replicate _ (by decide : (0:ℕ)<17)])

def shearSlope (s : ℕ) : ℤ := (s:ℤ)-3

def stripSign (s : ℕ) : ℤ := if s<3 then -1 else 1

def shearWidth (M s : ℕ) : ℕ :=
  let t := (shearSlope s).natAbs
  max t (3*t-9) + if s=0 then 201*M else 0

theorem stripSign_mul (s : ℕ) : stripSign s * (shearSlope s).natAbs = shearSlope s := by
  unfold stripSign shearSlope
  split_ifs <;> simp only [neg_one_mul,one_mul] <;> omega

theorem stripSign_abs (s : ℕ) : (stripSign s).natAbs=1 := by
  unfold stripSign
  split <;> decide

theorem stripSign_sq (s : ℕ) : stripSign s * stripSign s=1 := by
  unfold stripSign
  split <;> decide

private def reflectSlot (s : ℕ) (v : Lattice 3) : Lattice 3 :=
  point (v 0) (stripSign s * v 1) (v 2)

private theorem reflect_adjacent (s : ℕ) {v w : Lattice 3} (h : FaceAdjacent v w) :
    FaceAdjacent (reflectSlot s v) (reflectSlot s w) := by
  have forward (v : Lattice 3) (i : Fin 3) :
      FaceAdjacent (reflectSlot s v) (reflectSlot s (v+Pi.single i 1)) := by
    refine ⟨i,?_⟩
    by_cases hs : s<3
    · fin_cases i
      · left
        ext j; fin_cases j <;> simp [reflectSlot,stripSign,hs,point,Pi.single_apply]
      · right
        ext j; fin_cases j <;> simp [reflectSlot,stripSign,hs,point,Pi.single_apply] <;> ring
      · left
        ext j; fin_cases j <;> simp [reflectSlot,stripSign,hs,point,Pi.single_apply]
    · left
      ext j; fin_cases j <;> simp [reflectSlot,stripSign,hs,point,Pi.single_apply]
  obtain ⟨i,hi|hi⟩ := h
  · rw [hi]
    exact forward v i
  · rw [hi]
    exact FacePath.adjacent_symm (forward w i)

private def shearSupport (M : ℕ) (H : ℕ → ℕ) : List (ℤ × ℤ) :=
  central M (H 0) ++ (List.range 17).flatMap fun s =>
    (compactStrip (shearWidth M s) (H s) (shearSlope s).natAbs).map fun (x,y) => (x,stripSign s*y)

def shearSlots (M : ℕ) (H : ℕ → ℕ) : Tile 3 :=
  0 :: ((shearSupport M H).map fun (x,y) => point x y 0).dedup.filter (· ≠ 0)

instance (M : ℕ) (H : ℕ → ℕ) : NeZero (shearSlots M H).length :=
  cons_length_neZero (0 : Lattice 3) _

theorem validShear (M : ℕ) (H : ℕ → ℕ) : SlotAssembly.Valid (shearSlots M H) := by
  refine ⟨rfl,by unfold shearSlots; exact List.mem_cons_self,?_,?_⟩
  · unfold shearSlots
    exact List.nodup_cons.mpr ⟨by simp,(List.nodup_dedup _).filter _⟩
  · intro v hv
    simp only [shearSlots,List.mem_cons,List.mem_filter,List.mem_dedup,List.mem_map] at hv
    rcases hv with rfl|⟨⟨⟨x,y⟩,_,rfl⟩,_⟩ <;> rfl

private theorem shear_of_support {M : ℕ} {H : ℕ → ℕ} {x y : ℤ}
    (h : (x,y)∈shearSupport M H) : point x y 0∈shearSlots M H := by
  by_cases hz : point x y 0=0
  · simp [shearSlots,hz]
  · simp only [shearSlots,List.mem_cons,List.mem_filter,List.mem_dedup,List.mem_map,decide_eq_true_eq]
    exact Or.inr ⟨⟨(x,y),h,rfl⟩,hz⟩

theorem shear_local (M : ℕ) (H : ℕ → ℕ) (x y : ℤ)
    (hx : x.natAbs≤465) (hy : y.natAbs≤400) : point x y 0∈shearSlots M H :=
  shear_of_support (List.mem_append_left _ ((mem_central M _ x y).mpr ⟨hx,by omega⟩))

private theorem reflect_band_mem (M : ℕ) (H : ℕ → ℕ) {s : ℕ} (hs : s<17) (x y : ℤ)
    (h : CompactBand (shearWidth M s) (H s) (shearSlope s).natAbs x y) :
    point x (stripSign s*y) 0∈shearSlots M H := by
  apply shear_of_support
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨s,List.mem_range.mpr hs,List.mem_map.mpr ⟨(x,y),?_,rfl⟩⟩
  exact (mem_compactStrip _ _ _ _ _).mpr h

theorem shear_long (M : ℕ) (H : ℕ → ℕ) (s : ℕ) (hs : s<17) (x y : ℤ)
    (hx : x.natAbs≤radius (H s)) (hy : (y+shearSlope s*x).natAbs≤shearWidth M s)
    (hmod : ∃ k c : ℤ, c.natAbs≤3 ∧ x=201*k+c) : point x y 0∈shearSlots M H := by
  have he := stripSign_sq s
  have hnorm : stripSign s*y+((shearSlope s).natAbs:ℤ)*x = stripSign s*(y+shearSlope s*x) := by
    have hsigma := stripSign_mul s
    linear_combination (stripSign s*x)*hsigma - (x*((shearSlope s).natAbs:ℤ))*he
  have hb : CompactBand (shearWidth M s) (H s) (shearSlope s).natAbs x (stripSign s*y) := by
    refine ⟨hx,Or.inr ⟨hmod,?_⟩⟩
    rw [hnorm,Int.natAbs_mul,stripSign_abs,one_mul]
    exact hy
  simpa only [←mul_assoc,he,one_mul] using reflect_band_mem M H hs x (stripSign s*y) hb

theorem pathShear (M : ℕ) (H : ℕ → ℕ) (v : Lattice 3) (hv : v∈shearSlots M H) :
    FacePath {u | u∈shearSlots M H} v 0 := by
  simp only [shearSlots,List.mem_cons,List.mem_filter,List.mem_dedup,List.mem_map] at hv
  rcases hv with rfl|⟨⟨⟨x,y⟩,h,rfl⟩,_⟩
  · exact Relation.ReflTransGen.refl
  rcases List.mem_append.mp h with h|h
  · have hc := (mem_central M _ x y).mp h
    apply FacePath.box3 _ (point (-465) (-(400+M:ℕ)) 0) (point 465 (400+M:ℕ) 0)
    · intro j; fin_cases j <;> simp [point] <;> omega
    · intro j; fin_cases j <;> simp [point] <;> omega
    · intro u hu
      have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
      simp [point] at h0 h1 h2
      have he : point (u 0) (u 1) 0=u := by ext j; fin_cases j <;> simp [point] <;> omega
      rw [←he]
      exact shear_of_support (List.mem_append_left _ ((mem_central M _ _ _).mpr ⟨by omega,by omega⟩))
  · obtain ⟨s,hs,hd⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,w⟩,hw,he⟩ := List.mem_map.mp hd
    have hx : u=x := congrArg Prod.fst he
    have hy : stripSign s*w=y := congrArg Prod.snd he
    subst x
    subst y
    have ht := List.mem_range.mp hs
    let t := (shearSlope s).natAbs
    have hb : CompactBand (shearWidth M s) (H s) t u w := (mem_compactStrip ..).mp hw
    let P (v : Lattice 3) := reflectSlot s v ∈ shearSlots M H
    have hP (x y : ℤ) (h : CompactBand (shearWidth M s) (H s) t x y) : P (point x y 0) :=
      reflect_band_mem M H ht x y h
    have hW : t≤shearWidth M s := (le_max_left ..).trans (Nat.le_add_right ..)
    have hpath := (band_columnPath P _ _ _ hP _ _ hb).trans
      (band_centerPath P _ _ _ hW hP u hb.1)
    have hr : reflectSlot s (0:Lattice 3)=0 := by ext j; fin_cases j <;> simp [reflectSlot,point]
    have hp' : FacePath {u | u∈shearSlots M H} (reflectSlot s (point u w 0)) (reflectSlot s 0) :=
      Relation.ReflTransGen.lift (reflectSlot s)
        (fun _ _ h => ⟨h.1,h.2.1,reflect_adjacent s h.2.2⟩) _ _ hpath
    have he : reflectSlot s (point u w 0)=point u (stripSign s*w) 0 := by
      ext j; fin_cases j <;> simp [reflectSlot,point]
    simpa only [hr,he] using hp'

def shearCountCap (M : ℕ) (H : ℕ → ℕ) : ℕ :=
  (931*(2*(400+M)+1) + ((List.range 17).map fun s =>
    columnCount (H s)*((shearSlope s).natAbs+1) +
      7*((columnCount (H s)+200)/201)*(2*shearWidth M s+1)).sum)+1

theorem length_shear (M : ℕ) (H : ℕ → ℕ) : (shearSlots M H).length≤shearCountCap M H := by
  apply (filtered_length_le ..).trans
  rw [List.length_map,shearSupport,List.length_append,central_length]
  unfold shearCountCap
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  rw [List.length_flatMap]
  generalize List.range 17 = xs
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_map] at ih ⊢
    refine Nat.add_le_add ?_ ih
    unfold compactStrip
    simp only [List.length_append,List.length_flatMap,List.length_map,stairOffsets,List.length_range]
    simpa using Nat.add_le_add_left (Nat.mul_le_mul_right (2*shearWidth M s+1) (extraColumns_length (H s)))
      (columnCount (H s)*((shearSlope s).natAbs+1))

theorem shearSlots_primrec :
    Primrec (fun z : ℕ × List ℕ => shearSlots z.1 (fun s => z.2.getD s 0)) := by
  unfold shearSlots
  refine Primrec.list_cons.comp (Primrec.const 0) (filterList (dedup_primrec.comp ?_) (by fun_prop))
  apply mapList _ (by fun_prop)
  unfold shearSupport
  have hc : Primrec (fun z : ℕ × ℕ => central z.1 z.2) := by
    unfold central radius
    simp only [Nat.min_def]
    fun_prop
  have hH : Primrec (fun z : ℕ × List ℕ => z.2.getD 0 0) :=
    (Primrec.list_getD (0:ℕ)).comp Primrec.snd (Primrec.const 0)
  refine appendList (hc.comp (Primrec.fst.pair hH)) ?_
  apply flatMapList (Primrec.const (List.range 17))
  apply mapList
  · unfold compactStrip extraColumns stairOffsets column columnCount radius shearWidth shearSlope
    have hm : Primrec (fun x : ℤ => x%201) :=
      int_emod_nat_primrec.comp Primrec.id (Primrec.const 201)
    have habs := natAbs_primrec
    have hmax : ∀ a b : ℕ, max a b = a+(b-a) := by omega
    simp only [hmax]
    apply appendList <;> fun_prop
  · unfold stripSign
    fun_prop

private theorem line_sum_le (f g : ℕ → ℕ) (L : List ℕ) (h : ∀ s∈L, f s≤g s) :
    (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun n hn => h _ (List.mem_cons_of_mem _ hn)))

theorem shearCount_le_compact (H : ℕ → ℕ) :
    3*shearCountCap 35 H ≤ 5*compactCountCap 35 H := by
  have h (s : ℕ) (hs : s∈List.range 17) :
      3*(columnCount (H s)*((shearSlope s).natAbs+1) +
        7*((columnCount (H s)+200)/201)*(2*shearWidth 35 s+1)) ≤
      5*(columnCount (H s)*(s+1) +
        7*((columnCount (H s)+200)/201)*(2*narrowWidth 35 s+1)) := by
    have hs' := List.mem_range.mp hs
    have hle : columnCount (H s) ≤ 201*((columnCount (H s)+200)/201) := by omega
    generalize columnCount (H s) = m at *
    generalize (m+200)/201 = e at *
    interval_cases s <;> norm_num [shearSlope,shearWidth,narrowWidth] <;> omega
  unfold shearCountCap compactCountCap
  have hs := line_sum_le _ _ _ h
  simp only [List.sum_map_mul_left] at hs
  omega

theorem shearCount_le_narrow (H : ℕ → ℕ) :
    3*shearCountCap 35 H ≤ 5*countCapWith (narrowWidth 35) H := by
  let center := 931*(2*(400+35)+1)+1
  have h (s : ℕ) (hs : s∈List.range 17) :
      3*((if s=0 then center else 0) +
        (columnCount (H s)*((shearSlope s).natAbs+1) +
          7*((columnCount (H s)+200)/201)*(2*shearWidth 35 s+1))) ≤
      5*(columnCount (H s)*(2*narrowWidth 35 s+1)) := by
    have hs' := List.mem_range.mp hs
    have hle : 201*((columnCount (H s)+200)/201) ≤ columnCount (H s)+200 := by omega
    have hm : 931≤columnCount (H s) := by unfold columnCount radius; omega
    generalize columnCount (H s) = m at *
    generalize (m+200)/201 = e at *
    interval_cases s <;> norm_num [shearSlope,shearWidth,narrowWidth,center] <;> omega
  unfold shearCountCap countCapWith
  have hs := line_sum_le _ _ _ h
  simp only [List.sum_map_mul_left,List.sum_map_add] at hs
  have hzero : ((List.range 17).map (fun s : ℕ => if s=0 then center else 0)).sum = center := by
    decide
  rw [hzero] at hs
  simp only [columnCount,List.sum_map_add] at hs ⊢
  dsimp [center] at hs
  omega

end
end TranslationTiling.Rails.Strips
