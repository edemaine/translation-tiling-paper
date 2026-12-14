import TranslationTiling.Rails.ThinAssembly

/-! A connected shell with a folded vertical rail and planar ports at selected heights. -/

namespace TranslationTiling.Rails.SparseAssembly

open Compiler.Effective
open Thin (axis Cut Padded coordinates_eq cut_iff rect_iff shape_mem_iff modified_of_not_cut
  tip fixed_mem outer_mem tip_mem fundamental rigidity)
open FourLayer (gridMap Rect)
open scoped Classical

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

variable (X : Tile 3) (B W H : ℕ) (c : Lattice 3 → ℕ)
variable [NeZero X.length]
variable (hX : SlotAssembly.Valid X) (hw : 3≤W) (hh : 3≤H)
local notation "scale" => Thin.scales W H
local notation "S" => Thin.Shape W H (slotCode X) c
private def micro (w h : ℕ) (color : Lattice 3 → ℕ) (j : ℕ) (r : Lattice 3) : Prop :=
  Rect (Thin.scales w h) r ∧ color (Thin.block r)=j ∧ ¬Cut w h r

local notation "M" => micro W H c

private def shapeList : Tile 3 :=
  (List.range (2*W)).flatMap fun (x : ℕ) => (List.range (2*H)).flatMap fun (y : ℕ) =>
    [Thin.modified W H (slotCode X) c (point x y 0),
      Thin.modified W H (slotCode X) c (point x y 1)]

private theorem shapeList_mem {v : Lattice 3} : v∈shapeList X W H c ↔ v∈S := by
  simp only [shapeList,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false,
    shape_mem_iff]
  constructor
  · rintro ⟨x,hx,y,hy,he|he⟩
    all_goals
      refine ⟨_,rect_iff.mpr ?_,he⟩
      simp
      omega
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩ := rect_iff.mp hr
    refine ⟨(r 0).toNat,by omega,(r 1).toNat,by omega,?_⟩
    have e : r=point (r 0).toNat (r 1).toNat (r 2) := by
      rw [coordinates_eq]
      simp [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
    have hz₁ : r 2=0 ∨ r 2=1 := by omega
    rcases hz₁ with h|h
    · exact Or.inl (congrArg (Thin.modified W H (slotCode X) c) (h ▸ e))
    · exact Or.inr (congrArg (Thin.modified W H (slotCode X) c) (h ▸ e))

def assemble (E : Tile 3) : Tile 3 :=
  (E.dedup.flatMap fun u => (shapeList X W H c).map fun v => gridMap scale u+v).dedup

theorem mem_assemble (E : Tile 3) (v : Lattice 3) :
    v∈assemble X W H c E ↔ ∃ u∈E, ∃ r∈S, v=gridMap scale u+r := by
  simp only [assemble,List.mem_dedup,List.mem_flatMap,List.mem_map,shapeList_mem,eq_comm]

theorem length_le (E : Tile 3) : (assemble X W H c E).length≤E.dedup.length*(8*W*H) := by
  have hs : (shapeList X W H c).length=8*W*H := by
    simp only [shapeList,List.length_flatMap,List.length_cons,List.length_nil,List.map_const',
      List.sum_replicate,List.length_range]
    ring
  exact (List.Sublist.length_le (List.dedup_sublist _)).trans_eq (by
    simp only [assemble,List.length_flatMap,List.length_map,hs,List.map_const',List.sum_replicate]
    rfl)

variable (hpad : ∀ r, Rect (Thin.scales W H) r → Padded W H r → c (Thin.block r)=0)

include hX hw hh hpad in
theorem correct (E : Tile 3) :
    TranslationTiling.Tiles (assemble X W H c E) ↔ TranslationTiling.Tiles E := by
  have he : {v | v∈assemble X W H c E}=Assembly (gridMap scale) {u | u∈E} S := by
    ext v
    exact mem_assemble X W H c E v
  change (∃ C,ExactTiling C {v | v∈assemble X W H c E}) ↔ _
  rw [he]
  apply (shell_assembly_iff _ (FourLayer.gridMap_injective (Thin.scales_pos hw hh)) _ _
    (fundamental hw hh _ _) ?_).symm
  intro A hA
  exact rigidity hw hh _ _ (SlotAssembly.slot_zero X hX) hpad A hA

private theorem micro_mem {j : ℕ} {r : Lattice 3} (hr : M j r) :
    gridMap scale (slotCode X j)+r∈S := by
  obtain ⟨hb,hc,hd⟩ := hr
  exact shape_mem_iff.mpr ⟨r,hb,by rw [modified_of_not_cut hd,Thin.relocate,hc]⟩

variable
    (hused : ∀ r j, micro W H c j r → Rails.Used X.length (B+1) j)
    (hfib : ∀ j r t, micro W H c j r → micro W H c j t → FacePath (micro W H c j) r t)
    (hseam : ∀ i j, Rails.Used X.length (B+1) i → Rails.Used X.length (B+1) j →
      ∀ k : Fin 3, slotCode X j=slotCode X i+axis k →
      ∃ r t, micro W H c i r ∧ micro W H c j t ∧ r+axis k=gridMap (Thin.scales W H) (axis k)+t)

include hfib in
private theorem within_micro {j : ℕ} {r t : Lattice 3} (hr : M j r) (ht : M j t) :
    FacePath S (gridMap scale (slotCode X j)+r) (gridMap scale (slotCode X j)+t) := by
  apply Relation.ReflTransGen.lift (fun r => gridMap scale (slotCode X j)+r) _ r t (hfib j r t hr ht)
  intro u v huv
  exact ⟨micro_mem X W H c huv.1,micro_mem X W H c huv.2.1,Kim.adjacent_add_left _ huv.2.2⟩

def At (j : ℕ) (v : Lattice 3) : Prop :=
  (∃ r, M j r ∧ v=gridMap scale (slotCode X j)+r) ∨
    j=0 ∧ ((∃ i, v=tip i) ∨ ∃ i : Fin 3, i≠2 ∧ v=tip i+axis i)

private theorem shape_at {v : Lattice 3} (hv : v∈S) : ∃ j, At X W H c j v := by
  obtain ⟨r,hr,he⟩ := shape_mem_iff.mp hv
  unfold Thin.modified at he
  split_ifs at he with h0 h1 h2 h3 h4
  · exact ⟨0,Or.inr ⟨rfl,Or.inl ⟨0,he⟩⟩⟩
  · exact ⟨0,Or.inr ⟨rfl,Or.inl ⟨1,he⟩⟩⟩
  · exact ⟨0,Or.inr ⟨rfl,Or.inl ⟨2,he⟩⟩⟩
  · exact ⟨0,Or.inr ⟨rfl,Or.inr ⟨0,by decide,he⟩⟩⟩
  · exact ⟨0,Or.inr ⟨rfl,Or.inr ⟨1,by decide,he⟩⟩⟩
  · have h : ¬Cut W H r := by
      rintro (⟨i,hi⟩|hi|hi)
      · fin_cases i <;> contradiction
      · contradiction
      · contradiction
    exact ⟨c (Thin.block r),Or.inl ⟨r,⟨hr,rfl,h⟩,he⟩⟩

include hused in
private theorem used_at {j : ℕ} {v : Lattice 3} (h : At X W H c j v) : Rails.Used X.length (B+1) j := by
  rcases h with ⟨r,hr,_⟩ | ⟨rfl,_⟩
  · exact hused r j hr
  · exact Or.inl (NeZero.pos X.length)

include hX hw hh hpad in
private theorem attach_bump {i : Fin 3} :
    ∃ r, M 0 r ∧ FacePath S (tip i) r ∧
      (i≠2 → FacePath S (tip i+axis i) r) := by
  let r := ![point 0 1 0,point 1 0 0,point 1 1 0] i
  have hr : FourLayer.Rect scale r ∧ Padded W H r ∧ ¬Cut W H r := by
    have hx : 0 ≤ r 0 ∧ r 0 ≤ 1 := by fin_cases i <;> decide
    have hy : 0 ≤ r 1 ∧ r 1 ≤ 1 := by fin_cases i <;> decide
    have hz : r 2=0 := by fin_cases i <;> rfl
    rw [rect_iff,Padded,cut_iff]
    omega
  have hr' : M 0 r := ⟨hr.1,hpad r hr.1 hr.2.1,hr.2.2⟩
  have hmem := fixed_mem (slotCode X) c (SlotAssembly.slot_zero X hX)
    hpad hr.1 hr.2.1 hr.2.2
  have ht := tip_mem hw hh (slotCode X) c i
  by_cases hi : i=2
  · refine ⟨r,hr',FacePath.step ht hmem ⟨i,Or.inl ?_⟩,fun h => (h hi).elim⟩
    simp [r,hi,coordinates_eq,tip,axis]
  · have ho := outer_mem hw hh (slotCode X) c i hi
    have hp : FacePath S (tip i+axis i) r :=
      FacePath.step ho hmem ⟨i,Or.inl (by
        fin_cases i <;> (try contradiction) <;> simp [r,coordinates_eq,tip,axis])⟩
    exact ⟨r,hr',(FacePath.step ht ho ⟨i,Or.inl rfl⟩).trans hp,fun _ => hp⟩

include hX hw hh hpad in
private theorem attach_at {j : ℕ} {v : Lattice 3} (h : At X W H c j v) :
    ∃ r, M j r ∧ FacePath S v (gridMap scale (slotCode X j)+r) := by
  rcases h with ⟨r,hr,rfl⟩ | ⟨rfl,⟨i,rfl⟩|⟨i,hi,rfl⟩⟩
  · exact ⟨r,hr,.refl⟩
  · obtain ⟨r,hr,hp,_⟩ := attach_bump X W H c hX hw hh hpad (i:=i)
    exact ⟨r,hr,by simpa [SlotAssembly.slot_zero X hX] using hp⟩
  · obtain ⟨r,hr,_,hp⟩ := attach_bump X W H c hX hw hh hpad (i:=i)
    exact ⟨r,hr,by simpa [SlotAssembly.slot_zero X hX] using hp hi⟩

include hX hw hh hpad hfib in
private theorem within_at {j : ℕ} {u v : Lattice 3} (hu : At X W H c j u) (hv : At X W H c j v) :
    FacePath S u v := by
  obtain ⟨r,hr,hu'⟩ := attach_at X W H c hX hw hh hpad hu
  obtain ⟨t,ht,hv'⟩ := attach_at X W H c hX hw hh hpad hv
  exact hu'.trans ((within_micro X W H c hfib hr ht).trans hv'.reverse)

include hX hw hh hpad hfib hseam in
private theorem edge {i j : ℕ} (hi : Rails.Used X.length (B+1) i) (hj : Rails.Used X.length (B+1) j)
    (k : Fin 3) (he : slotCode X j=slotCode X i+axis k)
    {u v : Lattice 3} (hu : At X W H c i u) (hv : At X W H c j v) : FacePath S u v := by
  obtain ⟨r,t,hr,ht,hab⟩ := hseam _ _ hi hj k he
  have hr' : At X W H c i (gridMap scale (slotCode X i)+r) := Or.inl ⟨r,hr,rfl⟩
  have ht' : At X W H c j (gridMap scale (slotCode X j)+t) := Or.inl ⟨t,ht,rfl⟩
  have adj : FaceAdjacent (gridMap scale (slotCode X i)+r) (gridMap scale (slotCode X j)+t) := by
    refine ⟨k,Or.inl ?_⟩
    change _ = (gridMap scale (slotCode X i)+r)+axis k
    rw [he,map_add]
    calc
      _ = gridMap scale (slotCode X i)+(gridMap scale (axis k)+t) := by abel
      _ = _ := by rw [←hab]; abel
  exact (within_at X W H c hX hw hh hpad hfib hu hr').trans
    ((FacePath.step (micro_mem X W H c hr) (micro_mem X W H c ht) adj).trans (within_at X W H c hX hw hh hpad hfib ht' hv))

include hX hw hh hpad hfib hseam hused in
private theorem shell_connected
    (hconn : ∀ v∈X, FacePath {v | v∈X} v 0) :
    ∀ u∈S, ∀ v∈S, FacePath S u v := by
  have route {u₀ v₀ : Lattice 3} (h : FacePath (fun v => ∃ k, Rails.Used X.length (B+1) k ∧ slotCode X k=v) u₀ v₀) :
      ∀ i j, Rails.Used X.length (B+1) i → Rails.Used X.length (B+1) j → slotCode X i=u₀ → slotCode X j=v₀ →
        ∀ u v, At X W H c i u → At X W H c j v → FacePath S u v := by
    induction h with
    | refl =>
      intro i j hi hj hc hd u v hu hv
      have h := SlotAssembly.slot_injective X hX (B+1) i j hi hj (hc.trans hd.symm)
      subst j
      exact within_at X W H c hX hw hh hpad hfib hu hv
    | @tail u₀ v₀ _ hcd ih =>
      intro i j hi hj hc hd u v hu hv
      obtain ⟨m,hm,hm'⟩ := hcd.1
      obtain ⟨k,he|he⟩ := hcd.2.2
      · have hdir : slotCode X j=slotCode X m+axis k := by rw [hm',hd]; exact he
        obtain ⟨r,_,hr,_,_⟩ := hseam _ _ hm hj k hdir
        have hr' : At X W H c m (gridMap scale (slotCode X m)+r) := Or.inl ⟨r,hr,rfl⟩
        exact (ih i m hi hm hc hm' u _ hu hr').trans (edge X B W H c hX hw hh hpad hfib hseam hm hj k hdir hr' hv)
      · have hdir : slotCode X m=slotCode X j+axis k := by rw [hm',hd]; exact he
        obtain ⟨_,r,_,hr,_⟩ := hseam _ _ hj hm k hdir
        have hr' : At X W H c m (gridMap scale (slotCode X m)+r) := Or.inl ⟨r,hr,rfl⟩
        exact (ih i m hi hm hc hm' u _ hu hr').trans ((edge X B W H c hX hw hh hpad hfib hseam hj hm k hdir hv hr').reverse)
  intro u hu v hv
  obtain ⟨i,hi⟩ := shape_at X W H c hu
  obtain ⟨j,hj⟩ := shape_at X W H c hv
  have hi' := used_at X B W H c hused hi
  have hj' := used_at X B W H c hused hj
  exact route (SlotAssembly.slot_path X hX B hconn i j hi' hj') i j hi' hj' rfl rfl u v hi hj


/-- Nonvertical slot connections use designated heights. -/
def LocalHop (X : Tile 3) [NeZero X.length] (B : ℕ) (J : Set ℕ) (u v : Lattice 3) : Prop :=
  SlotAssembly.Hop X B u v ∧ ((u 0=v 0 ∧ u 1=v 1) ∨ (v 2-u 2).natAbs∈J)

theorem LocalHop.symm {X : Tile 3} [NeZero X.length] {B : ℕ} {J : Set ℕ}
    {u v : Lattice 3} (h : LocalHop X B J u v) : LocalHop X B J v u := by
  refine ⟨h.1.symm,?_⟩
  rcases h.2 with ⟨hx,hy⟩ | hz
  · exact Or.inl ⟨hx.symm,hy.symm⟩
  · right
    rwa [← neg_sub,Int.natAbs_neg]

variable (J : Set ℕ) (hinternal : ∀ k j : ℕ, k≤B → j<X.length → (j=0 ∨ k∈J) →
  ∃ r t, micro W H c (railLabel X.length k) r ∧ micro W H c j t ∧ t=r+axis 2)
include hX hinternal in
private theorem contact {u v : Lattice 3} (h : LocalHop X B J u v) :
    ∃ r∈S, ∃ t∈S, FaceAdjacent (gridMap scale u+r) (gridMap scale v+t) := by
  have forward (u v : Lattice 3) (h : LocalHop X B J u v) (hle : u 2≤v 2) :
      ∃ r∈S, ∃ t∈S, FaceAdjacent (gridMap scale u+r) (gridMap scale v+t) := by
    obtain ⟨j,hj⟩ := (FourLayer.mem_range_slots X _).mpr h.1.2.1
    let k := (v 2-u 2).toNat
    have hk : k<B+1 := by have := h.1.1; dsimp [k]; omega
    have he : u+slotCode X (Rails.railLabel X.length k)=v+slotCode X j.val := by
      rw [SlotAssembly.slot_rail X hX,SlotAssembly.slot_small X hX,hj,coordinates_eq]
      simp [k]
      omega
    have huse : j.val=0 ∨ k∈J := by
      rcases h.2 with ⟨hx,hy⟩ | hz
      · left
        have hzero : FourLayer.slots X j=FourLayer.slots X ⟨0,NeZero.pos _⟩ := by
          rw [← SlotAssembly.slot_small X hX ⟨0,NeZero.pos _⟩,SlotAssembly.slot_zero X hX,hj,coordinates_eq]
          simp [hx,hy]
        exact congrArg Fin.val ((FourLayer.slots_injective X (SlotAssembly.required X hX)) hzero)
      · right
        convert hz using 1
        dsimp [k]
        omega
    obtain ⟨r,t,hr,ht,hab⟩ := hinternal k j.val (by omega) j.isLt huse
    refine ⟨_,micro_mem X W H c hr,_,micro_mem X W H c ht,2,Or.inl ?_⟩
    change _ = _ + axis 2
    have eq := congrArg (gridMap scale) he
    rw [map_add,map_add] at eq
    rw [hab]
    calc
      _ = (gridMap scale v+gridMap scale (slotCode X j.val))+r+axis 2 := by abel
      _ = _ := by rw [←eq]; abel
  by_cases hle : u 2≤v 2
  · exact forward u v h hle
  · obtain ⟨r,hr,t,ht,he⟩ := forward v u h.symm (by omega)
    exact ⟨t,ht,r,hr,FacePath.adjacent_symm he⟩

include hX hw hh hpad hused hfib hseam hinternal in
theorem connected (E : Tile 3)
    (hc : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hE : ∀ u∈E, ∀ v∈E, Relation.ReflTransGen
      (fun u v => u∈E ∧ v∈E ∧ LocalHop X B J u v) u v) :
    FaceConnected (assemble X W H c E) := by
  intro x hx y hy
  obtain ⟨u,hu,r,hr,rfl⟩ := (mem_assemble X W H c E x).mp hx
  obtain ⟨v,hv,t,ht,rfl⟩ := (mem_assemble X W H c E y).mp hy
  have within (w : Lattice 3) (hwE : w∈E) (u₀ v₀ : Lattice 3) (hu₀ : u₀∈S) (hv₀ : v₀∈S) :
      FacePath {x | x∈assemble X W H c E} (gridMap scale w+u₀) (gridMap scale w+v₀) := by
    apply Relation.ReflTransGen.lift (fun z => gridMap scale w+z) _ u₀ v₀
      (shell_connected X B W H c hX hw hh hpad hused hfib hseam hc u₀ hu₀ v₀ hv₀)
    intro x₀ y₀ hcd
    exact ⟨(mem_assemble X W H c E _).mpr ⟨w,hwE,x₀,hcd.1,rfl⟩,
      (mem_assemble X W H c E _).mpr ⟨w,hwE,y₀,hcd.2.1,rfl⟩,Kim.adjacent_add_left _ hcd.2.2⟩
  have route (w : Lattice 3) (hw : w∈E)
      (h : Relation.ReflTransGen (fun u v => u∈E ∧ v∈E ∧ LocalHop X B J u v) u w) :
      ∀ d∈S, FacePath {x | x∈assemble X W H c E} (gridMap scale u+r) (gridMap scale w+d) := by
    induction h with
    | refl => exact fun d hd => within u hu r d hr hd
    | @tail w w' h hstep ih =>
      intro d hd
      obtain ⟨x₀,hc',e,he,hface⟩ := contact X B W H c hX J hinternal hstep.2.2
      exact (ih hstep.1 x₀ hc').trans ((FacePath.step
        ((mem_assemble X W H c E _).mpr ⟨w,hstep.1,x₀,hc',rfl⟩)
        ((mem_assemble X W H c E _).mpr ⟨w',hstep.2.1,e,he,rfl⟩) hface).trans
        (within w' hstep.2.1 e d he hd))
  exact route v hv (hE u hu v hv) t ht


end
end TranslationTiling.Rails.SparseAssembly



namespace TranslationTiling.Rails.SparseMicro
open Thin (axis block core_x core_y core_z block_x block_y block_z block_core
  coordinates_eq Cut Padded cut_iff rect_iff core_safe point_coord_x point_coord_y point_coord_z)
open scoped Classical
noncomputable section

def Fiber (w h : ℕ) (c : Lattice 3 → ℕ) (j : ℕ) (v : Lattice 3) : Prop :=
  (∀ i : Fin 3, 0≤v i ∧ v i<(![(w:ℤ),(h:ℤ),2] : Lattice 3) i) ∧ c v=j

theorem block_rect_iff {w h : ℕ} {v : Lattice 3} :
    FourLayer.Rect (Thin.scales w h) v ↔
      ∀ j : Fin 3, 0≤Thin.block v j ∧
        Thin.block v j<(![(w:ℤ),(h:ℤ),2] : Lattice 3) j := by
  rw [rect_iff]
  constructor
  · intro hr i
    fin_cases i
    · change 0≤v 0/2 ∧ v 0/2<(w:ℤ); omega
    · change 0≤v 1/2 ∧ v 1/2<(h:ℤ); omega
    · exact hr.2.2
  · intro hr
    have h₀ := hr 0
    have h₁ := hr 1
    have h₂ := hr 2
    change 0≤v 0/2 ∧ v 0/2<(w:ℤ) at h₀
    change 0≤v 1/2 ∧ v 1/2<(h:ℤ) at h₁
    change 0≤v 2 ∧ v 2<2 at h₂
    omega

def MicroFiber (w h : ℕ) (c : Lattice 3 → ℕ) (j : ℕ) (v : Lattice 3) : Prop :=
  Fiber w h c j (Thin.block v) ∧ ¬ Cut w h v

theorem micro_iff {w h : ℕ} {c : Lattice 3 → ℕ} {j : ℕ} {v : Lattice 3} :
    MicroFiber w h c j v ↔ FourLayer.Rect (Thin.scales w h) v ∧
      c (Thin.block v)=j ∧ ¬ Cut w h v := by
  unfold MicroFiber Fiber
  rw [block_rect_iff]
  exact and_assoc

theorem micro_core {w h : ℕ} {c : Lattice 3 → ℕ} {j : ℕ} {v : Lattice 3}
    (hv : Fiber w h c j v) : MicroFiber w h c j (Thin.core v) :=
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

theorem to_core {w h : ℕ} {c : Lattice 3 → ℕ} {j : ℕ} {v : Lattice 3}
    (hv : MicroFiber w h c j v) :
    FacePath (MicroFiber w h c j) v (Thin.core (Thin.block v)) := by
  let u := point (2*(v 0/2)) (v 1) (v 2)
  have hu : Thin.block u=Thin.block v := by rw [coordinates_eq]; simp [u]
  have hsafe : ¬ Cut w h u := by
    intro hc
    apply hv.2
    rw [cut_iff] at hc ⊢
    simp only [u,point_coord_x,point_coord_y,point_coord_z] at hc
    omega
  have hp : MicroFiber w h c j u := ⟨hu.symm ▸ hv.1,hsafe⟩
  have hstep : u = v+axis 0 (-(v 0%2)) := by
    rw [coordinates_eq]
    simp [u,axis]
    omega
  have hstep' : Thin.core (Thin.block v)=u+axis 1 (-(v 1%2)) := by
    rw [coordinates_eq]
    simp [u,axis]
    omega
  exact (path_of_delta _ hv hp 0 _ (by omega) hstep).trans
    (path_of_delta _ hp (micro_core hv.1) 1 _ (by omega) hstep')

private theorem lifted_step {w h : ℕ} {c : Lattice 3 → ℕ} {j : ℕ}
    {u v : Lattice 3} (hpad : ∀ r, FourLayer.Rect (Thin.scales w h) r → Padded w h r → c (Thin.block r)=0) (hu : Fiber w h c j u) (hv : Fiber w h c j v)
    (i : Fin 3) (he : v=u+axis i) :
    FacePath (MicroFiber w h c j) (Thin.core u) (Thin.core v) := by
  let C := MicroFiber w h c j
  by_cases hz : i=2
  · subst i
    apply path_of_delta C (micro_core hu) (micro_core hv) 2 1 (by simp)
    rw [he,coordinates_eq]
    simp [axis]
  have hvcore : Thin.core v=Thin.core u+axis i+axis i := by
    rw [he,coordinates_eq]
    fin_cases i <;> (try contradiction) <;> simp [axis] <;> omega
  let t := Thin.core u+axis i
  have hblock : Thin.block t=u := by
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
    have huc : Padded w h (Thin.core u) := by
      rcases hcase with h'|h' <;> simp only [Padded,core_x,core_y] <;> omega
    have hut : Padded w h (Thin.core u+axis 2) := by
      simpa only [Padded,Pi.add_apply,core_x,core_y,show axis 2 1 0=0 by decide,
        show axis 2 1 1=0 by decide,add_zero] using huc
    have hvt : Padded w h (Thin.core v+axis 2) := by
      rw [he]
      rcases hcase with ⟨rfl,hu₀,hu₁,_⟩|⟨rfl,hu₀,hu₁,_⟩ <;> simp [Padded,axis,hu₀,hu₁] <;> omega
    have htt : Padded w h (t+axis 2) := by
      rcases hcase with ⟨rfl,hu₀,hu₁,_⟩|⟨rfl,hu₀,hu₁,_⟩ <;>
        simp [t,Padded,axis,hu₀,hu₁] <;> omega
    have hrt : FourLayer.Rect (Thin.scales w h) (Thin.core u) :=
      (micro_iff.mp (micro_core hu)).1
    have hj : j=0 := by
      rw [←hu.2]
      simpa using hpad (Thin.core u) hrt huc
    subst j
    have upper (r : Lattice 3) (hr : FourLayer.Rect (Thin.scales w h) r) (hz : r 2=0)
        (hp : Padded w h (r+axis 2)) (hs : ¬ (r 0=1 ∧ r 1=1)) :
        MicroFiber w h c 0 (r+axis 2) := by
      have hh : FourLayer.Rect (Thin.scales w h) (r+axis 2) := by
        rw [rect_iff] at hr ⊢
        simp [axis,hz,hr]
      exact micro_iff.mpr ⟨hh,hpad _ hh hp,
        by simp [cut_iff,axis,hz,hs]⟩
    have ht0 : FourLayer.Rect (Thin.scales w h) t := block_rect_iff.mpr (hblock ▸ hu.1)
    have htz : t 2=0 := by simp [t,axis,Pi.single_apply,hz,Ne.symm hz,hu0]
    have up₁ := upper (Thin.core u) hrt hu0 hut (by simp; omega)
    have up₂ := upper t ht0 htz htt (by fin_cases i <;> (try contradiction) <;> simp [t,axis] <;> omega)
    have up₃ := upper (Thin.core v) (micro_iff.mp (micro_core hv)).1 hv0 hvt (by simp; omega)
    have p₀ := path_of_delta C (micro_core hu) up₁ 2 1 (by simp) rfl
    have p₁ := path_of_delta C up₁ up₂ i 1 (by simp) (by dsimp [t]; abel)
    have p₂ := path_of_delta C up₂ up₃ i 1 (by simp) (by rw [hvcore]; dsimp [t]; abel)
    have p₃ := path_of_delta C (micro_core hv) up₃ 2 1 (by simp) rfl
    exact p₀.trans (p₁.trans (p₂.trans p₃.reverse))
  · have ht : C t := ⟨hblock.symm ▸ hu,hc⟩
    exact (path_of_delta C (micro_core hu) ht i 1 (by simp) rfl).trans
      (path_of_delta C ht (micro_core hv) i 1 (by simp) hvcore)

theorem lift_path {w h : ℕ} {c : Lattice 3 → ℕ} {j : ℕ}
    (hpad : ∀ r, FourLayer.Rect (Thin.scales w h) r → Padded w h r → c (Thin.block r)=0) {u v : Lattice 3} (hp : FacePath (Fiber w h c j) u v) :
    FacePath (MicroFiber w h c j) (Thin.core u) (Thin.core v) := by
  induction hp with
  | refl => exact .refl
  | @tail x y _ hh ih =>
    obtain ⟨hx,hy,i,he|he⟩ := hh
    · exact ih.trans (lifted_step hpad hx hy i he)
    · exact ih.trans (lifted_step hpad hy hx i he).reverse

/-- Connected coarse color fibers give connected uncut microfibers. -/
theorem microfiber_connected {w h : ℕ} {c : Lattice 3 → ℕ}
    (hpad : ∀ r, FourLayer.Rect (Thin.scales w h) r → Padded w h r → c (Thin.block r)=0)
    (hpath : ∀ j u v, Fiber w h c j u → Fiber w h c j v → FacePath (Fiber w h c j) u v)
    {j : ℕ} {u v : Lattice 3} (hu : MicroFiber w h c j u) (hv : MicroFiber w h c j v) :
    FacePath (MicroFiber w h c j) u v :=
  (to_core hu).trans ((lift_path hpad (hpath j _ _ hu.1 hv.1)).trans (to_core hv).reverse)

end
end TranslationTiling.Rails.SparseMicro

namespace TranslationTiling.Rails.LeftArray

open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable (a b : ℕ) [NeZero a] [NeZero b]

def LeftFiber (p q : Equiv.Perm (Fin a)) (i : ℕ) (v : Lattice 3) : Prop :=
  Rails.Fiber a b p q i v ∧ v 0<3*(a:ℤ)+2

private theorem left_fiber_point (p q : Equiv.Perm (Fin a)) (x y z : ℤ) (i : ℕ)
    (hx : 0≤x ∧ x<(lengthX a b:ℤ)) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (hz : 0≤z ∧ z≤1) (hl : x<3*(a:ℤ)+2) (hc : color a b p q (point x y z)=i) :
    LeftFiber a b p q i (point x y z) :=
  ⟨fiber_point a b p q x y z i hx hy hz hc,hl⟩

private theorem left_axis_x (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z c : ℤ)
    (h : ∀ t, min x c≤t → t≤max x c → LeftFiber a b p q i (point t y z)) :
    FacePath (LeftFiber a b p q i) (point x y z) (point c y z) := by
  have hh := FacePath.axis (LeftFiber a b p q i) (point x y z) 0 c (by
    intro t ht hu
    have he : Function.update (point x y z) 0 t=point t y z := by
      ext k; fin_cases k <;> simp [point]
    rw [he]
    exact h t ht hu)
  convert hh using 1 <;> ext k <;> fin_cases k <;> simp [point]

private theorem left_axis_y (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z c : ℤ)
    (h : ∀ t, min y c≤t → t≤max y c → LeftFiber a b p q i (point x t z)) :
    FacePath (LeftFiber a b p q i) (point x y z) (point x c z) := by
  have hh := FacePath.axis (LeftFiber a b p q i) (point x y z) 1 c (by
    intro t ht hu
    have he : Function.update (point x y z) 1 t=point x t z := by
      ext k; fin_cases k <;> simp [point]
    rw [he]
    exact h t ht hu)
  convert hh using 1 <;> ext k <;> fin_cases k <;> simp [point]

private theorem left_step_z (p q : Equiv.Perm (Fin a)) (i : ℕ) (x y z : ℤ)
    (h : LeftFiber a b p q i (point x y z)) (h' : LeftFiber a b p q i (point x y (z+1))) :
    FacePath (LeftFiber a b p q i) (point x y z) (point x y (z+1)) := by
  apply FacePath.step h h'
  refine ⟨2,Or.inl ?_⟩
  ext k; fin_cases k <;> simp [point]

private theorem fixed_witness (p q : Equiv.Perm (Fin a)) (i : Fin a) (r : Bool) (y : ℤ) :
    let x : ℤ := if r then (a:ℤ)+2+i.val else 2+i.val
    color a b p q (point x y 1)=i.val := by
  have hi := i.isLt
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rw [upper_fixed a b p q _ _ (by omega),show 2+(i.val:ℤ)-2=i.val by omega]
    simp [Nat.mod_eq_of_lt hi]
  · rw [upper_fixed a b p q _ _ (by omega),show (a:ℤ)+2+i.val-2=(a+i.val:ℕ) by omega]
    rw [Int.toNat_natCast]
    simp [Nat.add_mod,Nat.mod_eq_of_lt hi]

theorem left_lower_to_planarRoot (p q : Equiv.Perm (Fin a)) (x y : ℤ)
    (hx : 0≤x ∧ x<3*(a:ℤ)+2) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (i : Fin a) (hc : color a b p q (point x y 0)=i.val) :
    FacePath (LeftFiber a b p q i.val) (point x y 0) (planarRoot i.val) := by
  change FacePath (LeftFiber a b p q i.val) (point x y 0) (point 0 (4+(i.val:ℤ)) 0)
  let r := decide ((a:ℤ)+2≤x)
  let c : ℤ := if r then (a:ℤ)+2+i.val else 2+i.val
  have hi := i.isLt
  have hcol : 0≤c ∧ c<3*(a:ℤ)+2 := by dsimp [c]; split <;> omega
  have hXl : (3*(a:ℤ)+2) < lengthX a b := by simp [lengthX]; omega
  have hy' : 0≤4+(i.val:ℤ) ∧ 4+(i.val:ℤ)<lengthY a := by simp [lengthY]; omega
  have hside (t : ℤ) (ht : min x c ≤ t) (hu : t ≤ max x c) :
      decide ((a:ℤ)+2≤t) = r := by
    by_cases h : (a:ℤ)+2≤x
    · have hcr : (a:ℤ)+2≤c := by simp [c,r,h] <;> omega
      simp [r,h,show (a:ℤ)+2≤t by omega]
    · have hcr : c<(a:ℤ)+2 := by simp [c,r,h] <;> omega
      simp [r,h,show ¬ (a:ℤ)+2≤t by omega]
  have hl (t : ℤ) (ht : min x c≤t) (hu : t≤max x c) :
      LeftFiber a b p q i.val (point t y 0) := by
    apply left_fiber_point a b p q _ _ _ _ (by omega) hy (by omega) (by omega)
    rw [lower_palette a b p q _ _ (by omega),hside t ht hu]
    rwa [lower_palette a b p q _ _ hx.2] at hc
  have hf (t : ℤ) (ht : 0≤t ∧ t<(lengthY a:ℤ)) :
      LeftFiber a b p q i.val (point c t 1) :=
    left_fiber_point a b p q _ _ _ _ (by omega) ht (by omega) hcol.2 (fixed_witness a b p q i r t)
  have hd : LeftFiber a b p q i.val (point c (4+(i.val:ℤ)) 0) := by
    apply left_fiber_point a b p q _ _ _ _ (by omega) hy' (by omega) (by omega)
    rw [lower_palette a b p q _ _ hcol.2,row_first]
  refine (left_axis_x a b p q _ _ _ _ _ hl).trans
    ((left_step_z a b p q _ _ _ 0 (hl c (min_le_right ..) (le_max_right ..)) (hf y hy)).trans ?_)
  refine (left_axis_y a b p q _ c y 1 (4+(i.val:ℤ)) (fun t ht hu => hf t (by omega))).trans ?_
  refine (FacePath.reverse (left_step_z a b p q _ _ _ 0 hd (hf _ hy'))).trans ?_
  apply left_axis_x a b p q
  intro t ht hu
  apply left_fiber_point a b p q _ _ _ _ (by omega) hy' (by omega) (by omega)
  rw [lower_palette a b p q _ _ (by omega),row_first]


theorem left_upper_palette_path (p q : Equiv.Perm (Fin a)) (x y : ℤ) (i : ℕ)
    (hx : 0≤x ∧ x<3*(a:ℤ)+2) (hy : 0≤y ∧ y<(lengthY a:ℤ))
    (hc : color a b p q (point x y 1)=i) :
    FacePath (LeftFiber a b p q i) (point x y 1) (planarRoot i) := by
  have hxb : 0≤x ∧ x<(lengthX a b:ℤ) := by simp [lengthX]; omega
  have finish (j : Fin a) (y' : ℤ) (e : j.val=i) (hy' : 0≤y' ∧ y'<(lengthY a:ℤ))
      (hl : color a b p q (point x y' 0)=i)
      (hu : ∀ t, min y y'≤t → t≤max y y' → color a b p q (point x t 1)=i) :
      FacePath (LeftFiber a b p q i) (point x y 1) (planarRoot i) := by
    have bottom := left_fiber_point a b p q _ _ _ _ hxb hy' (by omega) hx.2 hl
    have top := left_fiber_point a b p q _ _ _ _ hxb hy' (by omega) hx.2
      (hu _ (min_le_right ..) (le_max_right ..))
    refine (left_axis_y a b p q _ _ _ _ _ (fun t ht ht' =>
      left_fiber_point a b p q _ _ _ _ hxb (by omega) (by omega) hx.2 (hu t ht ht'))).trans ?_
    refine (FacePath.reverse (left_step_z a b p q _ _ _ 0 bottom top)).trans ?_
    rw [←e] at hl ⊢
    exact left_lower_to_planarRoot a b p q x y' hx hy' j hl
  by_cases h : x<2*(a:ℤ)+2
  · have hf (t : ℤ) : color a b p q (point x t 1)=i := by
      by_cases hh : x<2
      · rw [upper_zero a b p q _ _ hh,←hc,upper_zero a b p q _ _ hh]
      · rw [upper_fixed a b p q _ _ (by omega),←hc,upper_fixed a b p q _ _ (by omega)]
    have hi : i<a := by
      by_cases hh : x<2
      · rw [upper_zero a b p q _ _ hh] at hc
        rw [←hc]; exact NeZero.pos a
      · rw [upper_fixed a b p q _ _ (by omega)] at hc
        rw [←hc]; exact Nat.mod_lt _ (NeZero.pos a)
    let j : Fin a := ⟨i,hi⟩
    refine finish j (4+(i:ℤ)) rfl (by simp [lengthY]; omega) ?_ (fun t _ _ => hf t)
    rw [lower_palette a b p q _ _ hx.2]
    exact row_first a p j _
  · let j : Fin a := ⟨(x-2*a-2).toNat,by omega⟩
    have hxj : x = 2*(a:ℤ)+2+j.val := by dsimp [j]; omega
    by_cases ht : y<(a:ℤ)+4
    · have e : j.val=i := by simpa only [hxj,upper_port,if_pos ht] using hc
      refine finish j (4+(j.val:ℤ)) e (by have := j.isLt; simp [lengthY]; omega) ?_ ?_
      · rw [lower_palette a b p q _ _ hx.2,row_first,e]
      · intro t h₁ h₂
        rw [hxj,upper_port,if_pos (by have := j.isLt; omega),e]
    · have e : (q j).val=i := by simpa only [hxj,upper_port,if_neg ht] using hc
      let k := p.symm (q j)
      refine finish (q j) ((a:ℤ)+4+k.val) e
        (by have := k.isLt; simp [lengthY]; omega) ?_ ?_
      · rw [lower_palette a b p q _ _ hx.2,row_second,
          show decide ((a:ℤ)+2≤x) = true from decide_eq_true (by omega)]
        simp [k,e]
      · intro t h₁ h₂
        rw [hxj,upper_port,if_neg (by omega),e]

private def railRoot (a i : ℕ) : Lattice 3 := point (3*(a:ℤ)+3+((i-a:ℕ):ℤ)) 3 0


end
end TranslationTiling.Rails.LeftArray

namespace TranslationTiling.Rails.FoldedPath

/-- One run rises along its first column and descends along the next.
The final step enters a fresh column at height zero. -/
def block (t : ℕ) (odd : Bool) (j : ℕ) : ℕ × ℕ :=
  if j ≤ t then (0,j)
  else if j ≤ 2*t+1 then (1,2*t+1-j)
  else if odd ∧ j = 2*t+3 then (3,0)
  else (2,0)

def blockLength (t : ℕ) (odd : Bool) : ℕ := 2*t+2+odd.toNat

def blockWidth (odd : Bool) : ℕ := 2+odd.toNat

theorem block_start (t : ℕ) (odd : Bool) : block t odd 0 = (0,0) := by
  simp [block]

theorem block_end (t : ℕ) (odd : Bool) :
    block t odd (blockLength t odd) = (blockWidth odd,0) := by
  cases odd <;> simp [block,blockLength,blockWidth] <;> omega

theorem block_height (t : ℕ) (odd : Bool) (j : ℕ) : (block t odd j).2 ≤ t := by
  unfold block
  split_ifs <;> simp_all <;> omega

theorem block_fresh (t : ℕ) (odd : Bool) (j : ℕ) (hj : j < blockLength t odd) :
    (block t odd j).1 < blockWidth odd := by
  cases odd <;> simp [block,blockLength,blockWidth] at * <;>
    split_ifs <;> simp_all <;> omega

theorem block_injective (t : ℕ) (odd : Bool) {i j : ℕ}
    (hi : i ≤ blockLength t odd) (hj : j ≤ blockLength t odd)
    (he : block t odd i = block t odd j) : i=j := by
  cases odd <;> simp [blockLength] at hi hj
  all_goals unfold block at he
  all_goals split_ifs at he <;> simp_all <;> omega

def Adjacent (v w : ℕ × ℕ) : Prop :=
  (v.1+1=w.1 ∧ v.2=w.2) ∨
  (v.1=w.1 ∧ (v.2+1=w.2 ∨ w.2+1=v.2))

theorem block_step (t : ℕ) (odd : Bool) {j : ℕ} (hj : j < blockLength t odd) :
    Adjacent (block t odd j) (block t odd (j+1)) := by
  cases odd <;> simp [blockLength] at hj
  all_goals unfold block Adjacent
  all_goals split_ifs <;> simp_all <;> omega

/-- The final run has fewer steps than one full-height block. -/
def remainder (r j : ℕ) : ℕ × ℕ :=
  if r ≤ 1 then (j,0) else block (r/2-1) (r%2=1) j

def remainderWidth (r : ℕ) : ℕ := if r ≤ 1 then r else blockWidth (r%2=1)

private theorem remainder_length {r : ℕ} (h : ¬r ≤ 1) :
    blockLength (r/2-1) (r%2=1) = r := by
  unfold blockLength
  by_cases ho : r%2=1 <;> simp [ho] <;> omega

theorem remainder_height {a r j : ℕ} (hr : r<2*a+2) :
    (remainder r j).2≤a := by
  unfold remainder
  split
  · exact Nat.zero_le _
  · exact (block_height ..).trans (by omega)

theorem remainder_end (r : ℕ) : remainder r r = (remainderWidth r,0) := by
  unfold remainder remainderWidth
  split
  · rfl
  · rename_i h
    rw [← block_end (r/2-1) (r%2=1),remainder_length h]

theorem remainder_start (r : ℕ) : remainder r 0 = (0,0) := by
  unfold remainder
  split <;> simp [block_start]

theorem remainder_fresh {r j : ℕ} (hj : j<r) :
    (remainder r j).1 < remainderWidth r := by
  unfold remainder remainderWidth
  split
  · exact hj
  · rename_i h
    exact block_fresh (r/2-1) (r%2=1) j (by rwa [remainder_length h])

theorem remainder_step {r j : ℕ} (hj : j<r) :
    Adjacent (remainder r j) (remainder r (j+1)) := by
  unfold remainder
  split
  · simp [Adjacent]
  · rename_i h
    exact block_step (r/2-1) (r%2=1) (by rwa [remainder_length h])

theorem remainder_injective {r i j : ℕ} (hi : i≤r) (hj : j≤r)
    (he : remainder r i = remainder r j) : i=j := by
  unfold remainder at he
  split at he
  · exact congrArg Prod.fst he
  · rename_i h
    exact block_injective (r/2-1) (r%2=1) (by rwa [remainder_length h]) (by rwa [remainder_length h]) he

def gapWidth (a n : ℕ) : ℕ := 2*(n/(2*a+2))+remainderWidth (n%(2*a+2))

/-- A gap of length `n` uses as many full runs as fit, then one short run. -/
def gap (a n j : ℕ) : ℕ × ℕ :=
  let d := 2*a+2
  let q := j/d
  let r := j%d
  let v := if q < n/d then block a false r else remainder (n%d) r
  (2*q+v.1,v.2)

theorem gap_width (a n : ℕ) : gapWidth a n ≤ n/(a+1)+3 := by
  have hr : remainderWidth (n%(2*a+2))≤3 := by
    unfold remainderWidth blockWidth
    split
    · omega
    · exact Nat.add_le_add_left (Bool.toNat_le _) 2
  have hd : 2*(n/(2*a+2)) ≤ n/(a+1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm 2, Nat.mul_assoc,show 2*(a+1)=2*a+2 by omega]
      exact Nat.div_mul_le_self ..)
  unfold gapWidth
  omega

theorem gap_start (a n : ℕ) : gap a n 0 = (0,0) := by
  simp only [gap,Nat.zero_div,Nat.zero_mod]
  split <;> simp [block_start,remainder_start]

theorem gap_end (a n : ℕ) : gap a n n = (gapWidth a n,0) := by
  simp [gap,gapWidth,remainder_end]

theorem gap_height {a n j : ℕ} : (gap a n j).2 ≤ a := by
  dsimp only [gap]
  split
  · exact block_height ..
  · exact remainder_height (Nat.mod_lt _ (by omega))


private theorem block_x_le (a j : ℕ) (hj : j<2*a+2) :
    (block a false j).1 < 2 := by
  simpa [blockWidth] using block_fresh a false j (by simpa [blockLength] using hj)

theorem gap_fresh {a n j : ℕ} (hj : j<n) : (gap a n j).1 < gapWidth a n := by
  let d := 2*a+2
  have hd : 0<d := by dsimp [d]; omega
  have hn := Nat.mod_add_div n d
  have hi := Nat.mod_add_div j d
  have hm := Nat.mod_lt j hd
  have hm' := Nat.mod_lt n hd
  change 2*(j/d) + (if j/d<n/d then block a false (j%d) else remainder (n%d) (j%d)).1 <
    2*(n/d)+remainderWidth (n%d)
  split
  · have h := block_x_le a (j%d) hm
    omega
  · have hle := Nat.div_le_div_right hj.le (c:=d)
    have he : j/d=n/d := by omega
    have hr : j%d<n%d := by rw [he] at hi; omega
    exact he ▸ (Nat.add_lt_add_left (remainder_fresh hr) (2*(j/d)))

theorem gap_injective {a n i j : ℕ} (hi : i≤n) (hj : j≤n)
    (he : gap a n i = gap a n j) : i=j := by
  let d := 2*a+2
  have hd : 0<d := by dsimp [d]; omega
  have hx : i/d=j/d := by
    wlog h : i/d≤j/d generalizing i j
    · exact (this hj hi he.symm (by omega)).symm
    by_contra hn
    have h' : i/d<n/d := (lt_of_le_of_ne h hn).trans_le (Nat.div_le_div_right hj)
    have hm := block_x_le a (i%d) (Nat.mod_lt _ hd)
    have h₁ := congrArg Prod.fst he
    change 2*(i/d) + (if i/d<n/d then block a false (i%d) else remainder (n%d) (i%d)).1 =
      2*(j/d) + (if j/d<n/d then block a false (j%d) else remainder (n%d) (j%d)).1 at h₁
    rw [ite_eq_left h'] at h₁
    omega
  have hm : i%d=j%d := by
    change (2*(i/d)+(if i/d<n/d then block a false (i%d) else remainder (n%d) (i%d)).1,
        (if i/d<n/d then block a false (i%d) else remainder (n%d) (i%d)).2) =
      (2*(j/d)+(if j/d<n/d then block a false (j%d) else remainder (n%d) (j%d)).1,
        (if j/d<n/d then block a false (j%d) else remainder (n%d) (j%d)).2) at he
    rw [hx] at he
    have he' : (if j/d<n/d then block a false (i%d) else remainder (n%d) (i%d)) =
        (if j/d<n/d then block a false (j%d) else remainder (n%d) (j%d)) := by
      have hh := congrArg (fun xy : ℕ × ℕ => xy.2) he
      exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst he)) hh
    split at he'
    · exact block_injective a false (by simpa [blockLength] using (Nat.mod_lt i hd).le)
        (by simpa [blockLength] using (Nat.mod_lt j hd).le) he'
    · have hq : j/d=n/d := by have := Nat.div_le_div_right hj (c:=d); omega
      have hi' := Nat.mod_add_div i d
      have hj' := Nat.mod_add_div j d
      have hn' := Nat.mod_add_div n d
      rw [hx,hq] at hi'
      rw [hq] at hj'
      exact remainder_injective (by omega) (by omega) he'
  have hi' := Nat.mod_add_div i d
  have hj' := Nat.mod_add_div j d
  rw [hx,hm] at hi'
  omega


private theorem adjacent_translate (x : ℕ) {v w : ℕ × ℕ} (h : Adjacent v w) :
    Adjacent (x+v.1,v.2) (x+w.1,w.2) := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact Or.inl ⟨by dsimp; omega,hy⟩
  · exact Or.inr ⟨by dsimp; omega,hy⟩

theorem gap_step {a n j : ℕ} (hj : j<n) :
    Adjacent (gap a n j) (gap a n (j+1)) := by
  let d := 2*a+2
  let q := j/d
  let r := j%d
  have hd : 0<d := by dsimp [d]; omega
  have hm := Nat.mod_lt j hd
  have he : j=q*d+r := by dsimp [q,r]; rw [Nat.mul_comm,add_comm,Nat.mod_add_div]
  have hjq : q≤n/d := Nat.div_le_div_right hj.le
  have hnext (s t : ℕ) (ht : t<d) (he' : j+1=s*d+t) :
      (j+1)/d=s ∧ (j+1)%d=t := by
    rw [he',Nat.mul_comm s]
    constructor
    · rw [Nat.mul_add_div hd,Nat.div_eq_of_lt ht,add_zero]
    · rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
  by_cases h : r+1=d
  · have hqn : q<n/d := by
      by_contra hn
      have heq : q=n/d := by omega
      have hne := Nat.mod_add_div n d
      have hmn := Nat.mod_lt n hd
      rw [← heq,Nat.mul_comm d q] at hne
      omega
    have hn := hnext (q+1) 0 hd (by rw [he,add_mul,one_mul]; omega)
    have hh := block_step a false (j:=r) (by unfold blockLength; simp; dsimp [d] at h; omega)
    have he' : r+1=blockLength a false := by simpa [d,blockLength] using h
    rw [he',block_end] at hh
    have hh' := adjacent_translate (2*q) hh
    change Adjacent (2*q+(if q<n/d then block a false r else remainder (n%d) r).1,
        (if q<n/d then block a false r else remainder (n%d) r).2)
      (2*((j+1)/d)+(if (j+1)/d<n/d then block a false ((j+1)%d) else remainder (n%d) ((j+1)%d)).1,
        (if (j+1)/d<n/d then block a false ((j+1)%d) else remainder (n%d) ((j+1)%d)).2)
    rw [ite_eq_left hqn,hn.1,hn.2]
    split <;> simpa [block_start,remainder_start,blockWidth,Nat.mul_add] using hh'
  · have hr : r+1<d := by dsimp [r] at h ⊢; omega
    have hn := hnext q (r+1) hr (by rw [he]; omega)
    change Adjacent (2*q+(if q<n/d then block a false r else remainder (n%d) r).1,
        (if q<n/d then block a false r else remainder (n%d) r).2)
      (2*((j+1)/d)+(if (j+1)/d<n/d then block a false ((j+1)%d) else remainder (n%d) ((j+1)%d)).1,
        (if (j+1)/d<n/d then block a false ((j+1)%d) else remainder (n%d) ((j+1)%d)).2)
    rw [hn.1,hn.2]
    split
    · apply adjacent_translate
      exact block_step a false (j:=r) (by simpa [blockLength,d] using (show r<d by omega))
    · rename_i hn'
      have heq : q=n/d := by omega
      have hne := Nat.mod_add_div n d
      rw [← heq,Nat.mul_comm d q] at hne
      exact adjacent_translate _ (remainder_step (show r<n%d by omega))


/-- Concatenate the paths between successive prescribed bottom-row vertices. -/
def path (a : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (0,0)
  | n::ns, j =>
    if j<n then gap a n j else
      let v := path a ns (j-n)
      (gapWidth a n+v.1,v.2)

def width (a : ℕ) (gaps : List ℕ) : ℕ := (gaps.map (gapWidth a)).sum

theorem path_start (a : ℕ) (gaps : List ℕ) : path a gaps 0 = (0,0) := by
  induction gaps with
  | nil => rfl
  | cons n ns ih =>
    unfold path
    split
    · exact gap_start ..
    · rename_i h
      have he : n=0 := by omega
      subst n
      simp [ih,gapWidth,remainderWidth]

theorem path_end (a : ℕ) (gaps : List ℕ) : path a gaps gaps.sum = (width a gaps,0) := by
  induction gaps with
  | nil => rfl
  | cons n ns ih =>
    simp [path,width,show ¬n+ns.sum<n by omega,ih]

theorem path_height {a j : ℕ} (gaps : List ℕ) : (path a gaps j).2 ≤ a := by
  induction gaps generalizing j with
  | nil => exact Nat.zero_le _
  | cons n ns ih =>
    unfold path
    split
    · exact gap_height
    · exact ih

theorem path_fresh {a j : ℕ} {gaps : List ℕ} (hj : j<gaps.sum) :
    (path a gaps j).1 < width a gaps := by
  induction gaps generalizing j with
  | nil => simp at hj
  | cons n ns ih =>
    simp only [path,width,List.map_cons,List.sum_cons] at hj ⊢
    split
    · rename_i h
      exact (gap_fresh h).trans_le (Nat.le_add_right ..)
    · exact Nat.add_lt_add_left (ih (by omega)) _

theorem path_injective {a i j : ℕ} {gaps : List ℕ}
    (hi : i≤gaps.sum) (hj : j≤gaps.sum) (he : path a gaps i=path a gaps j) : i=j := by
  induction gaps generalizing i j with
  | nil => simp at hi hj; exact hi.trans hj.symm
  | cons n ns ih =>
    simp only [List.sum_cons] at hi hj
    simp only [path] at he
    by_cases h₁ : i<n <;> by_cases h₂ : j<n <;> simp only [h₁,h₂,if_true,if_false] at he
    · exact gap_injective h₁.le h₂.le he
    · have h := gap_fresh (a:=a) h₁
      have he' := congrArg Prod.fst he
      dsimp only at he'
      omega
    · have h := gap_fresh (a:=a) h₂
      have he' := congrArg Prod.fst he
      dsimp only at he'
      omega
    · have hfst := congrArg Prod.fst he
      have hsnd := congrArg Prod.snd he
      have he' : path a ns (i-n)=path a ns (j-n) :=
        Prod.ext (Nat.add_left_cancel hfst) hsnd
      have h := ih (by omega) (by omega) he'
      omega

theorem path_step {a j : ℕ} {gaps : List ℕ} (hj : j<gaps.sum) :
    Adjacent (path a gaps j) (path a gaps (j+1)) := by
  induction gaps generalizing j with
  | nil => simp at hj
  | cons n ns ih =>
    simp only [List.sum_cons] at hj
    by_cases h : j<n
    · by_cases h' : j+1<n
      · simpa [path,h,h'] using (gap_step (a:=a) h)
      · have hn : j+1=n := by omega
        have hh := gap_step (a:=a) h
        rw [hn,gap_end] at hh
        simpa [path,h,h',hn,path_start] using hh
    · have h' : ¬j+1<n := by omega
      have he : j+1-n=j-n+1 := by omega
      simpa [path,h,h',he] using
        adjacent_translate (gapWidth a n) (ih (show j-n<ns.sum by omega))

theorem path_bottom (a : ℕ) (left right : List ℕ) :
    path a (left++right) left.sum = (width a left,0) := by
  induction left with
  | nil => simpa [width] using path_start a right
  | cons n ns ih =>
    simp [path,width,show ¬n+ns.sum<n by omega,ih]

theorem path_width (a : ℕ) (gaps : List ℕ) :
    width a gaps ≤ gaps.sum/(a+1)+3*gaps.length := by
  induction gaps with
  | nil => simp [width]
  | cons n ns ih =>
    have h := gap_width a n
    have hadd : n/(a+1)+ns.sum/(a+1) ≤ (n+ns.sum)/(a+1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
    simp only [width,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

end TranslationTiling.Rails.FoldedPath

namespace TranslationTiling.Rails.SparsePalette
open scoped Classical
noncomputable section

abbrev Address := ℕ × ℕ
abbrev Site := ℤ × ℤ

def direction (u v : Address) : Site := ((v.1:ℤ)-u.1,(v.2:ℤ)-u.2)

def center (a : ℕ) (u : Address) : Site :=
  (3*(a:ℤ)+7+8*u.1,2*(a:ℤ)+9+8*u.2)

def along (a : ℕ) (u v : Address) (t : ℤ) : Site :=
  ((center a u).1+t*(direction u v).1,(center a u).2+t*(direction u v).2)

def UnitStep (u v : Address) : Prop :=
  (u.1+1=v.1 ∧ u.2=v.2) ∨ (u.1=v.1 ∧ (u.2+1=v.2 ∨ v.2+1=u.2))

theorem along_start (a : ℕ) (u v : Address) : along a u v 0=center a u := by simp [along]

theorem along_end (a : ℕ) (u v : Address) : along a u v 8=center a v := by
  simp [along,center,direction]
  constructor <;> ring

theorem along_injective (a : ℕ) {u v : Address} (he : UnitStep u v)
    {t s : ℤ} (h : along a u v t=along a u v s) : t=s := by
  rcases he with ⟨hx,hy⟩ | ⟨hx,hy|hy⟩
  · have e := congrArg Prod.fst h
    simp only [along,direction] at e
    have hcast : (v.1 : ℤ)-u.1=1 := by omega
    rw [hcast,mul_one,mul_one] at e
    omega
  · have e := congrArg Prod.snd h
    simp only [along,direction] at e
    have hcast : (v.2 : ℤ)-u.2=1 := by omega
    rw [hcast,mul_one,mul_one] at e
    omega
  · have e := congrArg Prod.snd h
    simp only [along,direction] at e
    have hcast : (v.2 : ℤ)-u.2= -1 := by omega
    rw [hcast,mul_neg_one,mul_neg_one] at e
    omega

theorem along_ne_center (a : ℕ) {u v : Address} (he : UnitStep u v)
    {t : ℤ} (ht₀ : 0<t) (ht₁ : t<8) (w : Address) : along a u v t≠center a w := by
  intro h
  rcases he with ⟨hx,hy⟩ | ⟨hx,hy|hy⟩
  · have e := congrArg Prod.fst h
    simp only [along,direction,center] at e
    have hcast : (v.1 : ℤ)-u.1=1 := by omega
    rw [hcast,mul_one] at e
    omega
  · have e := congrArg Prod.snd h
    simp only [along,direction,center] at e
    have hcast : (v.2 : ℤ)-u.2=1 := by omega
    rw [hcast,mul_one] at e
    omega
  · have e := congrArg Prod.snd h
    simp only [along,direction,center] at e
    have hcast : (v.2 : ℤ)-u.2= -1 := by omega
    rw [hcast,mul_neg_one] at e
    omega

theorem along_adjacent (a : ℕ) {u v : Address} (he : UnitStep u v) (t z : ℤ) :
    FaceAdjacent (point (along a u v t).1 (along a u v t).2 z)
      (point (along a u v (t+1)).1 (along a u v (t+1)).2 z) := by
  rcases he with ⟨hx,hy⟩ | ⟨hx,hy|hy⟩
  · refine ⟨0,Or.inl ?_⟩
    apply (Thin.coordinates_eq _ _).mpr
    have hx' : (v.1:ℤ)-u.1=1 := by omega
    have hy' : (v.2:ℤ)-u.2=0 := by omega
    simp [along,direction,hx',hy'] <;> omega
  · refine ⟨1,Or.inl ?_⟩
    apply (Thin.coordinates_eq _ _).mpr
    have hx' : (v.1:ℤ)-u.1=0 := by omega
    have hy' : (v.2:ℤ)-u.2=1 := by omega
    simp [along,direction,hx',hy'] <;> omega
  · refine ⟨1,Or.inr ?_⟩
    apply (Thin.coordinates_eq _ _).mpr
    have hx' : (v.1:ℤ)-u.1=0 := by omega
    have hy' : (v.2:ℤ)-u.2= -1 := by omega
    simp [along,direction,hx',hy'] <;> omega

/-- Interior cells of two widened unit steps can meet only on the same segment. -/
theorem along_unique (a : ℕ) {u v u' v' : Address} (he : UnitStep u v) (he' : UnitStep u' v')
    {t s : ℤ} (ht₀ : 0<t) (ht₁ : t<8) (hs₀ : 0<s) (hs₁ : s<8)
    (h : along a u v t=along a u' v' s) : (u=u' ∧ v=v') ∨ (u=v' ∧ v=u') := by
  obtain ⟨hx,hy⟩ := Prod.ext_iff.mp h
  simp only [along,direction,center] at hx hy
  rcases he with ⟨ha,hb⟩ | ⟨ha,hb|hb⟩ <;>
    rcases he' with ⟨hc,hd⟩ | ⟨hc,hd|hd⟩
  all_goals
    have ha' : (v.1:ℤ)-u.1=0 ∨ (v.1:ℤ)-u.1=1 := by omega
    have hb' : (v.2:ℤ)-u.2=0 ∨ (v.2:ℤ)-u.2=1 ∨ (v.2:ℤ)-u.2= -1 := by omega
    have hc' : (v'.1:ℤ)-u'.1=0 ∨ (v'.1:ℤ)-u'.1=1 := by omega
    have hd' : (v'.2:ℤ)-u'.2=0 ∨ (v'.2:ℤ)-u'.2=1 ∨ (v'.2:ℤ)-u'.2= -1 := by omega
    rcases ha' with ha'|ha' <;> rcases hb' with hb'|hb'|hb' <;>
      rcases hc' with hc'|hc' <;> rcases hd' with hd'|hd'|hd' <;>
      try (exfalso; omega)
    all_goals
      simp only [ha',hb',hc',hd',mul_zero,mul_one,mul_neg_one,add_zero] at hx hy
      simp only [Prod.ext_iff]
      omega

/-- A folded path and the heights at which it has a planar contact. -/
structure Track where
  steps : ℕ
  position : ℕ → Address
  marked : List ℕ
  distinct : ∀ i≤steps, ∀ j≤steps, position i=position j → i=j
  step : ∀ i < steps, UnitStep (position i) (position (i+1))
  marked_bottom : ∀ k∈marked, k≤steps ∧ (position k).2=0

def vertices (t : Track) := List.range (t.steps+1)
def edges (t : Track) := (List.range t.steps).flatMap (fun j => (List.range 7).map (j,·))

theorem mem_edges (t : Track) (j k : ℕ) : (j,k)∈edges t ↔ j<t.steps ∧ k<7 := by
  simp [edges]

private theorem pick {α : Type*} (L : List α) (test : α → Bool) (x : α)
    (hx : x∈L) (h : test x) (hu : ∀ y∈L, test y → y=x) : L.find? test=some x := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : test y
    · have he := hu y (by simp) hy
      simp [List.find?,he,h]
    · have hx' : x∈ys := by
        rcases List.mem_cons.mp hx with rfl|hh
        · exact (hy h).elim
        · exact hh
      simpa [List.find?,hy] using ih hx' (fun z hz => hu z (List.mem_cons_of_mem _ hz))

private theorem pick_none {α : Type*} (L : List α) (test : α → Bool)
    (h : ∀ x∈L, ¬test x) : L.find? test=none := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    simpa [List.find?,hx] using ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

def findVertex (a : ℕ) (t : Track) (v : Site) : Option ℕ :=
  (vertices t).find? fun i => decide (center a (t.position i)=v)

def findEdge (a : ℕ) (t : Track) (v : Site) : Option (ℕ × ℕ) :=
  (edges t).find? fun (i,k) => decide (along a (t.position i) (t.position (i+1)) (k+1:ℕ)=v)

def findConnector (a : ℕ) (t : Track) (v : Site) : Option ℕ :=
  t.marked.find? fun i => decide ((center a (t.position i)).1=v.1 ∧ v.2<(center a (t.position i)).2)

theorem center_injective (a : ℕ) : Function.Injective (center a) := by
  intro u v h
  have hh := Prod.ext_iff.mp h
  simp only [center] at hh
  apply Prod.ext <;> omega

theorem findVertex_center (a : ℕ) (t : Track) {i : ℕ} (hi : i≤t.steps) :
    findVertex a t (center a (t.position i))=some i := by
  unfold findVertex
  apply pick
  · exact List.mem_range.mpr (by omega)
  · simp
  · intro j hj he
    have hj' := List.mem_range.mp hj
    exact t.distinct j (by omega) i hi (center_injective a (of_decide_eq_true he))

theorem findVertex_along (a : ℕ) (t : Track) {i k : ℕ} (hi : i<t.steps) (hk : k<7) :
    findVertex a t (along a (t.position i) (t.position (i+1)) (k+1:ℕ))=none := by
  unfold findVertex
  apply pick_none
  intro j hj he
  exact along_ne_center a (t.step i hi) (by omega) (by omega) _ (of_decide_eq_true he).symm

theorem findEdge_along (a : ℕ) (t : Track) {i k : ℕ} (hi : i<t.steps) (hk : k<7) :
    findEdge a t (along a (t.position i) (t.position (i+1)) (k+1:ℕ))=some (i,k) := by
  unfold findEdge
  apply pick
  · exact (mem_edges t i k).mpr ⟨hi,hk⟩
  · simp
  · rintro ⟨j,s⟩ hj he
    have ⟨hj',hs⟩ := (mem_edges t j s).mp hj
    have he' := of_decide_eq_true he
    rcases along_unique a (t.step j hj') (t.step i hi) (by omega) (by omega)
        (by omega) (by omega) he' with ⟨hji,_⟩ | ⟨hj₁,hj₂⟩
    · have h : j=i := t.distinct _ (by omega) _ (by omega) hji
      subst j
      have hh := along_injective a (t.step i hi) he'
      exact Prod.ext rfl (by omega)
    · have h₁ : j=i+1 := t.distinct _ (by omega) _ (by omega) hj₁
      have h₂ : j+1=i := t.distinct _ (by omega) _ (by omega) hj₂
      omega

theorem findConnector_below (a : ℕ) (t : Track) {i : ℕ} (hi : i∈t.marked) {y : ℤ}
    (hy : y<(center a (t.position i)).2) : findConnector a t ((center a (t.position i)).1,y)=some i := by
  unfold findConnector
  apply pick _ _ _ hi (by simp [hy])
  intro j hj he
  obtain ⟨hi',hi₀⟩ := t.marked_bottom i hi
  obtain ⟨hj',hj₀⟩ := t.marked_bottom j hj
  have he' := (of_decide_eq_true he).1
  exact t.distinct j hj' i hi'
    (center_injective a (Prod.ext he' (by simp [center,hi₀,hj₀])))

def paint (a W : ℕ) (p q : ℕ → ℕ) (t : Track) (x y z : ℤ) : ℕ :=
  match findVertex a t (x,y) with
  | some i => railLabel a i
  | none =>
    match findEdge a t (x,y) with
    | some (i,k) => if z=0 then railLabel a (i+1) else if k=0 then railLabel a i else 0
    | none =>
      match (if z=0 then findConnector a t (x,y) else none) with
      | some i => railLabel a i
      | none =>
        let yy := min y (2*(a:ℤ)+4)
        if x < 3*(a:ℤ)+2 then
          Rails.palette a 1 p q x yy z
        else if x=3*(a:ℤ)+2 ∨ x=(W:ℤ)-1 then Rails.planar a p yy true
        else if z=1 ∧ y<2*(a:ℤ)+5 then Rails.planar a p y true
        else 0

theorem paint_center (a W : ℕ) (p q : ℕ → ℕ) (t : Track) {i : ℕ} (hi : i≤t.steps) (z : ℤ) :
    paint a W p q t (center a (t.position i)).1 (center a (t.position i)).2 z = railLabel a i := by
  simp [paint,findVertex_center a t hi]

theorem paint_edge (a W : ℕ) (p q : ℕ → ℕ) (t : Track) {i k : ℕ} (hi : i<t.steps) (hk : k<7) (z : ℤ) :
    paint a W p q t (along a (t.position i) (t.position (i+1)) (k+1:ℕ)).1
        (along a (t.position i) (t.position (i+1)) (k+1:ℕ)).2 z =
      if z=0 then railLabel a (i+1) else if k=0 then railLabel a i else 0 := by
  simp only [paint,Prod.mk.eta,findVertex_along a t hi hk,findEdge_along a t hi hk]


/-- All pre sums of the gap list are marked. -/
def markGaps : List ℕ → List ℕ
  | [] => [0]
  | n::ns => 0::(markGaps ns).map (n+·)

theorem markedGaps_split (gaps : List ℕ) {k : ℕ} (hk : k∈markGaps gaps) :
    ∃ pre post : List ℕ, gaps=pre++post ∧ k=pre.sum := by
  induction gaps generalizing k with
  | nil =>
    simp [markGaps] at hk
    exact ⟨[],[],rfl,hk⟩
  | cons n ns ih =>
    simp only [markGaps,List.mem_cons,List.mem_map] at hk
    rcases hk with rfl | ⟨j,hj,rfl⟩
    · exact ⟨[],n::ns,rfl,rfl⟩
    · obtain ⟨pre,post,rfl,rfl⟩ := ih hj
      exact ⟨n::pre,post,rfl,rfl⟩

def foldedTrack (a : ℕ) (gaps : List ℕ) : Track where
  steps := gaps.sum
  position := FoldedPath.path a gaps
  marked := markGaps gaps
  distinct := fun _ hi _ hj he => FoldedPath.path_injective hi hj he
  step := by
    intro i hi
    exact FoldedPath.path_step hi
  marked_bottom := by
    intro k hk
    obtain ⟨pre,post,rfl,rfl⟩ := markedGaps_split gaps hk
    exact ⟨by simp,by rw [FoldedPath.path_bottom]⟩

theorem foldedTrack_bounds (a : ℕ) (gaps : List ℕ) {k : ℕ} (hk : k≤gaps.sum) :
    ((foldedTrack a gaps).position k).1 ≤ FoldedPath.width a gaps := by
  by_cases h : k<gaps.sum
  · exact (FoldedPath.path_fresh h).le
  · obtain rfl : k=gaps.sum := by omega
    simp [foldedTrack,FoldedPath.path_end]

def gapsFrom (last : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => (x-last)::gapsFrom x xs

theorem gapsFrom_length (last : ℕ) (xs : List ℕ) : (gapsFrom last xs).length=xs.length := by
  induction xs generalizing last with
  | nil => rfl
  | cons x xs ih => simp [gapsFrom,ih]

theorem mark_gapsFrom (last : ℕ) (xs : List ℕ) (h : (last::xs).Pairwise (·≤·)) :
    ((markGaps (gapsFrom last xs)).map (last+·))=last::xs := by
  induction xs generalizing last with
  | nil => simp [gapsFrom,markGaps]
  | cons x xs ih =>
    have hx := (List.pairwise_cons.mp h).1 x (List.mem_cons_self ..)
    have he : last+(x-last)=x := by omega
    have ih' := ih x (List.pairwise_cons.mp h).2
    simpa only [gapsFrom,markGaps,List.map_cons,Nat.add_zero,List.map_map,Function.comp_def,
      ← Nat.add_assoc,he] using congrArg (List.cons last) ih'

theorem gapsFrom_sum (last : ℕ) (xs : List ℕ) (h : (last::xs).Pairwise (·≤·)) :
    last+(gapsFrom last xs).sum=(xs.getLast?).getD last := by
  induction xs generalizing last with
  | nil => simp [gapsFrom]
  | cons x xs ih =>
    have hx := (List.pairwise_cons.mp h).1 x (List.mem_cons_self ..)
    have he : last+(x-last)=x := by omega
    simpa only [gapsFrom,List.sum_cons,← Nat.add_assoc,he,List.getLast?_cons,Option.getD_some] using
      ih x (List.pairwise_cons.mp h).2


private theorem along_above (a : ℕ) {u v : Address} (h : UnitStep u v)
    {t : ℤ} (ht : 0≤t) (ht' : t≤8) : 2*(a:ℤ)+9≤(along a u v t).2 := by
  have hu : 0≤(u.2:ℤ) := by positivity
  have hv : 0≤(v.2:ℤ) := by positivity
  rcases h with ⟨_,hy⟩ | ⟨_,hy|hy⟩
  · have hd : (v.2:ℤ)-u.2=0 := by omega
    simp only [along,center,direction,hd,mul_zero,add_zero]
    omega
  · have hd : (v.2:ℤ)-u.2=1 := by omega
    simp only [along,center,direction,hd,mul_one]
    omega
  · have hd : (v.2:ℤ)-u.2= -1 := by omega
    simp only [along,center,direction,hd,mul_neg_one]
    omega

theorem findVertex_below (a : ℕ) (t : Track) {v : Site} (hy : v.2<2*(a:ℤ)+9) :
    findVertex a t v=none := by
  unfold findVertex
  apply pick_none
  intro i _ he
  have h := congrArg Prod.snd (show center a (t.position i)=v from of_decide_eq_true he)
  simp only [center] at h
  omega

theorem findEdge_below (a : ℕ) (t : Track) {v : Site} (hy : v.2<2*(a:ℤ)+9) :
    findEdge a t v=none := by
  unfold findEdge
  apply pick_none
  rintro ⟨j,k⟩ hj he
  obtain ⟨hj',hk⟩ := (mem_edges t j k).mp hj
  have h := along_above a (t.step j hj') (t:=(k+1:ℕ)) (by omega) (by omega)
  exact hy.not_ge ((congrArg Prod.snd (of_decide_eq_true he)) ▸ h)

theorem paint_connector (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i : ℕ} (hi : i∈t.marked)
    {y : ℤ} (hy : y<2*(a:ℤ)+9) :
    paint a W p q t (center a (t.position i)).1 y 0=railLabel a i := by
  obtain ⟨_,hi₀⟩ := t.marked_bottom i hi
  have h : y<(center a (t.position i)).2 := by simpa [center,hi₀] using hy
  simp only [paint,findVertex_below a t (v:=((center a (t.position i)).1,y)) hy,
    findEdge_below a t (v:=((center a (t.position i)).1,y)) hy,ite_true,
    findConnector_below a t hi h]

theorem paint_connector_upper (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i : ℕ} (j : ℕ)
    (hj : j<a) (hx : (center a (t.position i)).1<(W:ℤ)-1) :
    paint a W p q t (center a (t.position i)).1 (4+j:ℕ) 1=j := by
  let x := (center a (t.position i)).1
  have hxmin : 3*(a:ℤ)+2<x := by unfold x center; omega
  have hy : ((4+j:ℕ):ℤ)<2*(a:ℤ)+5 := by omega
  have hy' : ((4+j:ℕ):ℤ)<2*(a:ℤ)+9 := by omega
  change paint a W p q t x (4+j:ℕ) 1=j
  simp only [paint,findVertex_below a t (v:=(x,(4+j:ℕ))) hy',
    findEdge_below a t (v:=(x,(4+j:ℕ))) hy',show (1:ℤ)≠0 by decide,ite_false,
    show ¬x<3*(a:ℤ)+2 by omega,
    show ¬(x=3*(a:ℤ)+2 ∨ x=(W:ℤ)-1) by omega,hy,and_true,if_true]
  have hy₁ : (4:ℤ)≤4+(j:ℤ) ∧ 4+(j:ℤ)<(a:ℤ)+4 := by omega
  change Rails.planar a p (4+j:ℕ) true=j
  simp [Rails.planar,hy₁]


def trackCell (v : Site) (z : ℤ) : Lattice 3 := point v.1 v.2 z

def colorSet (a W : ℕ) (p q : ℕ→ℕ) (t : Track) (i : ℕ) : Set (Lattice 3) :=
  {v | paint a W p q t (v 0) (v 1) (v 2)=i}

theorem rail_incoming (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i k : ℕ} (hi : i<t.steps) (hk : k<7) :
    FacePath (colorSet a W p q t (railLabel a (i+1)))
      (trackCell (along a (t.position i) (t.position (i+1)) (k+1:ℕ)) 0)
      (trackCell (center a (t.position (i+1))) 0) := by
  let field := colorSet a W p q t (railLabel a (i+1))
  let P (s : ℕ) := trackCell (along a (t.position i) (t.position (i+1)) (s:ℕ)) 0
  have hP {s : ℕ} (h₁ : 1≤s) (h₂ : s≤8) : P s∈field := by
    by_cases hs : s=8
    · subst s
      change trackCell (along a (t.position i) (t.position (i+1)) 8) 0∈field
      rw [along_end]
      exact paint_center a W p q t (by omega) 0
    · have hr : s=(s-1)+1 := by omega
      have h := paint_edge a W p q t hi (show s-1<7 by omega) 0
      change paint a W p q t (along a (t.position i) (t.position (i+1)) (s:ℕ)).1
        (along a (t.position i) (t.position (i+1)) (s:ℕ)).2 0=_
      rwa [← hr,if_pos rfl] at h
  have edge {s : ℕ} (h₁ : 1≤s) (h₂ : s<8) : FacePath field (P s) (P (s+1)) := by
    refine FacePath.step (hP h₁ h₂.le) (hP (by omega) (by omega)) ?_
    simpa only [P,trackCell,Nat.cast_add,Nat.cast_one] using
      along_adjacent a (t.step i hi) (s:ℕ) 0
  have route (r : ℕ) (hr : 1≤r) (hr' : r≤8) : FacePath field (P r) (P 8) := by
    let d := 8-r
    have hd : 8-d=r := by dsimp [d]; omega
    rw [← hd]
    have go (n : ℕ) (hn : n≤7) : FacePath field (P (8-n)) (P 8) := by
      induction n with
      | zero => exact .refl
      | succ n ih =>
        have he : 8-(n+1)+1=8-n := by omega
        have h := edge (s:=8-(n+1)) (by omega) (by omega)
        rw [he] at h
        exact h.trans (ih (by omega))
    exact go d (by unfold d; omega)
  have hfin : P 8 = trackCell (center a (t.position (i+1))) 0 := by
    change trackCell (along a (t.position i) (t.position (i+1)) 8) 0 = _
    rw [along_end]
  rw [← hfin]
  exact route (k+1) (by omega) (by omega)

theorem rail_outgoing (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i : ℕ} (hi : i<t.steps) :
    FacePath (colorSet a W p q t (railLabel a i))
      (trackCell (along a (t.position i) (t.position (i+1)) 1) 1)
      (trackCell (center a (t.position i)) 1) := by
  -- A one-step path from the center to its outgoing port.
  have h := along_adjacent a (t.step i hi) 0 1
  rw [along_start,zero_add] at h
  have he : paint a W p q t (along a (t.position i) (t.position (i+1)) 1).1
      (along a (t.position i) (t.position (i+1)) 1).2 1=railLabel a i := by
    simpa only [Nat.zero_add,Nat.cast_one,show (1:ℤ)≠0 by decide,ite_false,ite_true] using
      paint_edge a W p q t hi (k:=0) (by decide) 1
  exact (FacePath.step (paint_center a W p q t hi.le 1) he h).reverse

/-- Every intermediate edge cell stays between its two endpoint centers. -/
theorem along_between (a : ℕ) {u v : Address} (he : UnitStep u v) {t : ℤ}
    (ht : 0≤t) (hT : t≤8) :
    min (center a u).1 (center a v).1≤(along a u v t).1 ∧
    (along a u v t).1≤max (center a u).1 (center a v).1 ∧
    min (center a u).2 (center a v).2≤(along a u v t).2 ∧
    (along a u v t).2≤max (center a u).2 (center a v).2 := by
  rcases he with ⟨hx,hy⟩ | ⟨hx,hy|hy⟩
  all_goals
    simp only [along,center,direction]
    have ex := congrArg (fun n : ℕ => (n:ℤ)) hx
    have ey := congrArg (fun n : ℕ => (n:ℤ)) hy
    push_cast at ex ey
    rcases le_total u.1 v.1 with hx'|hx'
    all_goals
      rcases le_total u.2 v.2 with hy'|hy'
      all_goals
        have dx : ((v.1:ℤ)-u.1)=-1 ∨ ((v.1:ℤ)-u.1)=0 ∨ ((v.1:ℤ)-u.1)=1 := by omega
        have dy : ((v.2:ℤ)-u.2)=-1 ∨ ((v.2:ℤ)-u.2)=0 ∨ ((v.2:ℤ)-u.2)=1 := by omega
        rcases dx with dx|dx|dx <;> rcases dy with dy|dy|dy <;> rw [dx,dy] <;>
          simp only [mul_neg,mul_one,mul_zero,add_zero] <;> omega

private theorem edge_inside (a W H : ℕ) (t : Track)
    (hx : ∀ j≤t.steps, 3*(a:ℤ)+2<(center a (t.position j)).1 ∧
      (center a (t.position j)).1<(W:ℤ)-1)
    (hy : ∀ j≤t.steps, 2*(a:ℤ)+5≤(center a (t.position j)).2 ∧
      (center a (t.position j)).2<(H:ℤ)-1)
    {i : ℕ} (hi : i<t.steps) {d : ℤ} (hd : 0≤d) (hD : d≤8) :
    let v := along a (t.position i) (t.position (i+1)) d
    3*(a:ℤ)+2<v.1 ∧ v.1<(W:ℤ)-1 ∧ 2*(a:ℤ)+5≤v.2 ∧ v.2<(H:ℤ)-1 := by
  have hm := along_between a (t.step i hi) hd hD
  have h₁ := hx i hi.le
  have h₂ := hx (i+1) hi
  have h₃ := hy i hi.le
  have h₄ := hy (i+1) hi
  dsimp only
  omega

/-- The first intermediate cell realizes the seam between successive rails. -/
theorem paint_seam_rail (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i : ℕ} (hi : i<t.steps) :
    let v := along a (t.position i) (t.position (i+1)) 1
    paint a W p q t v.1 v.2 1 = railLabel a i ∧
    paint a W p q t v.1 v.2 0 = railLabel a (i+1) := by
  exact ⟨by simpa only [Nat.zero_add,Nat.cast_one,show (1:ℤ)≠0 by decide,ite_false,ite_true]
    using paint_edge a W p q t hi (k:=0) (by decide) 1,
    by simpa only [Nat.zero_add,Nat.cast_one,ite_true] using paint_edge a W p q t hi (k:=0) (by decide) 0⟩

/-- The second intermediate cell connects a rail to the zero fiber. -/
theorem paint_contact_zero (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i : ℕ} (hi : i<t.steps) :
    let v := along a (t.position i) (t.position (i+1)) 2
    paint a W p q t v.1 v.2 0 = railLabel a (i+1) ∧ paint a W p q t v.1 v.2 1 = 0 := by
  constructor
  · simpa only [show (1:ℕ)+1=2 by decide,Nat.cast_ofNat,ite_true]
      using paint_edge a W p q t hi (k:=1) (by decide) 0
  · simpa only [show (1:ℕ)+1=2 by decide,Nat.cast_ofNat,show (1:ℤ)≠0 by decide,
      show (1:ℕ)≠0 by decide,ite_false] using paint_edge a W p q t hi (k:=1) (by decide) 1

/-- A marked rail meets each planar fiber in its completed horizontal row. -/
theorem paint_contact_marked (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {i j : ℕ}
    (hi : i∈t.marked) (hj : j<a) (hx : (center a (t.position i)).1<(W:ℤ)-1) :
    let v := ((center a (t.position i)).1,((4+j:ℕ):ℤ))
    paint a W p q t v.1 v.2 0=railLabel a i ∧ paint a W p q t v.1 v.2 1=j :=
  ⟨paint_connector a W p q t hi (by omega),paint_connector_upper a W p q t j hj hx⟩

/-- Each nonzero cell in the upper reservoir is a center or its first
outgoing cell. -/
theorem upper_island (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {x y : ℤ}
    (hx : 3*(a:ℤ)+2<x) (hy : 2*(a:ℤ)+4≤y)
    (h : paint a W p q t x y 1≠0) :
    ∃ i≤t.steps, (x,y)=center a (t.position i) ∨
      i<t.steps ∧ (x,y)=along a (t.position i) (t.position (i+1)) 1 := by
  unfold paint at h
  cases hv : findVertex a t (x,y) with
  | some i =>
    have hm := List.mem_of_find?_eq_some hv
    have he₀ := List.find?_some hv
    have he : center a (t.position i)=(x,y) := of_decide_eq_true he₀
    exact ⟨i,by have := List.mem_range.mp hm; omega,Or.inl he.symm⟩
  | none =>
    rw [hv] at h
    cases he : findEdge a t (x,y) with
    | none =>
      have hp : Rails.planar a p (min y (2*(a:ℤ)+4)) true=0 := by
        rw [min_eq_right hy]
        simp [Rails.planar,show ¬(2*(a:ℤ)+4<(a:ℤ)+4) by omega]
      have hp' : Rails.planar a p y true=0 := by
        simp [Rails.planar,show ¬(y<(a:ℤ)+4) by omega,show ¬(y<2*(a:ℤ)+4) by omega]
      exact (h (by
        simp only [he,show (1:ℤ)≠0 by decide,ite_false,
          show ¬x<3*(a:ℤ)+2 by omega,hp,hp',ite_self])).elim
    | some ik =>
      obtain ⟨i,k⟩ := ik
      have hk : k=0 := by
        by_contra hk
        exact h (by simp only [he,show (1:ℤ)≠0 by decide,hk,ite_false])
      subst k
      have hm := (mem_edges t i 0).mp (List.mem_of_find?_eq_some he)
      have he₀ := List.find?_some he
      have hv : along a (t.position i) (t.position (i+1)) (0+1:ℕ)=(x,y) :=
        of_decide_eq_true he₀
      exact ⟨i,hm.1.le,Or.inr ⟨hm.1,hv.symm⟩⟩

private theorem first_step_near (a : ℕ) {u v : Address} (h : UnitStep u v) :
    let c := center a u
    let w := along a u v 1
    c.1-1≤w.1 ∧ w.1≤c.1+1 ∧ c.2-1≤w.2 ∧ w.2≤c.2+1 := by
  simp only [along, direction, one_mul]
  rcases h with ⟨hx,hy⟩|⟨hx,hy|hy⟩ <;> omega

/-- Two occupied sites in one row between consecutive clear columns
are at most one cell apart. -/
theorem upper_island_span (a W : ℕ) (p q : ℕ→ℕ) (t : Track)
    {l x x' y : ℤ} (hl : ∃ s : ℤ, l=3*(a:ℤ)+3+8*s)
    (hx : l≤x ∧ x≤l+8) (hx' : l≤x' ∧ x'≤l+8)
    (h₁ : 3*(a:ℤ)+2<x) (h₂ : 3*(a:ℤ)+2<x')
    (hy : 2*(a:ℤ)+4≤y) (h : paint a W p q t x y 1≠0) (h' : paint a W p q t x' y 1≠0) :
    x'≤x+1 := by
  obtain ⟨i,hi,he⟩ := upper_island a W p q t h₁ hy h
  obtain ⟨j,hj,he'⟩ := upper_island a W p q t h₂ hy h'
  obtain ⟨s,rfl⟩ := hl
  have near {i : ℕ} {x : ℤ} (hm : (x,y)=center a (t.position i) ∨ i<t.steps ∧
      (x,y)=along a (t.position i) (t.position (i+1)) 1) :
      (center a (t.position i)).1-1≤x ∧ x≤(center a (t.position i)).1+1 ∧
      (center a (t.position i)).2-1≤y ∧ y≤(center a (t.position i)).2+1 := by
    rcases hm with hh|⟨ht,hh⟩
    · have hx := congrArg Prod.fst hh
      have hy := congrArg Prod.snd hh
      dsimp only at hx hy
      omega
    · simpa only [← hh] using first_step_near a (t.step i ht)
  have hb := near he
  have hb' := near he'
  have hi' : i=j := by
    simp only [center] at hb hb'
    apply t.distinct i hi j hj
    apply Prod.ext <;> omega
  subst j
  rcases he with he|⟨ht,he⟩ <;> rcases he' with he'|⟨ht',he'⟩
  all_goals
    have hx := congrArg Prod.fst he
    have hx' := congrArg Prod.fst he'
    dsimp only at hx hx'
    omega

/-- Columns halfway between center columns contain no upper rail cells. -/
theorem upper_clear_column (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {x y : ℤ}
    (hx : 3*(a:ℤ)+2<x) (hs : ∃ s : ℤ, x=3*(a:ℤ)+3+8*s)
    (hy : 2*(a:ℤ)+4≤y) : paint a W p q t x y 1=0 := by
  by_contra h
  obtain ⟨s,rfl⟩ := hs
  obtain ⟨i,hi,he⟩ := upper_island a W p q t hx hy h
  rcases he with he|⟨ht,he⟩
  · have hh := congrArg Prod.fst he
    simp only [center] at hh
    omega
  · have hnear := first_step_near a (t.step i ht)
    rw [←he] at hnear
    simp only [center] at hnear
    omega

/-- A zero cell can move within its row to one of the clear columns. -/
theorem upper_escape (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {l x y : ℤ}
    (hx : l≤x ∧ x≤l+8) (hl : 3*(a:ℤ)+2<l)
    (hs : ∃ s : ℤ, l=3*(a:ℤ)+3+8*s)
    (hy : 2*(a:ℤ)+4≤y) (hz : paint a W p q t x y 1=0) :
    (∀ u, l≤u → u≤x → paint a W p q t u y 1=0) ∨
    (∀ u, x≤u → u≤l+8 → paint a W p q t u y 1=0) := by
  by_contra h
  push_neg at h
  obtain ⟨⟨u,hlu,hux,hu⟩,v,hxv,hvl,hv⟩ := h
  have hspan := upper_island_span a W p q t hs (x:=u) (x':=v)
    (by omega) (by omega) (by omega) (by omega) hy hu hv
  have hue : u≠x := by rintro rfl; exact hu hz
  have hve : v≠x := by rintro rfl; exact hv hz
  omega

def boundedColorSet (a W H : ℕ) (p q : ℕ→ℕ) (t : Track) (i : ℕ) :
    Set (Lattice 3) :=
  {v | (0≤v 0 ∧ v 0<W) ∧ (0≤v 1 ∧ v 1<H) ∧ (0≤v 2 ∧ v 2<2) ∧
    paint a W p q t (v 0) (v 1) (v 2)=i}

private theorem along_x_path (P : Set (Lattice 3)) (x y z x' : ℤ)
    (h : ∀ u, min x x'≤u → u≤max x x' → point u y z∈P) :
    FacePath P (point x y z) (point x' y z) := by
  have he (u : ℤ) : Function.update (point x y z) (0:Fin 3) u=point u y z := by
    ext j
    fin_cases j <;> simp [point,Function.update]
  have hp := FacePath.axis P (point x y z) (0:Fin 3) x'
    (fun u hu hu' => by rw [he]; exact h u hu hu')
  rwa [he] at hp

private theorem along_y_path (P : Set (Lattice 3)) (x y z y' : ℤ)
    (h : ∀ u, min y y'≤u → u≤max y y' → point x u z∈P) :
    FacePath P (point x y z) (point x y' z) := by
  have he (u : ℤ) : Function.update (point x y z) (1:Fin 3) u=point x u z := by
    ext j
    fin_cases j <;> simp [point,Function.update]
  have hp := FacePath.axis P (point x y z) (1:Fin 3) y'
    (fun u hu hu' => by rw [he]; exact h u hu hu')
  rwa [he] at hp

private theorem upper_clear_row (a W : ℕ) (p q : ℕ→ℕ) (t : Track) {x : ℤ}
    (hx : 3*(a:ℤ)+2≤x) : paint a W p q t x (2*(a:ℤ)+4) 1=0 := by
  let y := 2*(a:ℤ)+4
  have hy : y<2*(a:ℤ)+9 := by dsimp [y]; omega
  have hp : Rails.planar a p y true=0 := by
    simp [Rails.planar,y,show ¬(2*(a:ℤ)+4<(a:ℤ)+4) by omega]
  change paint a W p q t x y 1=0
  simp only [paint,findVertex_below a t (v:=(x,y)) hy,findEdge_below a t (v:=(x,y)) hy,
    show (1:ℤ)≠0 by decide,ite_false,not_lt.mpr hx,show min y (2*(a:ℤ)+4)=y from min_self _,hp,ite_self]

/-- The zero cells above the completed planar rows connect to the left collar. -/
theorem upper_zero_route (a U H : ℕ) (p q : ℕ→ℕ) (t : Track)
    {x y : ℤ} (hx : 3*(a:ℤ)+3≤x ∧ x<((3*a+12+8*U:ℕ):ℤ))
    (hy : 2*(a:ℤ)+4≤y ∧ y<(H:ℤ))
    (hz : paint a (3*a+12+8*U) p q t x y 1=0) :
    FacePath (boundedColorSet a (3*a+12+8*U) H p q t 0)
      (point x y 1) (point (3*(a:ℤ)+2) (2*(a:ℤ)+4) 1) := by
  let W := 3*a+12+8*U
  let P := boundedColorSet a W H p q t 0
  let x₀ := 3*(a:ℤ)+3
  let y₀ := 2*(a:ℤ)+4
  have hW : (W:ℤ)=x₀+8*((U:ℤ)+1)+1 := by unfold W x₀; push_cast; ring
  have join {c : ℤ} (hc : x₀≤c ∧ c<(W:ℤ)) (hs : ∃ s : ℤ, c=x₀+8*s)
      (path : FacePath P (point x y 1) (point c y 1)) :
      FacePath P (point x y 1) (point (3*(a:ℤ)+2) y₀ 1) := by
    refine path.trans ((along_y_path P c y 1 y₀ ?_).trans (along_x_path P c y₀ 1 (3*(a:ℤ)+2) ?_))
    · intro y' h₁ h₂
      change (0≤c ∧ c<W) ∧ (0≤y' ∧ y'<H) ∧ (0≤(1:ℤ) ∧ 1<2) ∧ paint a W p q t c y' 1=0
      refine ⟨⟨by dsimp [x₀] at hc; omega,hc.2⟩,⟨by dsimp [y₀] at h₁; omega,by omega⟩,
        by decide,upper_clear_column a W p q t (by dsimp [x₀] at hc; omega) hs (by omega)⟩
    · intro x' h₁ h₂
      change (0≤x' ∧ x'<W) ∧ (0≤y₀ ∧ y₀<H) ∧ (0≤(1:ℤ) ∧ 1<2) ∧ paint a W p q t x' y₀ 1=0
      refine ⟨⟨by dsimp [x₀] at hc; omega,by omega⟩,⟨by unfold y₀; omega,by omega⟩,by decide,?_⟩
      exact upper_clear_row a W p q t (by dsimp [x₀] at hc; omega)
  by_cases he : x=(W:ℤ)-1
  · apply join (c:=x) ⟨hx.1,hx.2⟩ ⟨(U:ℤ)+1,by omega⟩ .refl
  let s := (x-x₀)/8
  let l := x₀+8*s
  have hleft : x₀≤l := by dsimp [l,s]; omega
  have hb : l≤x ∧ x≤l+8 := by dsimp [l,s]; omega
  have hr : l+8<(W:ℤ) := by dsimp [l,s]; omega
  obtain h|h := upper_escape a W p q t hb (by dsimp [x₀] at hleft; omega) ⟨s,rfl⟩ hy.1 hz
  · refine join ⟨hleft,by omega⟩ ⟨s,rfl⟩ (along_x_path P x y 1 l ?_)
    intro u h₁ h₂
    change (0≤u ∧ u<W) ∧ (0≤y ∧ y<H) ∧ (0≤(1:ℤ) ∧ 1<2) ∧ paint a W p q t u y 1=0
    exact ⟨⟨by dsimp [x₀] at hleft; omega,by omega⟩,⟨by omega,hy.2⟩,by decide,h u (by omega) (by omega)⟩
  · refine join ⟨by omega,hr⟩ ⟨s+1,by dsimp [l]; ring⟩ (along_x_path P x y 1 (l+8) ?_)
    intro u h₁ h₂
    change (0≤u ∧ u<W) ∧ (0≤y ∧ y<H) ∧ (0≤(1:ℤ) ∧ 1<2) ∧ paint a W p q t u y 1=0
    exact ⟨⟨by omega,by omega⟩,⟨by omega,hy.2⟩,by decide,h u (by omega) (by omega)⟩

private theorem along_z_path (P : Set (Lattice 3)) (x y z z' : ℤ)
    (h : ∀ u, min z z'≤u → u≤max z z' → point x y u∈P) :
    FacePath P (point x y z) (point x y z') := by
  have he (u : ℤ) : Function.update (point x y z) (2:Fin 3) u=point x y u := by
    ext j
    fin_cases j <;> simp [point,Function.update]
  have hp := FacePath.axis P (point x y z) (2:Fin 3) z'
    (fun u hu hu' => by rw [he]; exact h u hu hu')
  rwa [he] at hp

private theorem step_cell_mem (a W H : ℕ) (p q : ℕ→ℕ) (t : Track)
    (hx : ∀ j≤t.steps, 3*(a:ℤ)+2<(center a (t.position j)).1 ∧
      (center a (t.position j)).1<(W:ℤ)-1)
    (hy : ∀ j≤t.steps, 2*(a:ℤ)+5≤(center a (t.position j)).2 ∧
      (center a (t.position j)).2<(H:ℤ)-1)
    {i : ℕ} (hi : i<t.steps) {d z : ℤ} (hd : 0≤d) (hD : d≤8) (hz : 0≤z ∧ z<2)
    {j : ℕ} (hc : let v := along a (t.position i) (t.position (i+1)) d
      paint a W p q t v.1 v.2 z=j) :
    trackCell (along a (t.position i) (t.position (i+1)) d) z∈boundedColorSet a W H p q t j := by
  let v := along a (t.position i) (t.position (i+1)) d
  obtain ⟨h₀,h₁,h₂,h₃⟩ := edge_inside a W H t hx hy hi hd hD
  change (0≤v.1 ∧ v.1<W) ∧ (0≤v.2 ∧ v.2<H) ∧ (0≤z ∧ z<2) ∧ _
  dsimp only [v]
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,hz,hc⟩

variable (a W H : ℕ) (p q : ℕ→ℕ) (t : Track)
variable (hx : ∀ j≤t.steps, 3*(a:ℤ)+2<(center a (t.position j)).1 ∧
  (center a (t.position j)).1<(W:ℤ)-1)
variable (hy : ∀ j≤t.steps, 2*(a:ℤ)+5≤(center a (t.position j)).2 ∧
  (center a (t.position j)).2<(H:ℤ)-1)

include hx hy in
theorem rail_incoming_bounded {i k : ℕ} (hi : i<t.steps) (hk : k<7) :
    FacePath (boundedColorSet a W H p q t (railLabel a (i+1)))
      (trackCell (along a (t.position i) (t.position (i+1)) (k+1:ℕ)) 0)
      (trackCell (center a (t.position (i+1))) 0) := by
  let field := boundedColorSet a W H p q t (railLabel a (i+1))
  let P (s : ℕ) := trackCell (along a (t.position i) (t.position (i+1)) (s:ℕ)) 0
  have hP {s : ℕ} (h₁ : 1≤s) (h₂ : s≤8) : P s∈field := by
    apply step_cell_mem a W H p q t hx hy hi (by positivity) (by omega) (by decide)
    by_cases hs : s=8
    · subst s
      rw [show ((8:ℕ):ℤ)=8 by decide,along_end]
      exact paint_center a W p q t hi 0
    · have hr : s=(s-1)+1 := by omega
      have h := paint_edge a W p q t hi (show s-1<7 by omega) 0
      rw [← hr,ite_eq_left rfl] at h
      exact h
  have edge {s : ℕ} (h₁ : 1≤s) (h₂ : s<8) : FacePath field (P s) (P (s+1)) := by
    refine FacePath.step (hP h₁ h₂.le) (hP (by omega) (by omega)) ?_
    simpa only [P,trackCell,Nat.cast_add,Nat.cast_one] using
      along_adjacent a (t.step i hi) (s:ℕ) 0
  have go (n : ℕ) (hn : n≤7) : FacePath field (P (8-n)) (P 8) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      have he : 8-(n+1)+1=8-n := by omega
      have h := edge (s:=8-(n+1)) (by omega) (by omega)
      rw [he] at h
      exact h.trans (ih (by omega))
  have he : 8-(8-(k+1))=k+1 := by omega
  have h := go (8-(k+1)) (by omega)
  rw [he] at h
  have hfin : P 8 = trackCell (center a (t.position (i+1))) 0 := by
    change trackCell (along a (t.position i) (t.position (i+1)) 8) 0 = _
    rw [along_end]
  rw [← hfin]
  exact h

include hx hy in
theorem rail_connector_bounded {i : ℕ} (hi : i∈t.marked) {y : ℤ}
    (hy₀ : 0≤y) (hy' : y≤(center a (t.position i)).2) :
    FacePath (boundedColorSet a W H p q t (railLabel a i))
      (point (center a (t.position i)).1 y 0) (trackCell (center a (t.position i)) 0) := by
  obtain ⟨hi',hb⟩ := t.marked_bottom i hi
  obtain ⟨hx₀,hx₁⟩ := hx i hi'
  obtain ⟨hy₁,hy₂⟩ := hy i hi'
  change FacePath _ _ (point (center a (t.position i)).1 (center a (t.position i)).2 0)
  apply along_y_path
  intro y' hy₃ hy₄
  rw [min_eq_left hy'] at hy₃
  rw [max_eq_right hy'] at hy₄
  change (0≤(center a (t.position i)).1 ∧ (center a (t.position i)).1<W) ∧
    (0≤y' ∧ y'<H) ∧ (0≤(0:ℤ) ∧ 0<2) ∧
    paint a W p q t (center a (t.position i)).1 y' 0=railLabel a i
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by decide,?_⟩
  by_cases he : y'=(center a (t.position i)).2
  · rw [he]
    exact paint_center a W p q t hi' 0
  · apply paint_connector a W p q t hi
    simp only [center,hb,Nat.cast_zero,mul_zero,add_zero] at he hy₄
    omega


theorem findVertex_left (a : ℕ) (t : Track) {v : Site} (hxv : v.1≤3*(a:ℤ)+2) :
    findVertex a t v=none := by
  unfold findVertex
  apply pick_none
  intro i _ he
  have h := congrArg Prod.fst (show center a (t.position i)=v from of_decide_eq_true he)
  simp only [center] at h
  omega

theorem findEdge_left (a : ℕ) (t : Track) {v : Site} (hxv : v.1≤3*(a:ℤ)+2) :
    findEdge a t v=none := by
  unfold findEdge
  apply pick_none
  rintro ⟨i,k⟩ hk he
  obtain ⟨hi,hk⟩ := (mem_edges t i k).mp hk
  have h := (along_between a (t.step i hi) (t:=↑(k+1)) (by omega) (by omega)).1
  have e := congrArg Prod.fst (show along a (t.position i) (t.position (i+1)) (k+1:ℕ)=v
    from of_decide_eq_true he)
  simp only [center] at h
  omega

theorem findConnector_left (a : ℕ) (t : Track) {v : Site} (hxv : v.1≤3*(a:ℤ)+2) :
    findConnector a t v=none := by
  unfold findConnector
  apply pick_none
  intro i hi he
  have h : (center a (t.position i)).1=v.1 ∧ v.2<(center a (t.position i)).2 :=
    of_decide_eq_true he
  simp only [center] at h
  omega

theorem paint_left {x y z : ℤ} (hxv : x<3*(a:ℤ)+2) :
    paint a W p q t x y z=Rails.palette a 1 p q x (min y (2*(a:ℤ)+4)) z := by
  simp only [paint,findVertex_left a t (v:=(x,y)) hxv.le,findEdge_left a t (v:=(x,y)) hxv.le,
    findConnector_left a t (v:=(x,y)) hxv.le,ite_self,ite_eq_left hxv]

theorem paint_collar_left {y z : ℤ} :
    paint a W p q t (3*(a:ℤ)+2) y z=Rails.planar a p (min y (2*(a:ℤ)+4)) true := by
  have h : 3*(a:ℤ)+2≤3*(a:ℤ)+2 := le_rfl
  simp only [paint,findVertex_left a t (v:=(3*(a:ℤ)+2,y)) h,findEdge_left a t (v:=(3*(a:ℤ)+2,y)) h,
    findConnector_left a t (v:=(3*(a:ℤ)+2,y)) h,ite_self,lt_irrefl,ite_false,true_or,ite_true]

/-- The left array has exactly the old palette on its original rows. -/
theorem left_array_agrees {x y z : ℤ} (hxv : x≤3*(a:ℤ)+2) (hyv : y≤2*(a:ℤ)+4) :
    paint a W p q t x y z=Rails.palette a 1 p q x y z := by
  rcases hxv.lt_or_eq with hxv|rfl
  · rw [paint_left a W p q t hxv,min_eq_left hyv]
  · rw [paint_collar_left a W p q t,min_eq_left hyv]
    simp [Rails.palette]

include hx in
theorem paint_collar_right {y z : ℤ} (hW : 3*(a:ℤ)+2<(W:ℤ)-1) :
    paint a W p q t ((W:ℤ)-1) y z=Rails.planar a p (min y (2*(a:ℤ)+4)) true := by
  let v := ((W:ℤ)-1,y)
  have hv : findVertex a t v=none := by
    unfold findVertex
    apply pick_none
    intro i hi he
    have hi' : i≤t.steps := by have := List.mem_range.mp hi; omega
    have hw := (hx i hi').2
    have he' := congrArg Prod.fst (show center a (t.position i)=v from of_decide_eq_true he)
    change (center a (t.position i)).1=(W:ℤ)-1 at he'
    omega
  have he : findEdge a t v=none := by
    unfold findEdge
    apply pick_none
    rintro ⟨i,k⟩ hi he
    obtain ⟨hi,hk⟩ := (mem_edges t i k).mp hi
    have hh := (along_between a (t.step i hi) (t:=↑(k+1)) (by omega) (by omega)).2.1
    have h₁ := (hx i hi.le).2
    have h₂ := (hx (i+1) hi).2
    have he' := congrArg Prod.fst (show along a (t.position i) (t.position (i+1)) (k+1:ℕ)=v
      from of_decide_eq_true he)
    change (along a (t.position i) (t.position (i+1)) (k+1:ℕ)).1=(W:ℤ)-1 at he'
    omega
  have hc : findConnector a t v=none := by
    unfold findConnector
    apply pick_none
    intro i hi he
    have hh : (center a (t.position i)).1=v.1 ∧ v.2<(center a (t.position i)).2 :=
      of_decide_eq_true he
    have h₁ := (hx i (t.marked_bottom i hi).1).2
    exact h₁.ne (show (center a (t.position i)).1=(W:ℤ)-1 from hh.1)
  change paint a W p q t v.1 v.2 z=_
  simp only [paint,Prod.mk.eta,hv,he,hc,ite_self]
  simp [v,show ¬((W:ℤ)-1<3*(a:ℤ)+2) by omega]


include hx hy in
private theorem center_mem {i : ℕ} (hi : i≤t.steps) {z : ℤ}
    (hz : 0≤z ∧ z<2) :
    trackCell (center a (t.position i)) z∈boundedColorSet a W H p q t (railLabel a i) := by
  obtain ⟨hx₀,hx₁⟩ := hx i hi
  obtain ⟨hy₀,hy₁⟩ := hy i hi
  change (0≤(center a (t.position i)).1 ∧ (center a (t.position i)).1<W) ∧
    (0≤(center a (t.position i)).2 ∧ (center a (t.position i)).2<H) ∧ (0≤z ∧ z<2) ∧ _
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,hz,paint_center a W p q t hi z⟩

include hx hy in
private theorem center_down {i : ℕ} (hi : i≤t.steps) {z : ℤ} (hz : 0≤z ∧ z<2) :
    FacePath (boundedColorSet a W H p q t (railLabel a i))
      (trackCell (center a (t.position i)) z) (trackCell (center a (t.position i)) 0) := by
  rcases (by omega : z=0 ∨ z=1) with rfl|rfl
  · exact .refl
  · refine (FacePath.step (center_mem a W H p q t hx hy hi (z:=0) (by decide))
      (center_mem a W H p q t hx hy hi (z:=1) (by decide)) ?_).reverse
    exact ⟨2,Or.inl (by ext j; fin_cases j <;> simp [trackCell,point,Thin.axis])⟩

include hx hy in
private theorem rail_outgoing_bounded {i : ℕ} (hi : i<t.steps) :
    FacePath (boundedColorSet a W H p q t (railLabel a i))
      (trackCell (along a (t.position i) (t.position (i+1)) 1) 1)
      (trackCell (center a (t.position i)) 0) := by
  have he : trackCell (along a (t.position i) (t.position (i+1)) 1) 1 ∈
      boundedColorSet a W H p q t (railLabel a i) :=
    step_cell_mem a W H p q t hx hy hi (by decide) (by decide) (by decide)
      (paint_seam_rail a W p q t hi).1
  have h := along_adjacent a (t.step i hi) 0 1
  rw [along_start,zero_add] at h
  exact (FacePath.step (center_mem a W H p q t hx hy hi.le (by decide)) he h).reverse.trans
    (center_down a W H p q t hx hy hi.le (by decide))

private theorem planar_small (ha : 0<a) (hp : ∀ i, p i<a) (y : ℤ) (r : Bool) :
    Rails.planar a p y r<a := by
  unfold Rails.planar
  split_ifs <;> (try exact hp _) <;> omega

private theorem left_small (ha : 0<a) (hp : ∀ i, p i<a) (hq : ∀ i, q i<a) {x y z : ℤ}
    (h : x<3*(a:ℤ)+2) : Rails.palette a 1 p q x y z<a := by
  unfold Rails.palette
  rw [ite_eq_left h]
  split_ifs with h₁ h₂ h₃ h₄
  · exact planar_small a p ha hp y _
  · exact ha
  · exact Nat.mod_lt _ ha
  · omega
  · exact hq _

private theorem railLabel_eq_pos {i j : ℕ} (hi : 0 < i) (h : Rails.railLabel a j=Rails.railLabel a i) :
    j=i := by
  unfold Rails.railLabel at h
  simp only [show i≠0 by omega,ite_false] at h
  by_cases he : j=0 <;> simp [he] at h <;> omega

include hx hy in
theorem positive_rail_path (ha : 0<a) (hp : ∀ i, p i<a) (hq : ∀ i, q i<a)
    {i : ℕ} (hi : 0 < i) {x y z : ℤ}
    (hv : point x y z∈boundedColorSet a W H p q t (railLabel a i)) :
    FacePath (boundedColorSet a W H p q t (railLabel a i))
      (point x y z) (trackCell (center a (t.position i)) 0) := by
  change (0≤x ∧ x<W) ∧ (0≤y ∧ y<H) ∧ (0≤z ∧ z<2) ∧
    paint a W p q t x y z=railLabel a i at hv
  obtain ⟨hxv,hyv,hz,hc⟩ := hv
  unfold paint at hc
  cases hv : findVertex a t (x,y) with
  | some j =>
    have hm := List.mem_of_find?_eq_some hv
    have hji : j=i := railLabel_eq_pos a hi (by simpa only [hv] using hc)
    subst j
    have he := List.find?_some hv
    have he' : center a (t.position i)=(x,y) := of_decide_eq_true he
    change FacePath _ (trackCell (x,y) z) _
    rw [← he']
    exact center_down a W H p q t hx hy (by have := List.mem_range.mp hm; omega) hz
  | none =>
    rw [hv] at hc
    cases he : findEdge a t (x,y) with
    | some ik =>
      obtain ⟨j,k⟩ := ik
      have hm := (mem_edges t j k).mp (List.mem_of_find?_eq_some he)
      have ht := List.find?_some he
      have ht' : along a (t.position j) (t.position (j+1)) (k+1:ℕ)=(x,y) :=
        of_decide_eq_true ht
      change FacePath _ (trackCell (x,y) z) _
      rw [← ht']
      rcases (by omega : z=0 ∨ z=1) with rfl|rfl
      · have hji : j+1=i := railLabel_eq_pos a hi (by simpa only [he,ite_true] using hc)
        rw [←hji]
        exact rail_incoming_bounded a W H p q t hx hy hm.1 hm.2
      · have hk : k=0 := by
          by_contra hk
          have hb : 0=railLabel a i := by
            simpa only [he,show (1:ℤ)≠0 by decide,hk,ite_false] using hc
          simp [railLabel,show i≠0 by omega] at hb
          omega
        subst k
        simp only [he,show (1:ℤ)≠0 by decide,ite_false,ite_true] at hc
        have hji : j=i := railLabel_eq_pos a hi hc
        subst j
        exact rail_outgoing_bounded a W H p q t hx hy hm.1
    | none =>
      rw [he] at hc
      cases hm : (if z=0 then findConnector a t (x,y) else none) with
      | none =>
        rw [hm] at hc
        have hb : railLabel a i<a := by
          rw [←hc]
          dsimp only
          split_ifs with hh hh' hh''
          · exact left_small a p q ha hp hq hh
          · exact planar_small a p ha hp _ _
          · exact planar_small a p ha hp _ _
          · exact ha
        simp [railLabel,show i≠0 by omega] at hb
      | some j =>
        have hz' : z=0 := by
          by_contra h; simp [h] at hm
        subst z
        have ht : findConnector a t (x,y)=some j := by simpa using hm
        have hmark := List.mem_of_find?_eq_some ht
        have hji : j=i := railLabel_eq_pos a hi (by simpa only [ite_true,ht] using hc)
        subst j
        have e := List.find?_some ht
        have e' : (center a (t.position i)).1=x ∧ y<(center a (t.position i)).2 :=
          of_decide_eq_true e
        rw [←e'.1]
        exact rail_connector_bounded a W H p q t hx hy hmark hyv.1 e'.2.le


theorem palette_left_low_zero {x y z : ℤ} (ha : 0<a) (hx₀ : x≤1) (hy₀ : y≤1) :
    paint a W p q t x y z=0 := by
  rw [paint_left a W p q t (by omega),min_eq_left (by omega)]
  simp [Rails.palette,Rails.planar,show x<3*(a:ℤ)+2 by omega,
    show x<2 by omega,show ¬4≤y by omega,show ¬((a:ℤ)+4≤y) by omega]

theorem palette_left_high_zero {x y z : ℤ} (ha : 0<a) (hx₀ : x≤1)
    (hy₀ : 2*(a:ℤ)+4≤y) : paint a W p q t x y z=0 := by
  rw [paint_left a W p q t (by omega),min_eq_right hy₀]
  simp [Rails.palette,Rails.planar,show x<3*(a:ℤ)+2 by omega,
    show x<2 by omega,show ¬(2*(a:ℤ)+4<(a:ℤ)+4) by omega]

theorem palette_right_low_zero {x y z : ℤ} (hW : 3*(a:ℤ)+2<(W:ℤ)-2)
    (hframe : ∀ i≤t.steps, (center a (t.position i)).1<(W:ℤ)-2)
    (hx₀ : (W:ℤ)-2≤x) (hy₀ : y≤1) : paint a W p q t x y z=0 := by
  have hv := findVertex_below a t (v:=(x,y)) (by omega : y<2*(a:ℤ)+9)
  have he := findEdge_below a t (v:=(x,y)) (by omega : y<2*(a:ℤ)+9)
  have hc : findConnector a t (x,y)=none := by
    unfold findConnector
    apply pick_none
    intro i hi he
    have he' : (center a (t.position i)).1=x ∧ y<(center a (t.position i)).2 :=
      of_decide_eq_true he
    have hf := hframe i (t.marked_bottom i hi).1
    omega
  have hp : Rails.planar a p y true=0 := by
    simp [Rails.planar,show ¬4≤y by omega,show ¬((a:ℤ)+4≤y) by omega]
  simp only [paint,hv,he,hc,ite_self,ite_false,show ¬x<3*(a:ℤ)+2 by omega,min_eq_left (by omega : y≤2*(a:ℤ)+4),hp]

/-- The three corner neighborhoods required by the thin rigidity proof
have the origin label. -/
theorem sparse_padding (ha : 0<a) (hW : 3*(a:ℤ)+2<(W:ℤ)-2) (hH : 2*(a:ℤ)+6≤H)
    (hframe : ∀ i≤t.steps, (center a (t.position i)).1<(W:ℤ)-2)
    (r : Lattice 3) (hr : Thin.Padded W H r) :
    paint a W p q t (Thin.block r 0) (Thin.block r 1) (Thin.block r 2)=0 := by
  simp only [Thin.block_x,Thin.block_y,Thin.block_z]
  rcases hr with h|h|h
  · exact palette_left_low_zero a W p q t ha (by omega) (by omega)
  · exact palette_right_low_zero a W p q t hW hframe (by omega) (by omega)
  · exact palette_left_high_zero a W p q t ha (by omega) (by omega)


theorem paint_right_top_row {x y : ℤ}
    (h₀ : 3*(a:ℤ)+2≤x) (h₁ : y≤2*(a:ℤ)+4) :
    paint a W p q t x y 1=Rails.planar a p y true := by
  have hv := findVertex_below a t (v:=(x,y)) (by omega : y<2*(a:ℤ)+9)
  have he := findEdge_below a t (v:=(x,y)) (by omega : y<2*(a:ℤ)+9)
  simp only [paint,hv,he,show (1:ℤ)≠0 by decide,ite_false,not_lt.mpr h₀,min_eq_left h₁,
    show y<2*(a:ℤ)+5 by omega,and_true,ite_true,ite_self]

theorem right_top_to_collar {x y : ℤ} {i : ℕ}
    (h₀ : 3*(a:ℤ)+2≤x ∧ x<W) (h₁ : 0≤y ∧ y≤2*(a:ℤ)+4 ∧ y<H)
    (hc : paint a W p q t x y 1=i) :
    FacePath (boundedColorSet a W H p q t i) (point x y 1) (point (3*(a:ℤ)+2) y 1) := by
  rw [paint_right_top_row a W p q t h₀.1 h₁.2.1] at hc
  apply along_x_path
  intro x' hx₀ hx₁
  change (0≤x' ∧ x'<W) ∧ (0≤y ∧ y<H) ∧ (0≤(1:ℤ) ∧ 1<2) ∧
    paint a W p q t x' y 1=i
  exact ⟨⟨by omega,by omega⟩,⟨h₁.1,h₁.2.2⟩,by decide,
    (paint_right_top_row a W p q t (by omega) h₁.2.1).trans hc⟩

theorem collar_to_top_row {x y z : ℤ} {i : ℕ}
    (hf : ∀ y z, paint a W p q t x y z=Rails.planar a p (min y (2*(a:ℤ)+4)) true)
    (hx₀ : 0≤x ∧ x<W) (hy₀ : 0≤y ∧ y<H) (hz₀ : 0≤z ∧ z<2)
    (hc : paint a W p q t x y z=i) :
    FacePath (boundedColorSet a W H p q t i) (point x y z)
      (point x (min y (2*(a:ℤ)+4)) 1) := by
  let y₀ := min y (2*(a:ℤ)+4)
  have hbase : Rails.planar a p y₀ true=i := by rwa [hf] at hc
  refine (along_y_path (boundedColorSet a W H p q t i) x y z y₀ ?_).trans
    (along_z_path (boundedColorSet a W H p q t i) x y₀ z 1 ?_)
  · intro y' hy₁ hy₂
    have hym : min y' (2*(a:ℤ)+4)=y₀ := by
      by_cases hh : y≤2*(a:ℤ)+4
      · simp only [y₀,min_eq_left hh,min_self,max_self] at hy₁ hy₂ ⊢
        rw [show y'=y by omega,min_eq_left hh]
      · have hh' : 2*(a:ℤ)+4≤y := by omega
        dsimp only [y₀] at hy₁ hy₂ ⊢
        rw [min_eq_right hh',min_eq_right (by omega)]
    change (0≤x ∧ x<W) ∧ (0≤y' ∧ y'<H) ∧ (0≤z ∧ z<2) ∧ paint a W p q t x y' z=i
    exact ⟨hx₀,⟨by dsimp [y₀] at hy₁; omega,by dsimp [y₀] at hy₂; omega⟩,hz₀,
      (hf _ _).trans (by rwa [hym])⟩
  · intro z' hz₁ hz₂
    change (0≤x ∧ x<W) ∧ (0≤y₀ ∧ y₀<H) ∧ (0≤z' ∧ z'<2) ∧ paint a W p q t x y₀ z'=i
    refine ⟨hx₀,⟨by unfold y₀; omega,by unfold y₀; omega⟩,⟨by omega,by omega⟩,?_⟩
    rw [hf,min_eq_left (min_le_right ..)]
    exact hbase

theorem findConnector_below_eq (a : ℕ) (t : Track) {x y y' : ℤ}
    (hy : y<2*(a:ℤ)+9) (hy' : y'<2*(a:ℤ)+9) :
    findConnector a t (x,y)=findConnector a t (x,y') := by
  unfold findConnector
  apply List.find?_congr
  intro i hi
  obtain ⟨hi',hb⟩ := t.marked_bottom i hi
  have hs : (center a (t.position i)).2=2*(a:ℤ)+9 := by simp [center,hb]
  simp [hs,hy,hy']


section LeftTransport

variable [NeZero a]
variable (π ρ : Equiv.Perm (Fin a))

private def labels (π : Equiv.Perm (Fin a)) (j : ℕ) : ℕ :=
  (π ⟨j%a,Nat.mod_lt _ (NeZero.pos a)⟩).val

theorem left_point_to_root {i : ℕ} (hi : i<a)
    (hW : 3*(a:ℤ)+2 < W) (hH : 2*(a:ℤ)+4 < H) {x y z : ℤ}
    (hx₀ : 0≤x ∧ x<3*(a:ℤ)+2) (hy₀ : 0≤y ∧ y<H) (hz₀ : 0≤z ∧ z<2)
    (hc : paint a W (labels a π) (labels a ρ) t x y z=i) :
    FacePath (boundedColorSet a W H (labels a π) (labels a ρ) t i)
      (point x y z) (Rails.planarRoot i) := by
  let y₀ := min y (2*(a:ℤ)+4)
  have hm : y₀≤2*(a:ℤ)+4 := min_le_right ..
  have hpos : 0≤y₀ := by dsimp [y₀]; omega
  have hh : 0≤y₀ ∧ y₀<(lengthY a:ℤ) := by simp [lengthY]; omega
  have hxcolor : Rails.palette a 1 (labels a π) (labels a ρ) x y₀ z=i := by
    rwa [paint_left a W _ _ t hx₀.2] at hc
  have P : FacePath (boundedColorSet a W H (labels a π) (labels a ρ) t i)
      (point x y z) (point x y₀ z) := by
    apply along_y_path
    intro y' hy₁ hy₂
    have hmin : min y' (2*(a:ℤ)+4)=y₀ := by
      dsimp only [y₀] at hy₁ hy₂ ⊢
      omega
    change (0≤x ∧ x<W) ∧ (0≤y' ∧ y'<H) ∧ (0≤z ∧ z<2) ∧
      paint a W (labels a π) (labels a ρ) t x y' z=i
    exact ⟨⟨hx₀.1,by omega⟩,⟨by omega,by omega⟩,hz₀,
      (paint_left a W _ _ t hx₀.2).trans (by rwa [hmin])⟩
  have old : FacePath (Rails.LeftArray.LeftFiber a 1 π ρ i) (Rails.point x y₀ z) (Rails.planarRoot i) := by
    rcases (by omega : z=0 ∨ z=1) with rfl|rfl
    · exact Rails.LeftArray.left_lower_to_planarRoot a 1 π ρ x y₀ hx₀ hh ⟨i,hi⟩ hxcolor
    · exact Rails.LeftArray.left_upper_palette_path a 1 π ρ x y₀ i hx₀ hh hxcolor
  apply P.trans
  apply old.mono
  intro v ⟨hv,hxv⟩
  change (0≤v 0 ∧ v 0<W) ∧ (0≤v 1 ∧ v 1<H) ∧ (0≤v 2 ∧ v 2<2) ∧
    paint a W (labels a π) (labels a ρ) t (v 0) (v 1) (v 2)=i
  have hb := hv.1
  unfold Box lengthY at hb
  push_cast at hb
  refine ⟨⟨hb.1,by omega⟩,⟨hb.2.2.1,by omega⟩,⟨hb.2.2.2.2.1,by omega⟩,?_⟩
  rw [left_array_agrees a W _ _ t hxv.le (by omega)]
  exact hv.2

end LeftTransport


private theorem low_bottom_stable {x y y' : ℤ}
    (hx : 3*(a:ℤ)+2<x) (hw : x<(W:ℤ)-1)
    (hy : y≤2*(a:ℤ)+4) (hy' : y'≤2*(a:ℤ)+4) :
    paint a W p q t x y 0=paint a W p q t x y' 0 := by
  have h₀ : y<2*(a:ℤ)+9 := by omega
  have h₁ : y'<2*(a:ℤ)+9 := by omega
  simp only [paint,findVertex_below a t (v:=(x,y)) h₀,findEdge_below a t (v:=(x,y)) h₀,
    findVertex_below a t (v:=(x,y')) h₁,findEdge_below a t (v:=(x,y')) h₁,
    not_lt.mpr hx.le,show ¬(x=3*(a:ℤ)+2 ∨ x=(W:ℤ)-1) by omega,
    show (0:ℤ)≠1 by decide, false_and, ite_false,ite_true]
  rw [findConnector_below_eq a t h₀ h₁]

private theorem low_bottom_only_zero {x y : ℤ}
    (hx : 3*(a:ℤ)+2<x) (hw : x<(W:ℤ)-1) (hy : y≤2*(a:ℤ)+4)
    (h : paint a W p q t x y 0<a) : paint a W p q t x y 0=0 := by
  have h₀ : y<2*(a:ℤ)+9 := by omega
  simp only [paint,findVertex_below a t (v:=(x,y)) h₀,findEdge_below a t (v:=(x,y)) h₀,
    not_lt.mpr hx.le,show ¬(x=3*(a:ℤ)+2 ∨ x=(W:ℤ)-1) by omega,
    show (0:ℤ)≠1 by decide, false_and, ite_false,ite_true] at h ⊢
  cases he : findConnector a t (x,y) with
  | none => rfl
  | some i =>
    simp only [he,railLabel] at h ⊢
    by_cases hi : i=0 <;> simp [hi] at h ⊢ <;> omega

private theorem reservoir_small {x y z : ℤ}
    (hx : 3*(a:ℤ)+2<x) (hy : 2*(a:ℤ)+4≤y) (hc : paint a W p q t x y z<a) :
    paint a W p q t x y z=0 := by
  have hsmall {j : ℕ} (hl : railLabel a j<a) : railLabel a j=0 := by
    unfold railLabel at hl ⊢
    by_cases h : j=0 <;> simp [h] at hl ⊢ <;> omega
  have hy₁ : Rails.planar a p (min y (2*(a:ℤ)+4)) true=0 := by
    rw [min_eq_right hy]
    simp [Rails.planar,show ¬(2*(a:ℤ)+4<(a:ℤ)+4) by omega]
  have hy₂ : Rails.planar a p y true=0 := by
    simp [Rails.planar,show ¬(y<(a:ℤ)+4) by omega,show ¬(y<2*(a:ℤ)+4) by omega]
  unfold paint at hc ⊢
  simp only [not_lt.mpr hx.le,ite_false,hy₁,hy₂,ite_self] at hc ⊢
  cases hv : findVertex a t (x,y) with
  | some i => exact hsmall (by simpa only [hv] using hc)
  | none =>
    simp only [hv] at hc ⊢
    cases he : findEdge a t (x,y) with
    | some ik =>
      obtain ⟨i,k⟩ := ik
      simp only [he] at hc ⊢
      split_ifs at hc ⊢ <;> (try exact hsmall hc) <;> rfl
    | none =>
      simp only [he] at hc ⊢
      cases hf : (if z=0 then findConnector a t (x,y) else none) with
      | none => rfl
      | some j => exact hsmall (by simpa only [hf] using hc)

theorem reservoir_bottom_zero_top {x y : ℤ} (hx : 3*(a:ℤ)+2<x)
    (hy : 2*(a:ℤ)+4≤y) (hc : paint a W p q t x y 0=0) : paint a W p q t x y 1=0 := by
  have hy₁ : Rails.planar a p (min y (2*(a:ℤ)+4)) true=0 := by
    rw [min_eq_right hy]
    simp [Rails.planar,show ¬(2*(a:ℤ)+4<(a:ℤ)+4) by omega]
  have hy₂ : Rails.planar a p y true=0 := by
    simp [Rails.planar,show ¬(y<(a:ℤ)+4) by omega,show ¬(y<2*(a:ℤ)+4) by omega]
  unfold paint at hc ⊢
  cases hv : findVertex a t (x,y) with
  | some i => simpa only [hv] using hc
  | none =>
    simp only [hv] at hc ⊢
    cases he : findEdge a t (x,y) with
    | some ik =>
      obtain ⟨i,k⟩ := ik
      simp only [he,ite_true,railLabel,show i+1≠0 by omega,ite_false] at hc
      omega
    | none =>
      simp only [he,show (1:ℤ)≠0 by decide,ite_false,not_lt.mpr hx.le,hy₁,hy₂,ite_self]


section PlanarFibers

variable [NeZero a]
variable (π ρ : Equiv.Perm (Fin a))

private theorem collar_left_to_root (hW : 3*(a:ℤ)+2 < W) (hH : 2*(a:ℤ)+4 < H)
    {i : ℕ} (hi : i<a) {y : ℤ} (hy : 0≤y ∧ y≤2*(a:ℤ)+4)
    (hc : Rails.planar a (labels a π) y true=i) :
    FacePath (boundedColorSet a W H (labels a π) (labels a ρ) t i)
      (point (3*(a:ℤ)+2) y 1) (Rails.planarRoot i) := by
  let x := 3*(a:ℤ)+2
  let P := boundedColorSet a W H (labels a π) (labels a ρ) t i
  have hplate (z : ℤ) (hz : 0≤z ∧ z<2) : point x y z∈P := by
    change (0≤x ∧ x<W) ∧ (0≤y ∧ y<H) ∧ (0≤z ∧ z<2) ∧
      paint a W (labels a π) (labels a ρ) t x y z=i
    have he : paint a W (labels a π) (labels a ρ) t x y z=i := by
      rw [show x=3*(a:ℤ)+2 from rfl,paint_collar_left a W _ _ t,min_eq_left hy.2]
      exact hc
    exact ⟨⟨by unfold x; omega,hW⟩,⟨hy.1,by omega⟩,hz,he⟩
  let x' := x-1
  have hleft : 0≤x' ∧ x'<3*(a:ℤ)+2 := by dsimp [x',x]; omega
  have hprev : paint a W (labels a π) (labels a ρ) t x' y 0=i := by
    rw [paint_left a W _ _ t hleft.2,min_eq_left hy.2]
    have ha := NeZero.pos a
    have he : (a:ℤ)+2≤x' := by dsimp [x',x]; omega
    simp only [Rails.palette,ite_eq_left hleft.2,ite_true,ite_eq_left rfl,decide_eq_true he]
    exact hc
  have first : FacePath P (point x y 1) (point x y 0) := by
    apply along_z_path
    intro z hz₁ hz₂
    exact hplate z ⟨by omega,by omega⟩
  have hstep : FacePath P (point x y 0) (point x' y 0) := by
    apply along_x_path
    intro w hw₁ hw₂
    have he : w=x ∨ w=x' := by unfold x' at *; omega
    rcases he with rfl|rfl
    · exact hplate 0 (by decide)
    · change (0≤x' ∧ x'<W) ∧ (0≤y ∧ y<H) ∧ (0≤(0:ℤ) ∧ 0<2) ∧ _
      exact ⟨⟨hleft.1,by omega⟩,⟨hy.1,by omega⟩,by decide,hprev⟩
  exact first.trans (hstep.trans (left_point_to_root a W H t π ρ hi hW hH hleft
    ⟨hy.1,by omega⟩ (by decide) hprev))

theorem planar_fiber_path (U : ℕ)
    (W_eq : W=3*a+12+8*U) (hH : 2*(a:ℤ)+4 < H)
    (hframe : ∀ j≤t.steps, (center a (t.position j)).1<(W:ℤ)-1)
    {i : ℕ} (hi : i<a) {x y z : ℤ}
    (hv : point x y z∈boundedColorSet a W H (labels a π) (labels a ρ) t i) :
    FacePath (boundedColorSet a W H (labels a π) (labels a ρ) t i)
      (point x y z) (Rails.planarRoot i) := by
  let p := labels a π
  let q := labels a ρ
  let P (j : ℕ) := boundedColorSet a W H p q t j
  have hW : 3*(a:ℤ)+2<(W:ℤ)-1 := by rw [W_eq]; push_cast; omega
  change (0≤x ∧ x<W) ∧ (0≤y ∧ y<H) ∧ (0≤z ∧ z<2) ∧ paint a W p q t x y z=i at hv
  obtain ⟨hx,hy,hz,hc⟩ := hv
  by_cases hl : x<3*(a:ℤ)+2
  · exact left_point_to_root a W H t π ρ hi (by omega) hH ⟨hx.1,hl⟩ hy hz hc
  have ht {x y : ℤ} (hx : 3*(a:ℤ)+2≤x ∧ x<W) (hy : 0≤y ∧ y≤2*(a:ℤ)+4)
      (hc : paint a W p q t x y 1=i) : FacePath (P i) (point x y 1) (Rails.planarRoot i) := by
    exact (right_top_to_collar a W H p q t hx ⟨hy.1,hy.2,by omega⟩ hc).trans
      (collar_left_to_root a W H t π ρ (by omega) hH hi hy
        ((paint_right_top_row a W p q t hx.1 hy.2).symm.trans hc))
  by_cases hc₀ : x=3*(a:ℤ)+2 ∨ x=(W:ℤ)-1
  · have hr (y z : ℤ) : paint a W p q t x y z=Rails.planar a p (min y (2*(a:ℤ)+4)) true := by
      rcases hc₀ with rfl|rfl
      · exact paint_collar_left a W p q t
      · exact paint_collar_right a W p q t (hx:=fun j hj =>
          ⟨by unfold center; omega,hframe j hj⟩) hW
    have he : paint a W p q t x (min y (2*(a:ℤ)+4)) 1=i := by
      rw [hr,min_eq_left (min_le_right ..),←hr y z]
      exact hc
    exact (collar_to_top_row a W H p q t hr hx hy hz hc).trans
      (ht ⟨by omega,hx.2⟩ ⟨by omega,min_le_right ..⟩ he)
  have hraise (y₀ : ℤ) (hy₀ : 0≤y₀ ∧ y₀<H)
      (hl₀ : paint a W p q t x y₀ 0=i) (hl₁ : paint a W p q t x y₀ 1=i) :
      FacePath (P i) (point x y₀ 0) (point x y₀ 1) := by
    have h₀ : point x y₀ 0∈P i := ⟨hx,hy₀,by change (0:ℤ)≤0 ∧ 0<2; decide,hl₀⟩
    have h₁ : point x y₀ 1∈P i := ⟨hx,hy₀,by change (0:ℤ)≤1 ∧ 1<2; decide,hl₁⟩
    refine FacePath.step h₀ h₁ ?_
    exact ⟨2,Or.inl (by ext j; fin_cases j <;> simp [point])⟩
  by_cases hy₀ : y≤2*(a:ℤ)+4
  · rcases (by omega : z=0 ∨ z=1) with rfl|rfl
    · have hzero : i=0 := hc.symm.trans (low_bottom_only_zero a W p q t (by omega)
        (by omega) hy₀ (by rwa [hc]))
      subst hzero
      have he : paint a W p q t x 0 1=0 := by
        rw [paint_right_top_row a W p q t (by omega) (by omega)]
        simp [Rails.planar,show ¬((a:ℤ)+4≤0) by omega]
      have hb : paint a W p q t x 0 0=0 :=
        (low_bottom_stable a W p q t (by omega) (by omega) (by omega) hy₀).trans hc
      have hd : FacePath (P 0) (point x y 0) (point x 0 0) := by
        apply along_y_path
        intro y' h₁ h₂
        change (0≤x ∧ x<W) ∧ (0≤y' ∧ y'<H) ∧ (0≤(0:ℤ) ∧ 0<2) ∧ paint a W p q t x y' 0=0
        refine ⟨hx,⟨by omega,by omega⟩,by decide,?_⟩
        exact (low_bottom_stable a W p q t (by omega) (by omega) (by omega) hy₀).trans hc
      exact hd.trans ((hraise 0 ⟨le_rfl,by omega⟩ hb he).trans
        (ht ⟨by omega,hx.2⟩ ⟨le_rfl,by omega⟩ he))
    · exact ht ⟨by omega,hx.2⟩ ⟨hy.1,hy₀⟩ hc
  · have he : i=0 := hc.symm.trans (reservoir_small a W p q t (by omega) (by omega) (by rwa [hc]))
    subst he
    have hd : paint a W p q t x y 1=0 := by
      rcases (by omega : z=0 ∨ z=1) with rfl|rfl
      · exact reservoir_bottom_zero_top a W p q t (by omega) (by omega) hc
      · exact hc
    have first : FacePath (P 0) (point x y z) (point x y 1) := by
      rcases (by omega : z=0 ∨ z=1) with rfl|rfl
      · exact hraise y hy hc hd
      · exact .refl
    have middle : FacePath (P 0) (point x y 1) (point (3*(a:ℤ)+2) (2*(a:ℤ)+4) 1) := by
      unfold P
      rw [W_eq]
      exact upper_zero_route a U H p q t ⟨by omega,W_eq ▸ hx.2⟩ ⟨by omega,hy.2⟩ (W_eq ▸ hd)
    exact first.trans (middle.trans (ht ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
      (upper_clear_row a W p q t le_rfl)))

end PlanarFibers


def paletteColor (v : Lattice 3) := paint a W p q t (v 0) (v 1) (v 2)

abbrev Uncut (j : ℕ) (v : Lattice 3) :=
  FourLayer.Rect (Thin.scales W H) v ∧ paletteColor a W p q t (Thin.block v)=j ∧ ¬Thin.Cut W H v

private theorem uncut_point {i : ℕ} {x y z : ℤ}
    (hx₀ : 0≤x ∧ x<2*(W:ℤ)) (hy₀ : 0≤y ∧ y<2*(H:ℤ)) (hz₀ : 0≤z ∧ z<2)
    (hc : paint a W p q t (x/2) (y/2) z=i) (hs : ¬Thin.Cut W H (point x y z)) :
    Uncut a W H p q t i (point x y z) :=
  ⟨Thin.rect_iff.mpr ⟨hx₀,hy₀,hz₀⟩,hc,hs⟩

theorem coarse_internal {i j : ℕ} {x y : ℤ}
    (hxv : 0≤x ∧ x<W) (hyv : 0≤y ∧ y<H)
    (hi : paint a W p q t x y 0=i) (hj : paint a W p q t x y 1=j) :
    ∃ u v, Uncut a W H p q t i u ∧ Uncut a W H p q t j v ∧ v=u+Thin.axis 2 := by
  refine ⟨point (2*x) (2*y) 0,point (2*x) (2*y) 1,?_,?_,?_⟩
  · apply uncut_point <;> (try omega)
    · rw [show 2*x/2=x by omega,show 2*y/2=y by omega]
      exact hi
    · simp only [Thin.cut_iff]
      simp [point]
      omega
  · apply uncut_point <;> (try omega)
    · rw [show 2*x/2=x by omega,show 2*y/2=y by omega]
      exact hj
    · simp only [Thin.cut_iff]
      simp [point]
      omega
  · ext k
    fin_cases k <;> simp [point,Thin.axis]

private theorem micro_z_port {i j : ℕ} {x y : ℤ}
    (hxv : 0≤x ∧ x<W) (hyv : 0≤y ∧ y<H)
    (hi : paint a W p q t x y 1=i) (hj : paint a W p q t x y 0=j) :
    ∃ u v, Uncut a W H p q t i u ∧ Uncut a W H p q t j v ∧
      u+Thin.axis 2=FourLayer.gridMap (Thin.scales W H) (Thin.axis 2)+v := by
  obtain ⟨v,u,hv,hu,he⟩ := coarse_internal a W H p q t hxv hyv hj hi
  refine ⟨u,v,hu,hv,?_⟩
  rw [he]
  ext k
  fin_cases k <;> simp [Thin.scales,FourLayer.gridMap,Thin.axis] <;> omega


section HorizontalPorts

variable [NeZero a]
variable (π ρ : Equiv.Perm (Fin a))

include hx in
theorem planar_x_port (hW : 3*(a:ℤ)+2<(W:ℤ)-1) (hH : 2*(a:ℤ)+4<H) (j : Fin a) :
    ∃ u v, Uncut a W H (labels a π) (labels a ρ) t (π j).val u ∧
      Uncut a W H (labels a π) (labels a ρ) t j.val v ∧
      u+Thin.axis 0=FourLayer.gridMap (Thin.scales W H) (Thin.axis 0)+v := by
  let y : ℤ := (a:ℤ)+4+j.val
  have hy₁ : (a:ℤ)+4≤y ∧ y<2*(a:ℤ)+4 := by unfold y; have := j.isLt; omega
  have hy₀ : ¬(4≤y ∧ y<(a:ℤ)+4) := by omega
  have hy : 0≤y ∧ y<H := by omega
  have hy' : y≤2*(a:ℤ)+4 := by omega
  have hlabel (r : Bool) : Rails.planar a (labels a π) y r =
      if r then (π j).val else j.val := by
    have e : (y-(a:ℤ)-4).toNat=j.val := by unfold y; omega
    rw [Rails.planar,ite_eq_right hy₀,ite_eq_left hy₁,e]
    cases r <;> simp [labels,Nat.mod_eq_of_lt j.isLt]
  have hright := paint_collar_right a W (labels a π) (labels a ρ) t (hx:=hx) (y:=y) (z:=0) hW
  rw [min_eq_left hy',hlabel true] at hright
  have hleft := paint_left a W (labels a π) (labels a ρ) t (x:=0) (y:=y) (z:=0) (by omega)
  rw [min_eq_left hy'] at hleft
  simp only [Rails.palette,show (0:ℤ)<3*(a:ℤ)+2 by omega,ite_true,
    show ¬(a:ℤ)+2≤0 by omega,decide_false,hlabel false] at hleft
  refine ⟨point (2*(W:ℤ)-1) (2*y) 0,point 0 (2*y) 0,?_,?_,?_⟩
  · apply uncut_point <;> (try omega)
    · change paint a W (labels a π) (labels a ρ) t ((2*(W:ℤ)-1)/2) (2*y/2) 0=_
      rw [show (2*(W:ℤ)-1)/2=(W:ℤ)-1 by omega,show 2*y/2=y by omega]
      exact hright
    · simp [Thin.cut_iff,point]
      omega
  · apply uncut_point <;> (try omega)
    · change paint a W (labels a π) (labels a ρ) t (0/2) (2*y/2) 0=_
      rw [show 2*y/2=y by omega]
      exact hleft
    · simp [Thin.cut_iff,point] <;> omega
  · ext k
    fin_cases k <;> simp [Thin.scales,FourLayer.gridMap,point,Thin.axis] <;> omega

theorem planar_y_port (hW : 3*(a:ℤ)+2<(W:ℤ)-1) (hH : 2*(a:ℤ)+4<H) (j : Fin a) :
    ∃ u v, Uncut a W H (labels a π) (labels a ρ) t (ρ j).val u ∧
      Uncut a W H (labels a π) (labels a ρ) t j.val v ∧
      u+Thin.axis 1=FourLayer.gridMap (Thin.scales W H) (Thin.axis 1)+v := by
  let x : ℤ := 2*(a:ℤ)+2+j.val
  have hx : 0≤x ∧ x<3*(a:ℤ)+2 := by unfold x; have := j.isLt; omega
  have hx' : ¬x<2*(a:ℤ)+2 := by unfold x; omega
  have he : (x-2*(a:ℤ)-2).toNat=j.val := by unfold x; omega
  have hl : paint a W (labels a π) (labels a ρ) t x 0 1=j.val := by
    rw [paint_left a W _ _ t hx.2]
    simp [Rails.palette,hx.2,hx',show ¬x<2 by dsimp [x]; omega,
      min_eq_left (show 0≤2*(a:ℤ)+4 by omega),show (0:ℤ)<(a:ℤ)+4 by omega,he]
  have hr : paint a W (labels a π) (labels a ρ) t x ((H:ℤ)-1) 1=(ρ j).val := by
    rw [paint_left a W _ _ t hx.2]
    simp [Rails.palette,hx.2,hx',show ¬x<2 by dsimp [x]; omega,
      min_eq_right (show 2*(a:ℤ)+4≤(H:ℤ)-1 by omega),
      show ¬(2*(a:ℤ)+4<(a:ℤ)+4) by omega,he,labels,Nat.mod_eq_of_lt j.isLt]
  refine ⟨point (2*x) (2*(H:ℤ)-1) 1,point (2*x) 0 1,?_,?_,?_⟩
  · apply uncut_point <;> (try omega)
    · rw [show (2*(H:ℤ)-1)/2=(H:ℤ)-1 by omega,show 2*x/2=x by omega]
      exact hr
    · simp [Thin.cut_iff,point]
      omega
  · apply uncut_point <;> (try omega)
    · rw [show 2*x/2=x by omega]
      exact hl
    · simp [Thin.cut_iff,point] <;> omega
  · ext k
    fin_cases k <;> simp [Thin.scales,FourLayer.gridMap,point,Thin.axis] <;> omega

end HorizontalPorts


private theorem used_rail (ha : 0<a) {i : ℕ} (hi : i≤t.steps) :
    Rails.Used a (t.steps+1) (railLabel a i) := by
  unfold railLabel
  by_cases h : i=0
  · rw [ite_eq_left h]
    exact Or.inl ha
  · rw [ite_eq_right h]
    exact Or.inr ⟨i,by omega,by omega,rfl⟩

theorem paint_used (ha : 0<a) (hp : ∀ i, p i<a) (hq : ∀ i, q i<a) (x y z : ℤ) :
    Rails.Used a (t.steps+1) (paint a W p q t x y z) := by
  unfold paint
  cases hv : findVertex a t (x,y) with
  | some j =>
    have h := List.mem_range.mp (List.mem_of_find?_eq_some hv)
    exact used_rail a t ha (by omega)
  | none =>
    cases he : findEdge a t (x,y) with
    | some ij =>
      obtain ⟨i,j⟩ := ij
      have h := (mem_edges t i j).mp (List.mem_of_find?_eq_some he)
      dsimp only
      split_ifs
      · exact used_rail a t ha h.1
      · exact used_rail a t ha h.1.le
      · exact Or.inl ha
    | none =>
      dsimp only
      cases hc : (if z=0 then findConnector a t (x,y) else none) with
      | some i =>
        have hz : z=0 := by by_contra h; simp [h] at hc
        have ht : findConnector a t (x,y)=some i := by simpa [hz] using hc
        exact used_rail a t ha (t.marked_bottom i (List.mem_of_find?_eq_some ht)).1
      | none =>
        dsimp only
        split_ifs with h₁ h₂ h₃
        · exact Or.inl (left_small a p q ha hp hq h₁)
        · exact Or.inl (planar_small a p ha hp _ _)
        · exact Or.inl (planar_small a p ha hp _ _)
        · exact Or.inl ha

section ConcreteFiber

variable [NeZero a]
variable (π ρ : Equiv.Perm (Fin a))

include hx hy in
theorem coarse_fiber_path (U : ℕ) (W_eq : W=3*a+12+8*U) (hH : 2*(a:ℤ)+4<H)
    {i : ℕ} {u v : Lattice 3}
    (hu : u∈boundedColorSet a W H (labels a π) (labels a ρ) t i)
    (hv : v∈boundedColorSet a W H (labels a π) (labels a ρ) t i) :
    FacePath (boundedColorSet a W H (labels a π) (labels a ρ) t i) u v := by
  let x := u 0
  let y := u 1
  let z := u 2
  let x' := v 0
  let y' := v 1
  let z' := v 2
  have eu : u=point x y z := by ext k; fin_cases k <;> rfl
  have ev : v=point x' y' z' := by ext k; fin_cases k <;> rfl
  rw [eu] at hu ⊢
  rw [ev] at hv ⊢
  have huColor : paint a W (labels a π) (labels a ρ) t x y z=i := hu.2.2.2
  have hi := paint_used a W (labels a π) (labels a ρ) t (NeZero.pos a)
    (fun j => (π _).isLt) (fun j => (ρ _).isLt) x y z
  rw [huColor] at hi
  rcases hi with hi|⟨k,hk,hk',rfl⟩
  · exact (planar_fiber_path a W H t π ρ U W_eq hH (fun j hj => (hx j hj).2) hi hu).trans
      (planar_fiber_path a W H t π ρ U W_eq hH (fun j hj => (hx j hj).2) hi hv).reverse
  · have e : a+k=railLabel a k := by simp [railLabel,show k≠0 by omega]
    rw [e] at hu hv ⊢
    exact (positive_rail_path a W H (labels a π) (labels a ρ) t hx hy (NeZero.pos a)
      (fun j => (π _).isLt) (fun j => (ρ _).isLt) hk hu).trans
      (positive_rail_path a W H (labels a π) (labels a ρ) t hx hy (NeZero.pos a)
        (fun j => (π _).isLt) (fun j => (ρ _).isLt) hk hv).reverse

end ConcreteFiber


theorem coarse_fiber_iff {i : ℕ} {v : Lattice 3} :
    SparseMicro.Fiber W H (paletteColor a W p q t) i v ↔ v∈boundedColorSet a W H p q t i := by
  constructor
  · intro h
    obtain ⟨hb,hc⟩ := h
    exact ⟨hb 0,hb 1,hb 2,hc⟩
  · intro h
    obtain ⟨h₀,h₁,h₂,hc⟩ := h
    refine ⟨?_,hc⟩
    intro k
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂

section MicroFiber

variable [NeZero a]
variable (π ρ : Equiv.Perm (Fin a))

include hx hy in
theorem uncut_fiber_path (U : ℕ) (W_eq : W=3*a+12+8*U) (hH : 2*(a:ℤ)+6≤H)
    (hframe : ∀ i≤t.steps, (center a (t.position i)).1<(W:ℤ)-2)
    {i : ℕ} {u v : Lattice 3}
    (hu : Uncut a W H (labels a π) (labels a ρ) t i u)
    (hv : Uncut a W H (labels a π) (labels a ρ) t i v) :
    FacePath (Uncut a W H (labels a π) (labels a ρ) t i) u v := by
  let p := labels a π
  let q := labels a ρ
  have hW : 3*(a:ℤ)+2<(W:ℤ)-2 := by rw [W_eq]; push_cast; omega
  refine (SparseMicro.microfiber_connected
    (fun r _ hr => sparse_padding a W H p q t (NeZero.pos a) hW hH hframe r hr)
    (fun i u v hu hv => ?_) (SparseMicro.micro_iff.mpr hu) (SparseMicro.micro_iff.mpr hv)).mono ?_
  · exact (coarse_fiber_path a W H t hx hy π ρ U W_eq (by omega)
      ((coarse_fiber_iff a W H p q t).mp hu) ((coarse_fiber_iff a W H p q t).mp hv)).mono
      (fun _ => (coarse_fiber_iff a W H p q t).mpr)
  · intro w hw
    exact SparseMicro.micro_iff.mp hw

end MicroFiber


def keptMarks (B : ℕ) (J : List ℕ) : List ℕ :=
  ((List.range B).filter (· ∈ J)) ++ [B]

def frameGaps (B : ℕ) (J : List ℕ) : List ℕ := gapsFrom 0 (keptMarks B J)

theorem keptMarks_sorted (B : ℕ) (J : List ℕ) : (0::keptMarks B J).Pairwise (· ≤ ·) := by
  rw [List.pairwise_cons]
  refine ⟨fun _ _ => Nat.zero_le _,?_⟩
  unfold keptMarks
  rw [List.pairwise_append]
  refine ⟨(List.pairwise_lt_range.imp (fun h => h.le)).filter _,by simp,?_⟩
  intro x hx y hy
  have h := List.mem_range.mp (List.mem_filter.mp hx).1
  exact (List.mem_singleton.mp hy) ▸ h.le

theorem frameGaps_sum (B : ℕ) (J : List ℕ) : (frameGaps B J).sum=B := by
  have h := gapsFrom_sum 0 (keptMarks B J) (keptMarks_sorted B J)
  simpa [keptMarks,frameGaps] using h

theorem frameGaps_marks (B : ℕ) (J : List ℕ) {k : ℕ} (hk : k≤B) (hJ : k∈J) :
    k∈markGaps (frameGaps B J) := by
  have he := mark_gapsFrom 0 (keptMarks B J) (keptMarks_sorted B J)
  have hm : k∈0::keptMarks B J := by
    apply List.mem_cons_of_mem
    unfold keptMarks
    rcases hk.eq_or_lt with rfl|hk'
    · simp
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_range.mpr hk',
        decide_eq_true hJ⟩)
  have h : k∈(markGaps (gapsFrom 0 (keptMarks B J))).map (0+·) := by rwa [he]
  simpa [frameGaps] using h

/-- Height of a fold, chosen to reduce the area contributed by the long rail. -/
def frameFoldHeight (a : ℕ) := 4*a+15

def frameBreadth (a B : ℕ) (J : List ℕ) := FoldedPath.width (frameFoldHeight a) (frameGaps B J)
def frameWidth (a B : ℕ) (J : List ℕ) := 3*a+12+8*frameBreadth a B J
def frameDepth (a : ℕ) := 34*a+136

theorem sparse_frame_x (a B : ℕ) (J : List ℕ) (i : ℕ)
    (hi : i≤(foldedTrack (frameFoldHeight a) (frameGaps B J)).steps) :
    3*(a:ℤ)+2<(center a ((foldedTrack (frameFoldHeight a) (frameGaps B J)).position i)).1 ∧
      (center a ((foldedTrack (frameFoldHeight a) (frameGaps B J)).position i)).1<(frameWidth a B J:ℤ)-2 := by
  have h := foldedTrack_bounds (frameFoldHeight a) (frameGaps B J) (k:=i) hi
  unfold frameWidth frameBreadth center
  push_cast
  omega

theorem sparse_frame_y (a B : ℕ) (J : List ℕ) (i : ℕ) :
    2*(a:ℤ)+5≤(center a ((foldedTrack (frameFoldHeight a) (frameGaps B J)).position i)).2 ∧
      (center a ((foldedTrack (frameFoldHeight a) (frameGaps B J)).position i)).2<(frameDepth a:ℤ)-1 := by
  have h := FoldedPath.path_height (a:=frameFoldHeight a) (j:=i) (frameGaps B J)
  unfold frameDepth center
  unfold frameFoldHeight at h
  change _ ≤ 2*(a:ℤ)+9+8*((FoldedPath.path (frameFoldHeight a) (frameGaps B J) i).2:ℤ) ∧
    2*(a:ℤ)+9+8*((FoldedPath.path (frameFoldHeight a) (frameGaps B J) i).2:ℤ)<_
  unfold frameFoldHeight
  push_cast
  omega

/-- A uniform cap that accounts for the possible dependence of the fold width
on the actual planar array size. -/
def sparseFrameCap (A B S : ℕ) :=
  8*((3*A+12+24*(S+1))*(34*A+136)+68*B)

theorem frame_volume (a A B S : ℕ) (J : List ℕ) (_ha : 0<a) (ha' : a≤A)
    (hcard : (keptMarks B J).length≤S+1) :
    8*frameWidth a B J*frameDepth a ≤ sparseFrameCap A B S := by
  have hW := FoldedPath.path_width (frameFoldHeight a) (frameGaps B J)
  rw [frameGaps_sum,show (frameGaps B J).length=(keptMarks B J).length from gapsFrom_length ..] at hW
  have hb : frameWidth a B J≤3*a+12+24*(S+1)+8*(B/(frameFoldHeight a+1)) := by
    unfold frameWidth frameBreadth
    omega
  have hD : 8*frameDepth a = 68*(frameFoldHeight a+1) := by
    unfold frameDepth frameFoldHeight
    omega
  have hd : 8*(B/(frameFoldHeight a+1))*frameDepth a≤68*B := by
    calc
      _ = (B/(frameFoldHeight a+1))*(8*frameDepth a) := by ring
      _ = 68*(B/(frameFoldHeight a+1)*(frameFoldHeight a+1)) := by rw [hD]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hh : (3*a+12+24*(S+1))*frameDepth a≤(3*A+12+24*(S+1))*(34*A+136) := by
    unfold frameDepth
    gcongr
  unfold sparseFrameCap
  calc
    _ ≤ 8*((3*a+12+24*(S+1)+8*(B/(frameFoldHeight a+1)))*frameDepth a) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ ≤ _ := by rw [add_mul]; exact Nat.mul_le_mul_left _ (Nat.add_le_add hh hd)

end
end TranslationTiling.Rails.SparsePalette

namespace TranslationTiling.Rails.SparsePalette

open FourLayer (gridMap matching matching_spec tablePermutation tablePermutation_match)
open Compiler.Effective
open scoped Classical

noncomputable section

variable (X : Tile 3) (B : ℕ) (J : List ℕ)

local notation "a" => X.length
local notation "W" => frameWidth X.length B J
local notation "H" => frameDepth X.length
local notation "T" => foldedTrack (frameFoldHeight X.length) (frameGaps B J)

def tableRead (n : ℕ) (table : List ℕ) (j : ℕ) := table.getD (j%n) 0

def frameColor : Lattice 3 → ℕ :=
  paletteColor a W (tableRead a (matching X).1) (tableRead a (matching X).2) T

def assembleFrame (E : Tile 3) : Tile 3 :=
  SparseAssembly.assemble X W H (frameColor X B J) E

private theorem frame_height : 2*(a:ℤ)+6≤H := by unfold frameDepth; push_cast; omega

private theorem frame_padding (ha : 0<a) : ∀ r, FourLayer.Rect (Thin.scales W H) r → Thin.Padded W H r →
    frameColor X B J (Thin.block r)=0 := by
  intro r _ hr
  exact sparse_padding a W H _ _ T ha (by unfold frameWidth; push_cast; omega)
    (frame_height X) (fun i hi => (sparse_frame_x a B J i hi).2) r hr

variable [NeZero X.length]
variable (hX : SlotAssembly.Valid X)

include hX in
theorem frame_correct (E : Tile 3) :
    TranslationTiling.Tiles (assembleFrame X B J E) ↔ TranslationTiling.Tiles E :=
  SparseAssembly.correct X W H (frameColor X B J) hX
    (by unfold frameWidth; omega) (by unfold frameDepth; omega) (frame_padding X B J (NeZero.pos _)) E

theorem frame_bound (E : Tile 3) :
    (assembleFrame X B J E).length≤E.dedup.length*(8*W*H) :=
  SparseAssembly.length_le X W H (frameColor X B J) E

include hX in
theorem frame_connected (E : Tile 3)
    (hc : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hE : ∀ u∈E, ∀ v∈E, Relation.ReflTransGen
      (fun u v => u∈E ∧ v∈E ∧ SparseAssembly.LocalHop X B {k | k∈J} u v) u v) :
    FaceConnected (assembleFrame X B J E) := by
  have hm := matching_spec X (SlotAssembly.required X hX)
  let p := tablePermutation a (matching X).1 hm.1
  let q := tablePermutation a (matching X).2 hm.2.1
  have hp : labels a p=tableRead a (matching X).1 := rfl
  have hq : labels a q=tableRead a (matching X).2 := rfl
  have hB : (T).steps=B := frameGaps_sum B J
  have hx (j : ℕ) (hj : j≤(T).steps) :
      3*(a:ℤ)+2<(center a ((T).position j)).1 ∧ (center a ((T).position j)).1<(W:ℤ)-1 := by
    have h := sparse_frame_x a B J j hj
    exact ⟨h.1,by omega⟩
  have hy (j : ℕ) (_ : j≤(T).steps) :
      2*(a:ℤ)+5≤(center a ((T).position j)).2 ∧ (center a ((T).position j)).2<(H:ℤ)-1 :=
    sparse_frame_y a B J j
  have hW : 3*(a:ℤ)+2<(W:ℤ)-1 := by unfold frameWidth; push_cast; omega
  have hH : 2*(a:ℤ)+4<H := by have := frame_height X; omega
  unfold assembleFrame frameColor
  rw [←hp,←hq]
  apply SparseAssembly.connected X B W H _ hX
    (by unfold frameWidth; omega) (by unfold frameDepth; omega)
  · intro r _ hr
    exact sparse_padding a W H _ _ T (NeZero.pos _) (by unfold frameWidth; push_cast; omega)
      (frame_height X) (fun i hi => (sparse_frame_x a B J i hi).2) r hr
  · intro v j hv
    have h := paint_used a W (labels a p) (labels a q) T (NeZero.pos _) (fun _ => (p _).isLt)
      (fun _ => (q _).isLt) (Thin.block v 0) (Thin.block v 1) (Thin.block v 2)
    have hvC : paletteColor a W (labels a p) (labels a q) T (Thin.block v)=j := hv.2.1
    simp only [paletteColor] at hvC
    rwa [hvC,hB] at h
  · intro j u v hu hv
    exact uncut_fiber_path a W H T hx hy p q (frameBreadth a B J) rfl (frame_height X)
      (fun i hi => (sparse_frame_x a B J i hi).2) hu hv
  · intro i j hi hj k he
    rcases SlotAssembly.slot_neighbor X hX (B+1) i j hi hj k he with ⟨hk,hi,hj⟩|⟨rfl,r,hr,hs,rfl,rfl⟩
    · have hslot : FourLayer.slots X ⟨j,hj⟩=FourLayer.slots X ⟨i,hi⟩+Thin.axis k := by
        rwa [← SlotAssembly.slot_small X hX ⟨j,hj⟩,← SlotAssembly.slot_small X hX ⟨i,hi⟩]
      rcases hk with rfl|rfl
      · have e : p ⟨j,hj⟩ = ⟨i,hi⟩ := tablePermutation_match X _ hm.1 0 hm.2.2.1 _ _ hslot
        have h := planar_x_port a W H T hx p q hW hH ⟨j,hj⟩
        rw [e] at h
        exact h
      · have e : q ⟨j,hj⟩ = ⟨i,hi⟩ := tablePermutation_match X _ hm.2.1 1 hm.2.2.2 _ _ hslot
        have h := planar_y_port a W H T p q hW hH ⟨j,hj⟩
        rw [e] at h
        exact h
    · have hr' : r<(T).steps := by omega
      have hray := paint_seam_rail a W (labels a p) (labels a q) T hr'
      have hrb := edge_inside a W H T hx hy hr' (d:=1) (by decide) (by decide)
      exact micro_z_port a W H _ _ T ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hray.1 hray.2
  · intro k j hk hj hJ
    rcases hJ with rfl|hJ
    · cases k with
      | zero =>
        have h₀ := paint_center a W (labels a p) (labels a q) T (i:=0) (Nat.zero_le _) 0
        have h₁ := paint_center a W (labels a p) (labels a q) T (i:=0) (Nat.zero_le _) 1
        obtain ⟨h₁x,h₂x⟩ := hx 0 (Nat.zero_le _)
        obtain ⟨h₁y,h₂y⟩ := hy 0 (Nat.zero_le _)
        exact coarse_internal a W H _ _ T ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ h₀ h₁
      | succ k =>
        have hk' : k<(T).steps := by omega
        have h := paint_contact_zero a W (labels a p) (labels a q) T hk'
        obtain ⟨h₁,h₂,h₃,h₄⟩ := edge_inside a W H T hx hy hk' (d:=2) (by decide) (by decide)
        exact coarse_internal a W H _ _ T ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ h.1 h.2
    · have hi := frameGaps_marks B J hk hJ
      obtain ⟨h₁,h₂⟩ := hx k (by omega)
      have h := paint_contact_marked a W (labels a p) (labels a q) T hi hj h₂
      exact coarse_internal a W H _ _ T ⟨by omega,by omega⟩ ⟨by positivity,by omega⟩ h.1 h.2
  · exact hc
  · exact hE

end
end TranslationTiling.Rails.SparsePalette



namespace TranslationTiling.Rails.FoldedPath

open Compiler.Effective

private def listStep (a : ℕ) (z : ℕ×List (ℕ×ℕ)) : List (ℕ×ℕ) :=
  ((List.range z.1).map (gap a z.1)) ++ z.2.map (fun p => (gapWidth a z.1+p.1,p.2))

private def verticesList (a : ℕ) (gaps : List ℕ) : List (ℕ×ℕ) :=
  gaps.foldr (fun b s => listStep a (b,s)) [(0,0)]

private theorem verticesList_eq (a : ℕ) (gaps : List ℕ) (j : ℕ) :
    (verticesList a gaps).getD j (width a gaps,0)=path a gaps j := by
  induction gaps generalizing j with
  | nil => cases j <;> rfl
  | cons n ns ih =>
    change (listStep a (n,verticesList a ns)).getD j (width a (n::ns),0)=path a (n::ns) j
    by_cases h : j<n
    · rw [path,ite_eq_left h]
      unfold listStep
      rw [List.getD_append _ _ _ _ (by simpa)]
      rw [List.getD_eq_getElem _ _ (by simpa),List.getElem_map,List.getElem_range]
    · rw [path,ite_eq_right h]
      unfold listStep
      rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt h)]
      simp only [List.length_map,List.length_range,width,List.map_cons,List.sum_cons]
      change ((verticesList a ns).map (fun p => (gapWidth a n+p.1,p.2))).getD (j-n)
        ((fun p : ℕ×ℕ => (gapWidth a n+p.1,p.2)) (width a ns,0)) = _
      rw [List.getD_map,ih]

private theorem block_primrec : Primrec (fun z : ℕ×Bool×ℕ => block z.1 z.2.1 z.2.2) := by
  unfold block
  fun_prop

private theorem remainder_primrec : Primrec (fun z : ℕ×ℕ => remainder z.1 z.2) := by
  unfold remainder
  have h := block_primrec
  fun_prop

private theorem gapWidth_primrec : Primrec (fun z : ℕ×ℕ => gapWidth z.1 z.2) := by
  unfold gapWidth remainderWidth blockWidth
  have hb : Primrec Bool.toNat :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq (fun b => by cases b <;> rfl)
  fun_prop

private theorem gap_primrec : Primrec (fun z : ℕ×ℕ×ℕ => gap z.1 z.2.1 z.2.2) := by
  unfold gap
  have hr := remainder_primrec
  have hb := block_primrec
  fun_prop

private theorem step_primrec : Primrec (fun z : ℕ×(ℕ×List (ℕ×ℕ)) => listStep z.1 z.2) := by
  unfold listStep
  have h₁ : Primrec (fun z : ℕ×(ℕ×List (ℕ×ℕ)) => (List.range z.2.1).map (gap z.1 z.2.1)) :=
    mapList (by fun_prop) (gap_primrec.comp (show Primrec (fun z : (ℕ×(ℕ×List (ℕ×ℕ)))×ℕ =>
      (z.1.1,z.1.2.1,z.2)) by fun_prop))
  have h₂ : Primrec (fun z : ℕ×(ℕ×List (ℕ×ℕ)) => z.2.2.map
      (fun p => (gapWidth z.1 z.2.1+p.1,p.2))) := by
    apply mapList (by fun_prop)
    have hg := gapWidth_primrec
    fun_prop
  exact Primrec.list_append.comp h₁ h₂

theorem path_primrec : Primrec (fun z : ℕ×List ℕ×ℕ => path z.1 z.2.1 z.2.2) := by
  have hL : Primrec (fun z : ℕ×List ℕ×ℕ => verticesList z.1 z.2.1) :=
    Primrec.list_foldr (by fun_prop) (Primrec.const [(0,0)])
      ((step_primrec.comp (show Primrec (fun z : (ℕ×List ℕ×ℕ)×(ℕ×List (ℕ×ℕ)) =>
        (z.1.1,z.2)) by fun_prop)).to₂)
  have hw : Primrec (fun z : ℕ×List ℕ×ℕ => (width z.1 z.2.1,0)) := by
    unfold width
    apply Primrec.pair _ (Primrec.const _)
    have hs : Primrec (List.sum : List ℕ→ℕ) :=
      (Primrec.list_foldr Primrec.id (Primrec.const 0)
        ((show Primrec (fun z : List ℕ×(ℕ×ℕ) => z.2.1+z.2.2) by fun_prop).to₂)).of_eq
      (fun xs => by induction xs <;> simp_all)
    apply hs.comp
    exact mapList (by fun_prop) (gapWidth_primrec.comp (show Primrec (fun z : (ℕ×List ℕ×ℕ)×ℕ =>
      (z.1.1,z.2)) by fun_prop))
  have hget := Primrec.list_getElem?.comp hL (by fun_prop : Primrec (fun z : ℕ×List ℕ×ℕ => z.2.2))
  exact (Primrec.option_getD.comp hget hw).of_eq (fun z => by
    rw [←List.getD_eq_getElem?_getD,verticesList_eq])

end TranslationTiling.Rails.FoldedPath



namespace TranslationTiling.Rails.FoldedPath
open Compiler.Effective

@[fun_prop] theorem width_primrec : Primrec (fun z : ℕ×List ℕ => width z.1 z.2) := by
  unfold width
  have hs : Primrec (List.sum : List ℕ→ℕ) :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      ((show Primrec (fun z : List ℕ×(ℕ×ℕ) => z.2.1+z.2.2) by fun_prop).to₂)).of_eq
    (fun xs => by induction xs <;> simp_all)
  apply hs.comp
  exact mapList (by fun_prop) (gapWidth_primrec.comp
    (show Primrec (fun z : (ℕ×List ℕ)×ℕ => (z.1.1,z.2)) by fun_prop))

end TranslationTiling.Rails.FoldedPath

namespace TranslationTiling.Rails.SparsePalette
open Compiler.Effective
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

private theorem getD_primrec {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {i : α → ℕ} {d : α → β}
    (hl : Primrec l) (hi : Primrec i) (hd : Primrec d) :
    Primrec (fun z => (l z).getD (i z) (d z)) :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp hl hi) hd).of_eq
    (fun _ => List.getD_eq_getElem?_getD.symm)

private theorem gapsFrom_map (a : ℕ) (xs : List ℕ) :
    (List.range xs.length).map (fun j => xs.getD j 0 - (a::xs).getD j 0)=gapsFrom a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,
      Function.comp_def,List.getD_cons_zero,List.getD_cons_succ,gapsFrom,ih]

private theorem gapsFrom_primrec : Primrec (fun z : ℕ×List ℕ => gapsFrom z.1 z.2) := by
  refine (mapList (by fun_prop : Primrec (fun z : ℕ×List ℕ => List.range z.2.length))
    (show Primrec (fun z : (ℕ×List ℕ)×ℕ => z.1.2.getD z.2 0 -
        (z.1.1::z.1.2).getD z.2 0) by
      apply Primrec.nat_sub.comp
      · exact getD_primrec (by fun_prop) (by fun_prop) (Primrec.const 0)
      · exact getD_primrec (by fun_prop) (by fun_prop) (Primrec.const 0))).of_eq
      (fun z => gapsFrom_map z.1 z.2)

private theorem markGaps_fold (g : List ℕ) :
    g.foldr (fun k ys => 0::ys.map (k+·)) [0]=markGaps g := by
  induction g with
  | nil => rfl
  | cons k ks ih => simp [markGaps,ih]

private theorem markGaps_primrec : Primrec markGaps :=
  (Primrec.list_foldr Primrec.id (Primrec.const [0])
    ((show Primrec (fun z : List ℕ×ℕ×List ℕ => 0::z.2.2.map (z.2.1+·)) by
      apply Primrec.list_cons.comp (Primrec.const 0)
      exact mapList (by fun_prop) (by fun_prop)).to₂)).of_eq markGaps_fold

@[fun_prop] private theorem frameGaps_primrec : Primrec (fun z : ℕ×List ℕ => frameGaps z.1 z.2) := by
  unfold frameGaps
  have hm : Primrec (fun z : ℕ×List ℕ => keptMarks z.1 z.2) := by
    unfold keptMarks
    apply Primrec.list_append.comp _ (Primrec.list_cons.comp Primrec.fst (Primrec.const []))
    apply filterList (by fun_prop)
    exact memberList Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact gapsFrom_primrec.comp ((Primrec.const 0).pair hm)

@[fun_prop] private theorem frameWidth_primrec :
    Primrec (fun z : ℕ×ℕ×List ℕ => frameWidth z.1 z.2.1 z.2.2) := by
  unfold frameWidth frameBreadth frameFoldHeight
  fun_prop

private theorem findList {α β : Type*} [Primcodable α] [Primcodable β]
    {xs : α → List β} {p : α → β → Bool} (hxs : Primrec xs) (hp : Primrec₂ p) :
    Primrec (fun z => (xs z).find? (p z)) :=
  (Primrec.list_getElem?.comp hxs (Primrec.list_findIdx hxs hp)).of_eq
    (fun _ => List.find?_eq_getElem?_findIdx.symm)

abbrev PaintInput := (ℕ×ℕ×List ℕ) × (List ℕ×List ℕ) × (ℤ×ℤ×ℤ)

private def paintInput (z : PaintInput) : ℕ :=
  paint z.1.1 (frameWidth z.1.1 z.1.2.1 z.1.2.2)
    (tableRead z.1.1 z.2.1.1) (tableRead z.1.1 z.2.1.2)
    (foldedTrack (frameFoldHeight z.1.1) (frameGaps z.1.2.1 z.1.2.2)) z.2.2.1 z.2.2.2.1 z.2.2.2.2

@[fun_prop] private theorem position_primrec :
    Primrec (fun z : PaintInput×ℕ =>
      (foldedTrack (frameFoldHeight z.1.1.1) (frameGaps z.1.1.2.1 z.1.1.2.2)).position z.2) :=
  FoldedPath.path_primrec.comp (show Primrec (fun z : PaintInput×ℕ =>
    (frameFoldHeight z.1.1.1,frameGaps z.1.1.2.1 z.1.1.2.2,z.2)) by unfold frameFoldHeight; fun_prop)

@[fun_prop] private theorem center_primrec : Primrec (fun z : ℕ×Address => center z.1 z.2) := by
  unfold center
  fun_prop

@[fun_prop] private theorem along_primrec :
    Primrec (fun z : ℕ×Address×Address×ℤ => along z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold along direction
  fun_prop

@[fun_prop] private theorem tableRead_primrec :
    Primrec (fun z : ℕ×List ℕ×ℕ => tableRead z.1 z.2.1 z.2.2) := by
  unfold tableRead
  exact getD_primrec (by fun_prop) (by fun_prop) (Primrec.const 0)

@[fun_prop] private theorem planar_primrec : Primrec
    (fun z : ℕ×List ℕ×ℤ×Bool => Rails.planar z.1 (tableRead z.1 z.2.1) z.2.2.1 z.2.2.2) := by
  unfold Rails.planar
  fun_prop

private abbrev PaletteInput := (ℕ×List ℕ×List ℕ)×ℤ×ℤ×ℤ

private theorem palette_primrec : Primrec (fun z : PaletteInput =>
    Rails.palette z.1.1 1 (tableRead z.1.1 z.1.2.1) (tableRead z.1.1 z.1.2.2)
      z.2.1 z.2.2.1 z.2.2.2) := by
  have hRail (a : ℕ) (x z : ℤ) : Rails.rail a 1 x z=0 := by
    unfold Rails.rail
    dsimp only
    split
    · omega
    · rfl
  have hp : Primrec (fun z : PaletteInput => Rails.planar z.1.1 (tableRead z.1.1 z.1.2.1)
      z.2.2.1 (decide ((z.1.1:ℤ)+2≤z.2.1))) :=
    planar_primrec.comp (show Primrec (fun z : PaletteInput =>
      (z.1.1,z.1.2.1,z.2.2.1,decide ((z.1.1:ℤ)+2≤z.2.1))) by fun_prop)
  have ht : Primrec (fun z : PaletteInput => Rails.planar z.1.1 (tableRead z.1.1 z.1.2.1) z.2.2.1 true) :=
    planar_primrec.comp (show Primrec (fun z : PaletteInput => (z.1.1,z.1.2.1,z.2.2.1,true)) by fun_prop)
  have hq : Primrec (fun z : PaletteInput => tableRead z.1.1 z.1.2.2 (z.2.1-2*(z.1.1:ℤ)-2).toNat) :=
    tableRead_primrec.comp (show Primrec (fun z : PaletteInput =>
      (z.1.1,z.1.2.2,(z.2.1-2*(z.1.1:ℤ)-2).toNat)) by fun_prop)
  unfold Rails.palette Rails.lengthX
  simp only [hRail]
  refine iteValue (by fun_prop) (iteValue (by fun_prop) hp ?_) ?_
  · exact iteValue (by fun_prop) (Primrec.const 0)
      (iteValue (by fun_prop) (by fun_prop) (iteValue (by fun_prop) (by fun_prop) hq))
  · exact iteValue (by fun_prop) ht (iteValue (by fun_prop) (Primrec.const 0)
      (iteValue (by fun_prop) (Primrec.const 0) (iteValue (by fun_prop) (Primrec.const 0) ht)))

end
end TranslationTiling.Rails.SparsePalette


namespace TranslationTiling.Rails.SparsePalette
open Compiler.Effective
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

private def trackFor (z : PaintInput) : Track := foldedTrack (frameFoldHeight z.1.1) (frameGaps z.1.2.1 z.1.2.2)

@[fun_prop] private theorem trackPosition_primrec {α : Type*} [Primcodable α]
    {f : α → PaintInput} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun z => (trackFor (f z)).position (g z)) :=
  position_primrec.comp (hf.pair hg)

@[fun_prop] private theorem trackSteps_primrec : Primrec (fun z => (trackFor z).steps) := by
  have hs : Primrec (List.sum : List ℕ→ℕ) :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      ((show Primrec (fun z : List ℕ×(ℕ×ℕ) => z.2.1+z.2.2) by fun_prop).to₂)).of_eq
    (fun xs => by induction xs <;> simp_all)
  exact hs.comp (frameGaps_primrec.comp (Primrec.snd.comp Primrec.fst))

@[fun_prop] private theorem trackMarked_primrec : Primrec (fun z => (trackFor z).marked) :=
  markGaps_primrec.comp (frameGaps_primrec.comp (Primrec.snd.comp Primrec.fst))

@[fun_prop] private theorem paintVertex_primrec : Primrec
    (fun z : PaintInput => findVertex z.1.1 (trackFor z) (z.2.2.1,z.2.2.2.1)) := by
  unfold findVertex vertices
  apply findList (by fun_prop)
  change Primrec (fun z : PaintInput×ℕ =>
    decide (center z.1.1.1 ((trackFor z.1).position z.2) = (z.1.2.2.1,z.1.2.2.2.1)))
  apply decideValue
  exact equalValues
    (center_primrec.comp ((by fun_prop : Primrec (fun z : PaintInput×ℕ => z.1.1.1)).pair
      (trackPosition_primrec Primrec.fst Primrec.snd))) (by fun_prop)

@[fun_prop] private theorem paintEdge_primrec : Primrec
    (fun z : PaintInput => findEdge z.1.1 (trackFor z) (z.2.2.1,z.2.2.2.1)) := by
  unfold findEdge edges
  apply findList
  · exact flatMapList (by fun_prop) (mapList (Primrec.const (List.range 7)) (by fun_prop))
  · have h : Primrec (fun z : PaintInput×(ℕ×ℕ) =>
        decide (along z.1.1.1 ((trackFor z.1).position z.2.1)
          ((trackFor z.1).position (z.2.1+1)) (↑(z.2.2+1) : ℤ) = (z.1.2.2.1,z.1.2.2.2.1))) := by
      apply decideValue
      exact equalValues
        (along_primrec.comp (show Primrec (fun z : PaintInput×(ℕ×ℕ) => (z.1.1.1,
          (trackFor z.1).position z.2.1,(trackFor z.1).position (z.2.1+1),
          (↑(z.2.2+1) : ℤ))) by fun_prop)) (by fun_prop)
    exact (h.of_eq (g := fun z : PaintInput×(ℕ×ℕ) => match z.2 with
      | (i,k) => decide (along z.1.1.1 ((trackFor z.1).position i)
        ((trackFor z.1).position (i+1)) (↑(k+1) : ℤ) = (z.1.2.2.1,z.1.2.2.2.1)))
      (fun z => by cases z.2; rfl)).to₂

@[fun_prop] private theorem paintConnector_primrec : Primrec
    (fun z : PaintInput => findConnector z.1.1 (trackFor z) (z.2.2.1,z.2.2.2.1)) := by
  unfold findConnector
  apply findList trackMarked_primrec
  change Primrec (fun z : PaintInput×ℕ =>
    decide ((center z.1.1.1 ((trackFor z.1).position z.2)).1=z.1.2.2.1 ∧
      z.1.2.2.2.1<(center z.1.1.1 ((trackFor z.1).position z.2)).2))
  have h : Primrec (fun z : PaintInput×ℕ => center z.1.1.1 ((trackFor z.1).position z.2)) :=
    center_primrec.comp ((by fun_prop : Primrec (fun z : PaintInput×ℕ => z.1.1.1)).pair
      (trackPosition_primrec Primrec.fst Primrec.snd))
  exact decideValue ((equalValues (Primrec.fst.comp h) (by fun_prop)).and (intLT (by fun_prop) (Primrec.snd.comp h)))

@[fun_prop] private theorem railLabel_primrec : Primrec (fun z : ℕ×ℕ => Rails.railLabel z.1 z.2) := by
  unfold Rails.railLabel
  fun_prop

private theorem intMin_primrec {α : Type*} [Primcodable α] {f g : α→ℤ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun z => min (f z) (g z)) :=
  (iteValue (intLE hf hg) hf hg).of_eq (fun _ => (min_def ..).symm)

private def fallbackColor (z : PaintInput) : ℕ :=
  let a := z.1.1
  let x := z.2.2.1
  let y := z.2.2.2.1
  let height := z.2.2.2.2
  let yy := min y (2*(a:ℤ)+4)
  if x<3*(a:ℤ)+2 then
    Rails.palette a 1 (tableRead a z.2.1.1) (tableRead a z.2.1.2) x yy height
  else if x=3*(a:ℤ)+2 ∨ x=(frameWidth a z.1.2.1 z.1.2.2:ℤ)-1 then
    Rails.planar a (tableRead a z.2.1.1) yy true
  else if height=1 ∧ y<2*(a:ℤ)+5 then
    Rails.planar a (tableRead a z.2.1.1) y true
  else 0

private theorem fallbackColor_primrec : Primrec fallbackColor := by
  have hm : Primrec (fun z : PaintInput => min z.2.2.2.1 (2*(z.1.1:ℤ)+4)) :=
    intMin_primrec (by fun_prop) (by fun_prop)
  have hL := palette_primrec.comp (show Primrec (fun z : PaintInput =>
    ((z.1.1,z.2.1.1,z.2.1.2),z.2.2.1,min z.2.2.2.1 (2*(z.1.1:ℤ)+4),z.2.2.2.2)) by fun_prop)
  have hR := planar_primrec.comp (show Primrec (fun z : PaintInput =>
    (z.1.1,z.2.1.1,min z.2.2.2.1 (2*(z.1.1:ℤ)+4),true)) by fun_prop)
  have hT := planar_primrec.comp (show Primrec (fun z : PaintInput =>
    (z.1.1,z.2.1.1,z.2.2.2.1,true)) by fun_prop)
  unfold fallbackColor
  dsimp only
  exact iteValue (by fun_prop) hL (iteValue (by fun_prop) hR (iteValue (by fun_prop) hT (Primrec.const 0)))

private theorem paintInput_primrec : Primrec paintInput := by
  have hrail : Primrec₂ (fun z : PaintInput => fun i : ℕ => Rails.railLabel z.1.1 i) :=
    by
      change Primrec (fun z : PaintInput×ℕ => Rails.railLabel z.1.1.1 z.2)
      exact railLabel_primrec.comp (show Primrec (fun z : PaintInput×ℕ => (z.1.1.1,z.2)) by fun_prop)
  have hEdge : Primrec₂ (fun z : PaintInput => fun (i : ℕ×ℕ) =>
      if z.2.2.2.2=0 then Rails.railLabel z.1.1 (i.1+1)
      else if i.2=0 then Rails.railLabel z.1.1 i.1 else 0) := by
    change Primrec (fun z : PaintInput×(ℕ×ℕ) => if z.1.2.2.2.2=0 then Rails.railLabel z.1.1.1 (z.2.1+1)
      else if z.2.2=0 then Rails.railLabel z.1.1.1 z.2.1 else 0)
    exact iteValue (by fun_prop) (railLabel_primrec.comp (show Primrec (fun z : PaintInput×(ℕ×ℕ) =>
      (z.1.1.1,z.2.1+1)) by fun_prop)) (iteValue (by fun_prop)
      (railLabel_primrec.comp (show Primrec (fun z : PaintInput×(ℕ×ℕ) => (z.1.1.1,z.2.1)) by fun_prop))
      (Primrec.const 0))
  have hConn : Primrec (fun z : PaintInput =>
      if z.2.2.2.2=0 then findConnector z.1.1 (trackFor z) (z.2.2.1,z.2.2.2.1) else none) :=
    iteValue (by fun_prop) paintConnector_primrec (Primrec.const none)
  exact (Primrec.option_casesOn paintVertex_primrec
    (Primrec.option_casesOn paintEdge_primrec
      (Primrec.option_casesOn hConn fallbackColor_primrec hrail) hEdge) hrail).of_eq (fun z => by
    unfold paintInput paint trackFor
    cases findVertex z.1.1 (foldedTrack (frameFoldHeight z.1.1) (frameGaps z.1.2.1 z.1.2.2)) (z.2.2.1,z.2.2.2.1)
    · cases findEdge z.1.1 (foldedTrack (frameFoldHeight z.1.1) (frameGaps z.1.2.1 z.1.2.2)) (z.2.2.1,z.2.2.2.1) with
      | none => cases (if z.2.2.2.2=0 then findConnector z.1.1
          (foldedTrack (frameFoldHeight z.1.1) (frameGaps z.1.2.1 z.1.2.2)) (z.2.2.1,z.2.2.2.1) else none) <;> rfl
      | some i => cases i; rfl
    · rfl)

end
end TranslationTiling.Rails.SparsePalette


namespace TranslationTiling.Rails.SparsePalette
open Compiler.Effective
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

abbrev FrameInput := (Tile 3×ℕ×List ℕ) × (List ℕ×List ℕ)

@[fun_prop] private theorem frameDepth_primrec : Primrec frameDepth := by
  unfold frameDepth
  fun_prop

private def frameScales (z : FrameInput) : Fin 3 → ℕ :=
  Thin.scales (frameWidth z.1.1.length z.1.2.1 z.1.2.2) (frameDepth z.1.1.length)

@[fun_prop] private theorem frameScales_primrec : Primrec frameScales := by
  apply piValue
  intro i
  fin_cases i
  · change Primrec (fun z : FrameInput => 2*frameWidth z.1.1.length z.1.2.1 z.1.2.2)
    fun_prop
  · change Primrec (fun z : FrameInput => 2*frameDepth z.1.1.length)
    fun_prop
  · exact Primrec.const 2

private theorem blockComputes (i : Fin 3) : Primrec (fun v : Lattice 3 => Thin.block v i) := by
  have hd := Rails.intDiv_primrec 2 (by decide)
  fin_cases i
  · change Primrec (fun v : Lattice 3 => v 0 / 2)
    exact hd.comp (by fun_prop)
  · change Primrec (fun v : Lattice 3 => v 1 / 2)
    exact hd.comp (by fun_prop)
  · change Primrec (fun v : Lattice 3 => v 2)
    fun_prop

private def shapePoint (z : FrameInput) (v : Lattice 3) : Lattice 3 :=
  Thin.modified (frameWidth z.1.1.length z.1.2.1 z.1.2.2) (frameDepth z.1.1.length)
    (slotCode z.1.1)
    (fun r => paintInput ((z.1.1.length,z.1.2.1,z.1.2.2),z.2,r 0,r 1,r 2)) v

private theorem shapePoint_primrec : Primrec (fun z : FrameInput×Lattice 3 => shapePoint z.1 z.2) := by
  have hd (i : Fin 3) : Primrec (fun z : FrameInput×Lattice 3 =>
      Thin.dent (frameWidth z.1.1.1.length z.1.1.2.1 z.1.1.2.2) (frameDepth z.1.1.1.length) i) := by
    fin_cases i
    · change Primrec (fun z : FrameInput×Lattice 3 =>
        point (2*(frameWidth z.1.1.1.length z.1.1.2.1 z.1.1.2.2:ℤ)-2) 1 0)
      fun_prop
    · change Primrec (fun z : FrameInput×Lattice 3 =>
        point 1 (2*(frameDepth z.1.1.1.length:ℤ)-2) 0)
      fun_prop
    · exact Primrec.const (point 1 1 1)
  have he (i : Fin 3) := equalValues Primrec.snd (hd i)
  have he' (i : Fin 3) :=
    equalValues Primrec.snd (Compiler.latticePlus (hd i) (Primrec.const (Thin.axis i)))
  have hx : Primrec (fun z : FrameInput×Lattice 3 => z.1.1.1) := by fun_prop
  have hframe : Primrec (fun z : FrameInput×Lattice 3 => (z.1.1.1.length,z.1.1.2.1,z.1.1.2.2)) :=
    by fun_prop
  have hxyz : Primrec (fun z : FrameInput×Lattice 3 =>
      (Thin.block z.2 0,Thin.block z.2 1,Thin.block z.2 2)) :=
    (blockComputes 0).comp Primrec.snd |>.pair
      (((blockComputes 1).comp Primrec.snd).pair ((blockComputes 2).comp Primrec.snd))
  have hco := paintInput_primrec.comp (hframe.pair ((Primrec.snd.comp Primrec.fst).pair hxyz))
  have hs := slotCode_primrec.comp (hx.pair hco)
  have hb := Compiler.latticePlus (FourLayer.gridMap_primrec.comp
    ((frameScales_primrec.comp Primrec.fst).pair hs)) Primrec.snd
  exact iteValue (he 0) (Primrec.const _) (iteValue (he 1) (Primrec.const _)
    (iteValue (he 2) (Primrec.const _) (iteValue (he' 0) (Primrec.const _)
      (iteValue (he' 1) (Primrec.const _) hb))))

private def frameShapeList (z : FrameInput) : Tile 3 :=
  (List.range (2*frameWidth z.1.1.length z.1.2.1 z.1.2.2)).flatMap fun (x : ℕ) =>
    (List.range (2*frameDepth z.1.1.length)).flatMap fun (y : ℕ) =>
      (List.range 2).map fun (k : ℕ) => shapePoint z (point x y k)

@[fun_prop] private theorem frameShapeList_primrec : Primrec frameShapeList := by
  unfold frameShapeList
  apply flatMapList (by fun_prop)
  apply flatMapList (by fun_prop)
  apply mapList (Primrec.const (List.range 2))
  have hxy : Primrec (fun z : ((FrameInput×ℕ)×ℕ)×ℕ =>
      ((z.1.1.2:ℤ),(z.1.2:ℤ),(z.2:ℤ))) := by fun_prop
  exact shapePoint_primrec.comp ((by fun_prop : Primrec (fun z : ((FrameInput×ℕ)×ℕ)×ℕ => z.1.1.1)).pair (point_primrec.comp hxy))

private def frameInput (z : Tile 3×ℕ×List ℕ) : FrameInput := (z,FourLayer.matching z.1)

private theorem frameInput_computable : Computable frameInput :=
  Computable.id.pair (FourLayer.matching_computable.comp Computable.fst)

/-- Construction of a finite tile from its sparse frame is effective. -/
theorem assembleFrame_computable :
    Computable (fun z : Tile 3×Tile 3×ℕ×List ℕ => assembleFrame z.2.1 z.2.2.1 z.2.2.2 z.1) := by
  let combine (z : Tile 3×Tile 3×(Fin 3→ℕ)) :=
    z.1.flatMap fun u => z.2.1.map fun v => FourLayer.gridMap z.2.2 u+v
  have ha : Primrec combine := by unfold combine; fun_prop
  have hs := (frameShapeList_primrec.pair frameScales_primrec).to_comp.comp
    (frameInput_computable.comp (Computable.snd : Computable (Prod.snd : Tile 3×Tile 3×ℕ×List ℕ → Tile 3×ℕ×List ℕ)))
  have hd : Computable (fun z : Tile 3×Tile 3×ℕ×List ℕ => z.1.dedup) :=
    (dedup_primrec (α:=Lattice 3)).to_comp.comp Computable.fst
  apply ((dedup_primrec (α:=Lattice 3)).to_comp.comp (ha.to_comp.comp (hd.pair hs))).of_eq
  intro z
  unfold combine frameShapeList frameInput frameScales assembleFrame SparseAssembly.assemble
    SparseAssembly.shapeList frameColor shapePoint
  rfl

end
end TranslationTiling.Rails.SparsePalette
