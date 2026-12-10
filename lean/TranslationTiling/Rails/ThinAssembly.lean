import TranslationTiling.Rails.ThinEffective
import TranslationTiling.Rails.ThinContacts
import TranslationTiling.Rails.SlotAssembly

namespace TranslationTiling.Rails.Thin
open Compiler.Effective
open FourLayer (gridMap gridCoset matching matching_spec tablePermutation tablePermutation_match)
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def layout (X : Tile 3) (B : ℕ) : LayoutInput :=
  let m := matching X
  (X,B+1,m.1,schedule (X.length,m.1,m.2))

private theorem layout_computable : Computable (fun z : Tile 3×ℕ => layout z.1 z.2) := by
  have hx : Computable (fun z : Tile 3 × ℕ => z.1) := Computable.fst
  have hm := FourLayer.matching_computable.comp hx
  have ht : Computable (fun z : Tile 3×ℕ => (z.1.length,(matching z.1).1,(matching z.1).2)) :=
    (Primrec.list_length.to_comp.comp hx).pair ((Computable.fst.comp hm).pair (Computable.snd.comp hm))
  exact hx.pair ((show Primrec (fun z : Tile 3×ℕ => z.2+1) by fun_prop).to_comp.pair
    ((Computable.fst.comp hm).pair (schedule_computable.comp ht)))

def assemble (E X : Tile 3) (B : ℕ) : Tile 3 :=
  let z := layout X B
  (E.dedup.flatMap fun u => (shapeList z).map fun v => gridMap (boxScales z) u+v).dedup

private abbrev AssembleArgs := Tile 3×Tile 3×ℕ
private abbrev AssembleParts := Tile 3×Tile 3×(Fin 3→ℕ)

theorem assemble_computable : Computable (fun z : Tile 3×Tile 3×ℕ => assemble z.1 z.2.1 z.2.2) := by
  let combine (z : AssembleParts) := z.1.flatMap fun u => z.2.1.map fun v => gridMap z.2.2 u+v
  let parts (z : AssembleArgs) : AssembleParts := (z.1.dedup,shapeList (layout z.2.1 z.2.2),
    boxScales (layout z.2.1 z.2.2))
  have hc := layout_computable.comp
    (Computable.snd : Computable (Prod.snd : Tile 3×Tile 3×ℕ → Tile 3×ℕ))
  have hs := (shapeList_primrec.pair boxScales_primrec).to_comp.comp hc
  have ha : Primrec combine := by unfold combine; fun_prop
  have hd : Computable (fun z : AssembleArgs => z.1.dedup) :=
    (dedup_primrec (α:=Lattice 3)).to_comp.comp Computable.fst
  have hp : Computable parts := hd.pair hs
  have hh : Computable (fun z : AssembleArgs => (combine (parts z)).dedup) :=
    (dedup_primrec (α:=Lattice 3)).to_comp.comp (ha.to_comp.comp hp)
  exact hh.of_eq (fun _ => rfl)

def shellCap (a B : ℕ) : ℕ := 8*(4*a*a+B+8)*(a+5)

def twoBandCap (a B : ℕ) : ℕ := 16*(3*a+B+7)*(2*a+5)

def bestCap (a B : ℕ) : ℕ := min (twoBandCap a B) (shellCap a B)

def assembleBest (E X : Tile 3) (B : ℕ) :=
  if shellCap X.length B ≤ twoBandCap X.length B then assemble E X B
  else SlotAssembly.assemble E X B

theorem assembleBest_computable :
    Computable (fun z : Tile 3×Tile 3×ℕ => assembleBest z.1 z.2.1 z.2.2) := by
  let choose (z : (Tile 3×Tile 3×ℕ)×(Tile 3×Tile 3)) :=
    if shellCap z.1.2.1.length z.1.2.2 ≤ twoBandCap z.1.2.1.length z.1.2.2 then z.2.1 else z.2.2
  have h : Primrec choose := by unfold choose shellCap twoBandCap; fun_prop
  let f (z : Tile 3×Tile 3×ℕ) :=
    (z, assemble z.1 z.2.1 z.2.2, SlotAssembly.assemble z.1 z.2.1 z.2.2)
  have hf : Computable f := Computable.id.pair (assemble_computable.pair SlotAssembly.assemble_computable)
  exact (h.to_comp.comp hf).of_eq (fun _ => rfl)

section
variable (X : Tile 3) (B : ℕ)
variable [NeZero X.length]
variable (hX : SlotAssembly.Valid X)
local notation "planarCount" => X.length
local notation "railCount" => (B+1)
local notation "eastMatch" => Prod.fst (matching X)
local notation "northMatch" => Prod.snd (matching X)
local notation "routeMoves" => schedule (planarCount,eastMatch,northMatch)
local notation "W" => width railCount routeMoves
local notation "H" => depth planarCount
local notation "s" => scales W H
local notation "S" => Shape W H (slotCode X) (color planarCount railCount eastMatch routeMoves)
local notation "M" => MicroFiber planarCount railCount eastMatch routeMoves

private theorem width_pos : 3≤W := by unfold width; omega
private theorem depth_pos : 3≤H := by unfold depth; omega

theorem mem_assemble (E : Tile 3) (v : Lattice 3) :
    v∈assemble E X B ↔ ∃ u∈E, ∃ r∈S, v=gridMap s u+r := by
  simp only [assemble,List.mem_dedup,List.mem_flatMap,List.mem_map,eq_comm]
  change (∃ u∈E, ∃ r∈shapeList (layout X B), v=gridMap s u+r) ↔ _
  simp only [shapeList_mem,layout]

include hX in
theorem length_le (E : Tile 3) (A : ℕ) (ha : planarCount≤A) :
    (assemble E X B).length≤E.dedup.length*shellCap A B := by
  have hm := matching_spec X (SlotAssembly.required X hX)
  have hroute := (schedule_specs (NeZero.pos planarCount) hm.1 hm.2.1).1
  have hW : W≤4*A*A+B+8 := by
    have hmul : 2*(2*planarCount*planarCount) ≤ 4*A*A := by nlinarith [Nat.mul_le_mul ha ha]
    unfold width routingWidth
    omega
  have h₁ : (shapeList (layout X B)).length≤shellCap A B := by
    rw [shapeList_length]
    change 8*W*H ≤ shellCap A B
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hW) (by unfold depth; omega)
  unfold assemble
  rw [←List.card_toFinset]
  apply (List.toFinset_card_le _).trans
  simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate]
  exact Nat.mul_le_mul_left _ h₁

include hX in
theorem correct (E : Tile 3) : TranslationTiling.Tiles (assemble E X B) ↔ TranslationTiling.Tiles E := by
  have he : {v | v∈assemble E X B}=Assembly (gridMap s) {u | u∈E} S := by
    ext v
    exact mem_assemble X B E v
  change (∃ C,ExactTiling C {v | v∈assemble E X B}) ↔ _
  rw [he]
  apply (shell_assembly_iff _ (FourLayer.gridMap_injective (scales_pos (width_pos X B) (depth_pos X))) _ _
    (fundamental (width_pos X B) (depth_pos X) _ _) ?_).symm
  intro C hC
  exact rigidity (width_pos X B) (depth_pos X) _ _ (SlotAssembly.slot_zero X hX)
    (padded_zero planarCount railCount eastMatch routeMoves (NeZero.pos planarCount)) C hC

theorem nonempty (E : Tile 3) (hne : E≠[]) : assemble E X B≠[] := by
  have hfund := fundamental (width_pos X B) (depth_pos X) (slotCode X) (color planarCount railCount eastMatch routeMoves)
  obtain ⟨⟨_,r⟩,_⟩ := hfund.2 0
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil E hne
  have hv := (mem_assemble X B E _).mpr ⟨u,hu,r,r.property,rfl⟩
  intro he
  rw [he] at hv
  exact List.not_mem_nil hv

private theorem micro_mem {j : ℕ} {r : Lattice 3} (hr : M j r) :
    gridMap s (slotCode X j)+r∈S := by
  obtain ⟨hb,hc,hd⟩ := micro_iff.mp hr
  exact shape_mem_iff.mpr ⟨r,hb,by rw [modified_of_not_cut hd,relocate,hc]⟩

include hX in
private theorem within_micro {j : ℕ} {r t : Lattice 3} (hr : M j r) (ht : M j t) :
    FacePath S (gridMap s (slotCode X j)+r) (gridMap s (slotCode X j)+t) := by
  have hm := matching_spec X (SlotAssembly.required X hX)
  have hs := schedule_specs (NeZero.pos planarCount) hm.1 hm.2.1
  have path := fiber_connected (NeZero.pos planarCount) hs.2.2.2.1 hs.2.2.1 hs.2.1 hs.2.2.2.2 hr.1 ht.1
  have path' := (to_core hr).trans ((lift_path (NeZero.pos planarCount) path).trans (to_core ht).reverse)
  apply Relation.ReflTransGen.lift (fun r => gridMap s (slotCode X j)+r) _ r t path'
  intro u v huv
  exact ⟨micro_mem X B huv.1,micro_mem X B huv.2.1,Kim.adjacent_add_left _ huv.2.2⟩

def At (j : ℕ) (v : Lattice 3) : Prop :=
  (∃ r, M j r ∧ v=gridMap s (slotCode X j)+r) ∨
    j=0 ∧ ((∃ i, v=tip i) ∨ ∃ i : Fin 3, i≠2 ∧ v=tip i+axis i)

private theorem shape_at {v : Lattice 3} (hv : v∈S) : ∃ j, At X B j v := by
  obtain ⟨r,hr,he⟩ := shape_mem_iff.mp hv
  unfold modified at he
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
    exact ⟨color planarCount railCount eastMatch routeMoves (block r),Or.inl ⟨r,micro_iff.mpr ⟨hr,rfl,h⟩,he⟩⟩

include hX in
private theorem used_at {j : ℕ} {v : Lattice 3} (h : At X B j v) : Rails.Used planarCount railCount j := by
  rcases h with ⟨r,hr,_⟩ | ⟨rfl,_⟩
  · have hm := matching_spec X (SlotAssembly.required X hX)
    have hs := schedule_specs (NeZero.pos planarCount) hm.1 hm.2.1
    exact used_color (NeZero.pos planarCount) hs.2.2.2.1 hs.2.2.1 hs.2.1 hs.2.2.2.2 hr.1
  · exact Or.inl (NeZero.pos planarCount)

include hX in
private theorem attach_bump {i : Fin 3} :
    ∃ r, M 0 r ∧ FacePath S (tip i) r ∧
      (i≠2 → FacePath S (tip i+axis i) r) := by
  let r := ![point 0 1 0,point 1 0 0,point 1 1 0] i
  have hr : FourLayer.Rect s r ∧ Padded W H r ∧ ¬Cut W H r := by
    have hw := width_pos X B
    have hh := depth_pos X
    have hx : 0 ≤ r 0 ∧ r 0 ≤ 1 := by fin_cases i <;> decide
    have hy : 0 ≤ r 1 ∧ r 1 ≤ 1 := by fin_cases i <;> decide
    have hz : r 2=0 := by fin_cases i <;> rfl
    rw [rect_iff,Padded,cut_iff]
    omega
  have hr' : M 0 r := micro_iff.mpr ⟨hr.1,padded_zero planarCount railCount eastMatch routeMoves (NeZero.pos planarCount) r hr.1 hr.2.1,hr.2.2⟩
  have hmem := fixed_mem (slotCode X) (color planarCount railCount eastMatch routeMoves) (SlotAssembly.slot_zero X hX)
    (padded_zero planarCount railCount eastMatch routeMoves (NeZero.pos planarCount)) hr.1 hr.2.1 hr.2.2
  have ht := tip_mem (width_pos X B) (depth_pos X) (slotCode X) (color planarCount railCount eastMatch routeMoves) i
  by_cases hi : i=2
  · refine ⟨r,hr',FacePath.step ht hmem ⟨i,Or.inl ?_⟩,fun h => (h hi).elim⟩
    simp [r,hi,coordinates_eq,tip,axis]
  · have ho := outer_mem (width_pos X B) (depth_pos X) (slotCode X) (color planarCount railCount eastMatch routeMoves) i hi
    have hp : FacePath S (tip i+axis i) r :=
      FacePath.step ho hmem ⟨i,Or.inl (by
        fin_cases i <;> (try contradiction) <;> simp [r,coordinates_eq,tip,axis])⟩
    exact ⟨r,hr',(FacePath.step ht ho ⟨i,Or.inl rfl⟩).trans hp,fun _ => hp⟩

include hX in
private theorem attach_at {j : ℕ} {v : Lattice 3} (h : At X B j v) :
    ∃ r, M j r ∧ FacePath S v (gridMap s (slotCode X j)+r) := by
  rcases h with ⟨r,hr,rfl⟩ | ⟨rfl,⟨i,rfl⟩|⟨i,hi,rfl⟩⟩
  · exact ⟨r,hr,.refl⟩
  · obtain ⟨r,hr,hp,_⟩ := attach_bump X B hX (i:=i)
    exact ⟨r,hr,by simpa [SlotAssembly.slot_zero X hX] using hp⟩
  · obtain ⟨r,hr,_,hp⟩ := attach_bump X B hX (i:=i)
    exact ⟨r,hr,by simpa [SlotAssembly.slot_zero X hX] using hp hi⟩

include hX in
private theorem within_at {j : ℕ} {u v : Lattice 3} (hu : At X B j u) (hv : At X B j v) :
    FacePath S u v := by
  obtain ⟨r,hr,hu'⟩ := attach_at X B hX hu
  obtain ⟨t,ht,hv'⟩ := attach_at X B hX hv
  exact hu'.trans ((within_micro X B hX hr ht).trans hv'.reverse)

include hX in
private theorem boundary_ports {i j : ℕ} (hi : Rails.Used planarCount railCount i) (hj : Rails.Used planarCount railCount j)
    (k : Fin 3) (he : slotCode X j=slotCode X i+axis k) :
    ∃ r t, M i r ∧ M j t ∧ r+axis k=gridMap s (axis k)+t := by
  have hm := matching_spec X (SlotAssembly.required X hX)
  rcases SlotAssembly.slot_neighbor X hX railCount i j hi hj k he with ⟨hk,hi,hj⟩ | ⟨rfl,r,_,hr,rfl,rfl⟩
  · have hp : FourLayer.slots X ⟨j,hj⟩=FourLayer.slots X ⟨i,hi⟩+axis k := by
      rwa [←SlotAssembly.slot_small X hX ⟨j,hj⟩,←SlotAssembly.slot_small X hX ⟨i,hi⟩]
    rcases hk with rfl | rfl
    · have hh := congrArg Fin.val (tablePermutation_match _ _ hm.1 0 hm.2.2.1 ⟨i,hi⟩ ⟨j,hj⟩ hp)
      have he' : (eastMatch).getD j 0=i := hh
      simpa only [he'] using
        (x_ports (p:=eastMatch) (l:=routeMoves) (b:=railCount) hj)
    · have hh := congrArg Fin.val (tablePermutation_match _ _ hm.2.1 1 hm.2.2.2 ⟨i,hi⟩ ⟨j,hj⟩ hp)
      have hs := schedule_specs (NeZero.pos planarCount) hm.1 hm.2.1
      have he' : (northMatch).getD j 0=i := hh
      simpa only [he'] using
        (y_ports (p:=eastMatch) (q:=northMatch) (l:=routeMoves) (b:=railCount) (NeZero.pos planarCount) hj
          (fun x hx => (hs.2.2.2.1 x hx).1) (hs.2.2.2.2 j hj))
  · exact z_ports hr

include hX in
private theorem edge {i j : ℕ} (hi : Rails.Used planarCount railCount i) (hj : Rails.Used planarCount railCount j)
    (k : Fin 3) (he : slotCode X j=slotCode X i+axis k)
    {u v : Lattice 3} (hu : At X B i u) (hv : At X B j v) : FacePath S u v := by
  obtain ⟨r,t,hr,ht,hab⟩ := boundary_ports X B hX hi hj k he
  have hr' : At X B i (gridMap s (slotCode X i)+r) := Or.inl ⟨r,hr,rfl⟩
  have ht' : At X B j (gridMap s (slotCode X j)+t) := Or.inl ⟨t,ht,rfl⟩
  have adj : FaceAdjacent (gridMap s (slotCode X i)+r) (gridMap s (slotCode X j)+t) := by
    refine ⟨k,Or.inl ?_⟩
    change _ = (gridMap s (slotCode X i)+r)+axis k
    rw [he,map_add]
    calc
      _ = gridMap s (slotCode X i)+(gridMap s (axis k)+t) := by abel
      _ = _ := by rw [←hab]; abel
  exact (within_at X B hX hu hr').trans
    ((FacePath.step (micro_mem X B hr) (micro_mem X B ht) adj).trans (within_at X B hX ht' hv))

include hX in
private theorem shell_connected
    (hconn : ∀ v∈X, FacePath {v | v∈X} v 0) :
    ∀ u∈S, ∀ v∈S, FacePath S u v := by
  have route {c d : Lattice 3} (h : FacePath (fun v => ∃ k, Rails.Used planarCount railCount k ∧ slotCode X k=v) c d) :
      ∀ i j, Rails.Used planarCount railCount i → Rails.Used planarCount railCount j → slotCode X i=c → slotCode X j=d →
        ∀ u v, At X B i u → At X B j v → FacePath S u v := by
    induction h with
    | refl =>
      intro i j hi hj hc hd u v hu hv
      have h := SlotAssembly.slot_injective X hX railCount i j hi hj (hc.trans hd.symm)
      subst j
      exact within_at X B hX hu hv
    | @tail c d _ hcd ih =>
      intro i j hi hj hc hd u v hu hv
      obtain ⟨m,hm,hm'⟩ := hcd.1
      obtain ⟨k,he|he⟩ := hcd.2.2
      · have hh : slotCode X j=slotCode X m+axis k := by rw [hm',hd]; exact he
        obtain ⟨r,_,hr,_,_⟩ := boundary_ports X B hX hm hj k hh
        have hr' : At X B m (gridMap s (slotCode X m)+r) := Or.inl ⟨r,hr,rfl⟩
        exact (ih i m hi hm hc hm' u _ hu hr').trans (edge X B hX hm hj k hh hr' hv)
      · have hh : slotCode X m=slotCode X j+axis k := by rw [hm',hd]; exact he
        obtain ⟨_,r,_,hr,_⟩ := boundary_ports X B hX hj hm k hh
        have hr' : At X B m (gridMap s (slotCode X m)+r) := Or.inl ⟨r,hr,rfl⟩
        exact (ih i m hi hm hc hm' u _ hu hr').trans ((edge X B hX hj hm k hh hv hr').reverse)
  intro u hu v hv
  obtain ⟨i,hi⟩ := shape_at X B hu
  obtain ⟨j,hj⟩ := shape_at X B hv
  have hi' := used_at X B hX hi
  have hj' := used_at X B hX hj
  exact route (SlotAssembly.slot_path X hX B hconn i j hi' hj') i j hi' hj' rfl rfl u v hi hj

include hX in
private theorem contact {u v : Lattice 3} (h : SlotAssembly.Hop X B u v) :
    ∃ r∈S, ∃ t∈S, FaceAdjacent (gridMap s u+r) (gridMap s v+t) := by
  have hm := matching_spec X (SlotAssembly.required X hX)
  have forward (u v : Lattice 3) (h : SlotAssembly.Hop X B u v) (hle : u 2≤v 2) :
      ∃ r∈S, ∃ t∈S, FaceAdjacent (gridMap s u+r) (gridMap s v+t) := by
    obtain ⟨j,hj⟩ := (FourLayer.mem_range_slots X _).mpr h.2.1
    let k := (v 2-u 2).toNat
    have hk : k<railCount := by have := h.1; dsimp [k]; omega
    have he : u+slotCode X (Rails.railLabel planarCount k)=v+slotCode X j.val := by
      rw [SlotAssembly.slot_rail X hX,SlotAssembly.slot_small X hX,hj,coordinates_eq]
      simp [k]
      omega
    obtain ⟨r,t,hr,ht,hab⟩ := internal_ports (l:=routeMoves) hk j.isLt hm.1
    refine ⟨_,micro_mem X B hr,_,micro_mem X B ht,2,Or.inl ?_⟩
    change _ = _ + axis 2
    have eq := congrArg (gridMap s) he
    rw [map_add,map_add] at eq
    rw [hab]
    calc
      _ = (gridMap s v+gridMap s (slotCode X j.val))+r+axis 2 := by abel
      _ = _ := by rw [←eq]; abel
  by_cases hle : u 2≤v 2
  · exact forward u v h hle
  · obtain ⟨r,hr,t,ht,he⟩ := forward v u h.symm (by omega)
    exact ⟨t,ht,r,hr,FacePath.adjacent_symm he⟩

include hX in
theorem connected (E : Tile 3)
    (hc : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hE : ∀ u∈E, ∀ v∈E, Relation.ReflTransGen
      (fun u v => u∈E ∧ v∈E ∧ SlotAssembly.Hop X B u v) u v) :
    FaceConnected (assemble E X B) := by
  intro x hx y hy
  obtain ⟨u,hu,r,hr,rfl⟩ := (mem_assemble X B E x).mp hx
  obtain ⟨v,hv,t,ht,rfl⟩ := (mem_assemble X B E y).mp hy
  have within (w : Lattice 3) (hw : w∈E) (c d : Lattice 3) (hc' : c∈S) (hd : d∈S) :
      FacePath {x | x∈assemble E X B} (gridMap s w+c) (gridMap s w+d) := by
    apply Relation.ReflTransGen.lift (fun z => gridMap s w+z) _ c d
      (shell_connected X B hX hc c hc' d hd)
    intro c d hcd
    exact ⟨(mem_assemble X B E _).mpr ⟨w,hw,c,hcd.1,rfl⟩,
      (mem_assemble X B E _).mpr ⟨w,hw,d,hcd.2.1,rfl⟩,Kim.adjacent_add_left _ hcd.2.2⟩
  have route (w : Lattice 3) (hw : w∈E)
      (h : Relation.ReflTransGen (fun u v => u∈E ∧ v∈E ∧ SlotAssembly.Hop X B u v) u w) :
      ∀ d∈S, FacePath {x | x∈assemble E X B} (gridMap s u+r) (gridMap s w+d) := by
    induction h with
    | refl => exact fun d hd => within u hu r d hr hd
    | @tail w w' h hstep ih =>
      intro d hd
      obtain ⟨c,hc',e,he,hface⟩ := contact X B hX hstep.2.2
      exact (ih hstep.1 c hc').trans ((FacePath.step
        ((mem_assemble X B E _).mpr ⟨w,hstep.1,c,hc',rfl⟩)
        ((mem_assemble X B E _).mpr ⟨w',hstep.2.1,e,he,rfl⟩) hface).trans
        (within w' hstep.2.1 e d he hd))
  exact route v hv (hE u hu v hv) t ht

include hX in
theorem assembleBest_nonempty (E : Tile 3) (he : E≠[]) : assembleBest E X B≠[] := by
  unfold assembleBest
  split
  · exact nonempty X B E he
  · exact SlotAssembly.nonempty X hX E B he

include hX in
theorem assembleBest_correct (E : Tile 3) :
    TranslationTiling.Tiles (assembleBest E X B) ↔ TranslationTiling.Tiles E := by
  unfold assembleBest
  split
  · exact correct X B hX E
  · exact SlotAssembly.correct X hX E B

include hX in
theorem assembleBest_connected (E : Tile 3)
    (hc : ∀ v∈X, FacePath {v | v∈X} v 0)
    (hE : ∀ u∈E, ∀ v∈E, Relation.ReflTransGen
      (fun u v => u∈E ∧ v∈E ∧ SlotAssembly.Hop X B u v) u v) :
    FaceConnected (assembleBest E X B) := by
  unfold assembleBest
  split
  · exact connected X B hX E hc hE
  · exact SlotAssembly.connected X hX E B hc hE

include hX in
theorem assembleBest_length (E : Tile 3) (A : ℕ) (ha : planarCount≤A) :
    (assembleBest E X B).length ≤ E.dedup.length * bestCap A B := by
  have h : (assembleBest E X B).length ≤ E.dedup.length * bestCap planarCount B := by
    unfold assembleBest bestCap
    split
    · rename_i he
      rw [min_eq_right he]
      exact length_le X B hX E planarCount le_rfl
    · rename_i he
      rw [min_eq_left (by omega)]
      exact SlotAssembly.length_le_twoLayer X hX E B planarCount le_rfl
  apply h.trans
  apply Nat.mul_le_mul_left
  unfold bestCap
  apply min_le_min
  · unfold twoBandCap
    gcongr
  · unfold shellCap
    gcongr

end
end
end TranslationTiling.Rails.Thin
