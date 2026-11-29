import LeanWang.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TranslationTiling.Compiler.EffectiveArithmetic

namespace TranslationTiling.Compiler.PeriodicWangLayout

open LeanWang

abbrev Plane := ℤ × ℤ
abbrev Role (L : ℕ) := ZMod L × ZMod L

variable {L : ℕ} [NeZero L]

private def coordinateTag (p : Role L) := Nat.pair p.1.val p.2.val

private theorem coordinateTag_injective : Function.Injective (coordinateTag (L:=L)) := by
  intro p q h
  change Nat.pair p.1.val p.2.val = Nat.pair q.1.val q.2.val at h
  rw [Nat.pair_eq_pair] at h
  exact Prod.ext (ZMod.val_injective _ h.1) (ZMod.val_injective _ h.2)

private def east (p : Role L) : Role L := (p.1+1,p.2)
private def north (p : Role L) : Role L := (p.1,p.2+1)

private def tag (p : Role L) : WangTile :=
  ⟨coordinateTag (north p),coordinateTag p,coordinateTag (east p),coordinateTag p⟩

def tiles (rules : Role L → TileSet) : TileSet :=
  (List.range L).flatMap fun (i : ℕ) => (List.range L).flatMap fun (j : ℕ) =>
    (rules (i,j)).map (WangTile.product (tag ((i : ZMod L),(j : ZMod L))))

open Compiler.Effective in
theorem tiles_primrec {α : Type*} [Primcodable α] (len : α → ℕ) [∀ a, NeZero (len a)]
    (rules : (a : α) → Role (len a) → TileSet) (hL : Primrec len)
    (hr : Primrec (fun p : α × ℕ × ℕ => rules p.1 (p.2.1,p.2.2))) :
    Primrec (fun a => tiles (rules a)) := by
  unfold tiles
  refine flatMapList (Primrec.list_range.comp hL) ?_
  refine flatMapList (Primrec.list_range.comp (hL.comp Primrec.fst)) ?_
  have hRules : Primrec (fun z : (α × ℕ) × ℕ => rules z.1.1 (z.1.2,z.2)) :=
    hr.comp (show Primrec (fun z : (α × ℕ) × ℕ => (z.1.1,z.1.2,z.2)) by fun_prop)
  apply mapList hRules
  let pairAt (p : ((α × ℕ) × ℕ) × WangTile) (dx dy : ℕ) :=
    Nat.pair ((p.1.1.2+dx)%len p.1.1.1) ((p.1.2+dy)%len p.1.1.1)
  have hp (dx dy : ℕ) : Primrec (fun p => pairAt p dx dy) := by
    unfold pairAt
    exact Primrec₂.natPair.comp (by fun_prop) (by fun_prop)
  have ht : Primrec (fun p : ((α × ℕ) × ℕ) × WangTile => tag ((p.1.1.2 : ZMod (len p.1.1.1)),p.1.2)) := by
    have hf := (WangTile.ofTuple_primrec.comp ((hp 0 1).pair ((hp 0 0).pair ((hp 1 0).pair (hp 0 0)))))
    apply hf.of_eq
    intro p
    have hz (a : ℕ) : (a : ZMod (len p.1.1.1))+1 = ((a+1 : ℕ) : ZMod (len p.1.1.1)) := by simp
    simp only [pairAt,tag,coordinateTag,east,north,WangTile.ofTuple,hz,ZMod.val_natCast,add_zero]
  exact WangTile.product_primrec.comp (ht.pair Primrec.snd)

private theorem mem_tiles {rules : Role L → TileSet} {t : WangTile} :
    t ∈ tiles rules ↔ ∃ p : Role L, ∃ s ∈ rules p, WangTile.product (tag p) s = t := by
  unfold tiles
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
    obtain ⟨s,hs,he⟩ := List.mem_map.mp hj
    exact ⟨(i,j),s,hs,he⟩
  · rintro ⟨p,s,hs,rfl⟩
    refine List.mem_flatMap.mpr ⟨p.1.val,List.mem_range.mpr (ZMod.val_lt _),?_⟩
    refine List.mem_flatMap.mpr ⟨p.2.val,List.mem_range.mpr (ZMod.val_lt _),?_⟩
    simpa only [ZMod.natCast_zmod_val] using
      (List.mem_map.mpr ⟨s,hs,rfl⟩ :
        WangTile.product (tag p) s ∈ (rules p).map (WangTile.product (tag p)))

def atRole (p : Plane) : Role L := ((p.1 : ZMod L),(p.2 : ZMod L))

omit [NeZero L] in
private theorem atRole_east (p : Plane) : atRole (L:=L) (p.1+1,p.2) = east (atRole p) := by
  simp [atRole,east]

omit [NeZero L] in
private theorem atRole_north (p : Plane) : atRole (L:=L) (p.1,p.2+1) = north (atRole p) := by
  simp [atRole,north]

private theorem int_constant {α : Type*} (f : ℤ → α) (h : ∀ x, f (x+1) = f x) :
    ∀ x, f x = f 0 := by
  intro x
  refine Int.induction_on x rfl ?_ ?_
  · intro i hi
    exact (h i).trans hi
  · intro i hi
    have he := h ((- (i : ℤ))-1)
    rw [sub_add_cancel] at he
    exact he.symm.trans hi

omit [NeZero L] in
private theorem roles_shift (p : Plane → Role L)
    (he : ∀ x : Plane, p (x.1+1,x.2) = east (p x))
    (hn : ∀ x : Plane, p (x.1,x.2+1) = north (p x)) :
    ∀ x, p x = atRole x + p (0,0) := by
  let f (x : Plane) := p x - atRole x
  have eh (x : Plane) : f (x.1+1,x.2) = f x := by
    simp only [f,he,atRole_east,east]
    apply Prod.ext <;> simp
  have nh (x : Plane) : f (x.1,x.2+1) = f x := by
    simp only [f,hn,atRole_north,north]
    apply Prod.ext <;> simp
  intro x
  have h0 := int_constant (fun a => f (a,x.2)) (fun a => eh (a,x.2)) x.1
  have h1 := int_constant (fun b => f (0,b)) (fun b => nh (0,b)) x.2
  have hh : p x - atRole x = p (0,0) := by
    have hz : atRole (L:=L) (0,0) = 0 := by
      apply Prod.ext <;> simp [atRole]
    simpa [f,hz] using h0.trans h1
  exact (sub_eq_iff_eq_add.mp hh).trans (add_comm ..)

/-- Position tags enforce the local rule at the prescribed periodic coordinates,
after translating the tiling to fix its phase at the origin. -/
theorem tilesPlane_iff (rules : Role L → TileSet) :
    TilesPlane (tiles rules) ↔ ∃ a : Plane → WangTile,
      (∀ p, a p ∈ rules (atRole p)) ∧
      (∀ p : Plane, (a p).HMatches (a (p.1+1,p.2))) ∧
      (∀ p : Plane, (a p).VMatches (a (p.1,p.2+1))) := by
  constructor
  · rintro ⟨a,he,hn⟩
    have hm (x : Plane) := mem_tiles.mp (a x).property
    choose p s hs hprod using hm
    have eh (x : Plane) : p (x.1+1,x.2) = east (p x) := by
      have h := he x
      rw [← hprod x,← hprod (x.1+1,x.2),WangTile.HMatches_product_iff] at h
      exact coordinateTag_injective h.1.symm
    have nh (x : Plane) : p (x.1,x.2+1) = north (p x) := by
      have h := hn x
      rw [← hprod x,← hprod (x.1,x.2+1),WangTile.VMatches_product_iff] at h
      exact coordinateTag_injective h.1.symm
    let d : Plane := (-((p (0,0)).1.val : ℤ),-((p (0,0)).2.val : ℤ))
    have hp (x : Plane) : p (x+d) = atRole x := by
      rw [roles_shift p eh nh]
      apply Prod.ext <;> simp [atRole,d]
    refine ⟨fun x => s (x+d),fun x => hp x ▸ hs (x+d),?_,?_⟩
    · intro x
      have h := he (x+d)
      rw [← hprod (x+d),← hprod ((x+d).1+1,(x+d).2),WangTile.HMatches_product_iff] at h
      convert h.2 using 2
      apply Prod.ext <;> simp [add_right_comm]
    · intro x
      have h := hn (x+d)
      rw [← hprod (x+d),← hprod ((x+d).1,(x+d).2+1),WangTile.VMatches_product_iff] at h
      convert h.2 using 2
      apply Prod.ext <;> simp [add_right_comm]
  · rintro ⟨a,hm,he,hn⟩
    refine ⟨fun x => ⟨WangTile.product (tag (atRole x)) (a x),
      mem_tiles.mpr ⟨atRole x,a x,hm x,rfl⟩⟩,?_ ,?_⟩
    · intro x
      exact (WangTile.HMatches_product_iff ..).mpr ⟨by simp [WangTile.HMatches,tag,atRole_east],he x⟩
    · intro x
      exact (WangTile.VMatches_product_iff ..).mpr ⟨by simp [WangTile.VMatches,tag,atRole_north],hn x⟩


/-- The outgoing pair for `true`, or the incoming pair for `false`. -/
def colorPair (outgoing : Bool) (tile : WangTile) : ℕ × ℕ :=
  if outgoing then (tile.e,tile.n) else (tile.w,tile.s)

def alphabet (outgoing : Bool) (T : TileSet) : Finset (ℕ × ℕ) :=
  (T.map (colorPair outgoing)).toFinset

private def tagPair (outgoing : Bool) (p : Role L) (c : ℕ × ℕ) : ℕ × ℕ :=
  let t := colorPair outgoing (tag p)
  (Nat.pair t.1 c.1,Nat.pair t.2 c.2)

omit [NeZero L] in
private theorem colorPair_product (outgoing : Bool) (p : Role L) (t : WangTile) :
    colorPair outgoing (WangTile.product (tag p) t) = tagPair outgoing p (colorPair outgoing t) := by
  cases outgoing <;> rfl

/-- Putting position tags on the colors increases the alphabet by at most
the number of distinct roles. -/
theorem alphabet_card_le (rules : Role L → TileSet) (outgoing : Bool) (B : ℕ)
    (h : ∀ p, (alphabet outgoing (rules p)).card ≤ B) :
    (alphabet outgoing (tiles rules)).card ≤ L^2 * B := by
  let f (p : Role L) := (alphabet outgoing (rules p)).image (tagPair outgoing p)
  have hsub : alphabet outgoing (tiles rules) ⊆ Finset.univ.biUnion f := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨p,u,hu,rfl⟩ := mem_tiles.mp ht
    rw [colorPair_product]
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨colorPair outgoing u,List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩),rfl⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion f).card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card * B := Finset.card_biUnion_le_card_mul _ _ _
      (fun p _ => Finset.card_image_le.trans (h p))
    _ = L^2 * B := by simp [Fintype.card_prod,ZMod.card,pow_two]

end TranslationTiling.Compiler.PeriodicWangLayout
