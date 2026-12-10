import TranslationTiling.Compiler.EffectiveLattice
import TranslationTiling.FiniteCompiler.GraphTests

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective
open scoped Classical
noncomputable section

/-- Tiling by a full product fibre depends only on the projection of the
translation set, provided that the projection is injective there. -/
theorem tiles_full_fibres {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {F : Finset (G × H)} {D : Finset G} {A : Set (G × H)}
    (hF : ∀ x, x ∈ F ↔ x.1 ∈ D) :
    Tiles F A ↔ Set.InjOn Prod.fst A ∧ Tiles D (Prod.fst '' A) := by
  constructor
  · intro h
    have hd : ∃ d, d ∈ D := by
      obtain ⟨⟨f,_⟩,_⟩ := h.2 0
      exact ⟨(f : G × H).1,(hF _).mp f.property⟩
    obtain ⟨d,hd⟩ := hd
    have hinj : Set.InjOn Prod.fst A := by
      intro a ha b hb he
      let f : F := ⟨(d,0),(hF _).mpr hd⟩
      let g : F := ⟨(d,a.2-b.2),(hF _).mpr hd⟩
      have hh : ((f,⟨a,ha⟩) : F × A) = (g,⟨b,hb⟩) := by
        apply h.1
        exact Prod.ext (congrArg (d+·) he) (by simp [f,g])
      exact congrArg (fun p : F × A => (p.2 : G × H)) hh
    refine ⟨hinj,?_⟩
    constructor
    · rintro ⟨d,⟨x,a,ha,rfl⟩⟩ ⟨e,⟨y,b,hb,rfl⟩⟩ he
      let f : F := ⟨((d:G),0),(hF _).mpr d.property⟩
      let g : F := ⟨((e:G),a.2-b.2),(hF _).mpr e.property⟩
      have hh : ((f,⟨a,ha⟩) : F × A) = (g,⟨b,hb⟩) := by
        apply h.1
        exact Prod.ext he (by simp [f,g])
      exact Prod.ext (Subtype.ext (congrArg (fun p : F × A => (p.1 : G × H).1) hh))
        (Subtype.ext (congrArg (fun p : F × A => (p.2 : G × H).1) hh))
    · intro y
      obtain ⟨⟨f,a⟩,he⟩ := h.2 (y,0)
      exact ⟨(⟨(f : G × H).1,(hF _).mp f.property⟩,
        ⟨(a : G × H).1,⟨_,a.property,rfl⟩⟩),congrArg Prod.fst he⟩
  · rintro ⟨hinj,h⟩
    constructor
    · rintro ⟨f,a⟩ ⟨g,b⟩ he
      have hh := h.1
        (a₁ := (⟨(f : G × H).1,(hF _).mp f.property⟩,
          ⟨(a : G × H).1,⟨_,a.property,rfl⟩⟩))
        (a₂ := (⟨(g : G × H).1,(hF _).mp g.property⟩,
          ⟨(b : G × H).1,⟨_,b.property,rfl⟩⟩))
        (congrArg Prod.fst he)
      have hab := hinj a.property b.property
        (congrArg (fun p : D × (Prod.fst '' A : Set G) => (p.2 : G)) hh)
      exact Prod.ext (Subtype.ext (add_right_cancel (by simpa only [hab] using he))) (Subtype.ext hab)
    · intro y
      obtain ⟨⟨d,⟨x,a,ha,rfl⟩⟩,he⟩ := h.2 y.1
      refine ⟨(⟨((d:G),y.2-a.2),(hF _).mpr d.property⟩,⟨a,ha⟩),?_⟩
      exact Prod.ext he (sub_add_cancel _ _)

def quotientMap {N M : ℕ} (h : M ∣ N) : Plane × ZMod N →+ Plane × ZMod M :=
  (AddMonoidHom.id Plane).prodMap (ZMod.castHom h (ZMod M)).toAddMonoidHom

@[simp] theorem quotientMap_point {N M : ℕ} (h : M ∣ N) (x : CyclicPoint) :
    quotientMap h (cyclicPoint N x) = cyclicPoint M x := by
  simp [quotientMap,cyclicPoint]

/-- Each mask includes the whole fibre over every point of its projected mask. -/
def FullFibres {N M : ℕ} (h : M ∣ N) (F : CyclicTile) : Prop :=
  ∀ x, x ∈ cyclicTileSet N F ↔ quotientMap h x ∈ cyclicTileSet M F

theorem fullFibres_append {N M : ℕ} {h : M ∣ N} {F D : CyclicTile}
    (hF : FullFibres h F) (hD : FullFibres h D) : FullFibres h (F ++ D) := by
  intro x
  simp only [cyclicTileSet,List.toFinset_append,Finset.image_union,Finset.mem_union]
  exact or_congr (hF x) (hD x)

theorem fullFibres_flatMap {ι : Type*} {N M : ℕ} {h : M ∣ N} (l : List ι)
    (F : ι → CyclicTile) (hF : ∀ i ∈ l, FullFibres h (F i)) : FullFibres h (l.flatMap F) := by
  induction l with
  | nil => simp [FullFibres,cyclicTileSet]
  | cons i l ih =>
    rw [List.flatMap_cons]
    exact fullFibres_append (hF i (by simp)) (ih (fun j hj => hF j (by simp [hj])))

/-- Every residue test with modulus dividing the quotient order factors through
the quotient. The finite list enumerates the representatives satisfying it. -/
theorem fullFibres_filter {N M : ℕ} [NeZero N] [NeZero M] (h : M ∣ N)
    (p : ℕ → Prop) [DecidablePred p] (x : Plane)
    (hp : ∀ j j', j % M = j' % M → (p j ↔ p j')) :
    FullFibres h (((List.range N).filter fun n => decide (p n)).map fun n => (x,n)) := by
  rintro ⟨y,z⟩
  have on (Q : ℕ) (v : ZMod Q) :
      (y,v) ∈ cyclicTileSet Q (((List.range N).filter fun n => decide (p n)).map fun n => (x,n))
      ↔ ∃ n < N, p n ∧ (x = y ∧ (n : ZMod Q) = v) := by
    simp only [cyclicTileSet,Finset.mem_image,List.mem_toFinset,List.mem_map,List.mem_filter,
      List.mem_range,decide_eq_true_eq,cyclicPoint,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨n,⟨hn,hn'⟩,rfl⟩,he⟩
      exact ⟨n,hn,hn',he⟩
    · rintro ⟨n,hn,hn',he⟩
      exact ⟨(x,n),⟨n,⟨hn,hn'⟩,rfl⟩,he⟩
  change _ ↔ (y,ZMod.castHom h (ZMod M) z) ∈ _
  rw [on,on]
  constructor
  · rintro ⟨n,hn,hn',hxy,rfl⟩
    exact ⟨n,hn,hn',hxy,(map_natCast (ZMod.castHom h (ZMod M)) n).symm⟩
  · rintro ⟨n,_,hn',hxy,he⟩
    have hz : z.val % M = n % M := by
      have hz' : (z.val : ZMod M) = (n : ZMod M) := by
        rw [← map_natCast (ZMod.castHom h (ZMod M)),ZMod.natCast_zmod_val,he]
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hz'
    exact ⟨z.val,ZMod.val_lt _,(hp _ _ hz).mpr hn',hxy,ZMod.natCast_zmod_val z⟩

theorem eq_mod_of_eq_mod {M r a b : ℕ} (hr : r ∣ M) (he : a % M = b % M) :
    a % r = b % r := by
  rw [← Nat.mod_mod_of_dvd a hr,← Nat.mod_mod_of_dvd b hr,he]

def quotientEquiv {M C : ℕ} (h : M.Coprime C) :
    (Plane × ZMod (M*C)) ≃+ ((Plane × ZMod M) × ZMod C) :=
  ((AddEquiv.refl Plane).prodCongr (ZMod.chineseRemainder h).toAddEquiv).trans
    AddEquiv.prodAssoc.symm

theorem quotientEquiv_point {M C : ℕ} (h : M.Coprime C) (p : CyclicPoint) :
    quotientEquiv h (cyclicPoint (M*C) p) =
      (cyclicPoint M p,(p.2 : ZMod C)) := by
  change ((p.1, ((ZMod.chineseRemainder h) (p.2 : ZMod (M*C))).1),
    ((ZMod.chineseRemainder h) (p.2 : ZMod (M*C))).2) = _
  rw [map_natCast]
  rfl

theorem quotientEquiv_fst {M C : ℕ} (h : M.Coprime C) (x : Plane × ZMod (M*C)) :
    (quotientEquiv h x).1 = quotientMap (dvd_mul_right M C) x := by
  obtain ⟨n,hn⟩ := ZMod.intCast_surjective x.2
  have he : x = (x.1,(n : ZMod (M*C))) := Prod.ext rfl hn.symm
  rw [he]
  change (x.1,((ZMod.chineseRemainder h) (n : ZMod (M*C))).1) =
    (x.1,ZMod.castHom (dvd_mul_right M C) (ZMod M) (n : ZMod (M*C)))
  rw [map_intCast,map_intCast]
  rfl

theorem tiles_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (F : Finset G) (A : Set G) :
    Tiles (F.map e.toEmbedding) (e '' A) ↔ Tiles F A := by
  change Stacking.Covers _ _ ↔ Stacking.Covers _ _
  rw [Stacking.covers_iff_unique_tile,Stacking.covers_iff_unique_tile]
  have mem (x : G) : e x ∈ e '' A ↔ x ∈ A := by
    constructor
    · rintro ⟨y,hy,he⟩
      exact e.injective he ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  constructor
  · intro h x
    obtain ⟨f,hf,hu⟩ := h (e x)
    obtain ⟨g,hg,he⟩ := Finset.mem_map.mp f.property
    have hg' : (e x - (f : H)) = e (x-g) := by
      have h' : e g = f := he
      rw [← h',map_sub]
    refine ⟨⟨g,hg⟩,(mem _).mp (hg' ▸ hf),?_⟩
    intro g' hg'
    have hh := hu ⟨e g',Finset.mem_map.mpr ⟨_,g'.property,rfl⟩⟩
      (by simpa only [← map_sub] using (mem _).mpr hg')
    exact Subtype.ext (e.injective ((congrArg Subtype.val hh).trans he.symm))
  · intro h x
    obtain ⟨y,rfl⟩ := e.surjective x
    obtain ⟨f,hf,hu⟩ := h y
    refine ⟨⟨e f,Finset.mem_map.mpr ⟨_,f.property,rfl⟩⟩,?_,?_⟩
    · simpa only [← map_sub] using (mem _).mpr hf
    · intro g hg
      obtain ⟨z,hz,he⟩ := Finset.mem_map.mp g.property
      have he' : e z = g := he
      have hh := hu ⟨z,hz⟩ ((mem _).mp (by simpa only [map_sub,he'] using hg))
      exact Subtype.ext (he'.symm.trans (congrArg (fun p : F => e p) hh))

theorem fullFibres_mapped {M C : ℕ} (hc : M.Coprime C) {F : CyclicTile}
    (hF : FullFibres (dvd_mul_right M C) F) (p : (Plane × ZMod M) × ZMod C) :
    p ∈ (cyclicTileSet (M*C) F).map (quotientEquiv hc).toEmbedding
      ↔ p.1 ∈ cyclicTileSet M F := by
  let e := quotientEquiv hc
  rw [← e.apply_symm_apply p]
  change e (e.symm p) ∈ _ ↔ (e (e.symm p)).1 ∈ _
  rw [quotientEquiv_fst hc,← hF]
  constructor
  · intro hp
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hp
    exact (e.injective he) ▸ hx
  · intro hp
    exact Finset.mem_map.mpr ⟨_,hp,rfl⟩

theorem fullFibres_card {M C : ℕ} [NeZero C] (hc : M.Coprime C) {F : CyclicTile}
    (hF : FullFibres (dvd_mul_right M C) F) :
    (cyclicTileSet (M*C) F).card = (cyclicTileSet M F).card*C := by
  have he : (cyclicTileSet (M*C) F).map (quotientEquiv hc).toEmbedding =
      (cyclicTileSet M F) ×ˢ (Finset.univ : Finset (ZMod C)) := by
    ext p
    simp only [fullFibres_mapped hc hF,Finset.mem_product,Finset.mem_univ,and_true]
  rw [← Finset.card_map (f := (quotientEquiv hc).toEmbedding),he,Finset.card_product,
    Finset.card_univ,ZMod.card]

theorem tiles_fullFibres {M C : ℕ} (hc : M.Coprime C) {F : CyclicTile}
    (hF : FullFibres (dvd_mul_right M C) F) (A : Set (Plane × ZMod (M*C))) :
    Tiles (cyclicTileSet (M*C) F) A ↔
      Set.InjOn Prod.fst (quotientEquiv hc '' A) ∧
        Tiles (cyclicTileSet M F) (Prod.fst '' (quotientEquiv hc '' A)) :=
  (tiles_map_addEquiv (quotientEquiv hc) _ A).symm.trans
    (tiles_full_fibres (fullFibres_mapped hc hF))

end
end TranslationTiling.FiniteCompiler.Effective
