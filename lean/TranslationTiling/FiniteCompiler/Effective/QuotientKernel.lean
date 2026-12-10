import TranslationTiling.FiniteCompiler.Effective.QuotientArithmetic
import TranslationTiling.FiniteCompiler.Effective.SlotNumericalKernel

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective Packed SharedCoordinates
open scoped BigOperators Classical
noncomputable section

theorem mem_numericalKernel' {N R : ℕ} [NeZero N] (hR : 0 < R) (hd : R ∣ N)
    (p : CyclicPoint) :
    cyclicPoint N p ∈ cyclicTileSet N (SlotParameters.numericalKernel N R)
      ↔ p.1 = 0 ∧ p.2 % R = 0 := by
  rw [mem_cyclicTileSet_at]
  simp only [SlotParameters.numericalKernel,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,hp,he⟩
    exact ⟨hp.symm,by
      have hh := eq_mod_of_eq_mod hd he
      simpa only [Nat.mul_mod_right] using hh.symm⟩
  · rintro ⟨hp,he⟩
    let j := p.2 % N / R
    have hz : p.2 % N % R = 0 := by rwa [Nat.mod_mod_of_dvd _ hd]
    have hj : R*j = p.2 % N := by
      rw [mul_comm]
      exact Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr hz)
    have hj' : j < N/R := by
      apply Nat.lt_of_mul_lt_mul_left (a := R)
      rw [hj,mul_comm,Nat.div_mul_cancel hd]
      exact Nat.mod_lt _ (NeZero.pos N)
    exact ⟨(0,R*j),⟨j,hj',rfl⟩,hp.symm,by rw [hj,Nat.mod_mod]⟩

theorem fullFibres_numericalKernel {N M R : ℕ} [NeZero N] [NeZero M] (h : M ∣ N)
    (hr : 0 < R) (hR : R ∣ M) :
    FullFibres h (SlotParameters.numericalKernel N R) := by
  -- A smaller representative that lies in the kernel already occurs in the old list.
  rintro ⟨x,z⟩
  let p : CyclicPoint := (x,z.val)
  have hp : cyclicPoint N p = (x,z) := Prod.ext rfl (ZMod.natCast_zmod_val z)
  rw [← hp,quotientMap_point]
  constructor
  · intro hm
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨p,hp,by rw [← quotientMap_point h p,he,quotientMap_point]⟩
  · intro hm
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply (mem_numericalKernel' hr (hR.trans h) p).mpr
    refine ⟨(congrArg Prod.fst he).symm,?_⟩
    have hz : (R*i) % M = p.2 % M := by
      simpa only [cyclicPoint,ZMod.val_natCast] using congrArg (fun u : Plane × ZMod M => u.2.val) he
    simpa only [Nat.mul_mod_right] using (eq_mod_of_eq_mod hR hz).symm

theorem reducedOrder_of_layout {I : Type*} [Fintype I] (L : Layout I) :
    reducedOrder (order L) = 1225 * ∏ i, rowModulus L i := by
  unfold reducedOrder order discardedOrder
  rw [show (1225*199*163)*(∏ i, rowModulus L i) =
    (1225*(∏ i, rowModulus L i))*(199*163) by ring, Nat.mul_div_cancel _ (by decide)]

theorem discardedOrder_dvd_layout {I : Type*} [Fintype I] (L : Layout I) :
    discardedOrder ∣ order L := ⟨1225 * ∏ i, rowModulus L i,by unfold discardedOrder order; ring⟩

theorem rowModulus_dvd_reduced {I : Type*} [Fintype I] (L : Layout I) (i : I) :
    rowModulus L i ∣ reducedOrder (order L) := by
  rw [reducedOrder_of_layout]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _

theorem period_dvd_reduced {I : Type*} [Fintype I] (L : Layout I) :
    (∏ i, L.lowSize i) ∣ reducedOrder (order L) := by
  rw [reducedOrder_of_layout]
  apply dvd_mul_of_dvd_right
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  unfold rowModulus
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _

theorem reducedOrder_arithmetic_mul (F : ℕ) :
    reducedOrder (arithmeticOrder*F) = smallArithmeticOrder*F := by
  unfold reducedOrder
  rw [show arithmeticOrder*F = smallArithmeticOrder*F*discardedOrder by rw [arithmeticOrder_factor]; ring,
    Nat.mul_div_cancel _ discardedOrder_pos]

theorem lowKernel_of_rows {I : Type*} [Fintype I] (L : Layout I) [Fintype (Factor L)]
    [NeZero (order L)] {rs : List ℕ}
    (hrs : ∀ r, r ∈ rs ↔ ∃ i, L.lowSize i = r)
    {R : ℕ} (hR : 0 < R) (hd : R ∣ order L)
    (hK : (SlotParameters.numericalKernel (order L) R).toFinset.image (decodePoint L) = productKernel L)
    (e : ZMod (order L) ≃+* Factor L) (he : ∀ n : ℕ, e n = decode L n)
    (n : ℕ) : KernelTest rs n ↔ n % R = 0 := by
  have eq : KernelTest rs n ↔ baseProjection L (decodePoint L (0,n)) = 0 := by
    change KernelTest rs n ↔ (0,fun i => CyclicShear.low (L.lowSize i)
      (n : ZMod (L.lowSize i ^ 2))) = (0,0)
    simp only [Prod.mk.injEq,true_and,CyclicShear.low_natCast]
    constructor
    · intro hn
      funext i
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr
        (hn _ ((hrs _).mpr ⟨i,rfl⟩)))
    · intro hn r hr
      obtain ⟨i,rfl⟩ := (hrs r).mp hr
      exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp (congrFun hn i))
  have hn : cyclicPoint (order L) (0,n) ∈ cyclicTileSet (order L) (SlotParameters.numericalKernel (order L) R)
      ↔ n % R = 0 := by simpa only [true_and] using (mem_numericalKernel' hR hd (0,n))
  rw [eq,← mem_productKernel,← hK,← hn]
  simp only [true_and,cyclicTileSet,Finset.mem_image,decodePoint,cyclicPoint]
  apply exists_congr
  intro p
  exact and_congr_right fun _ => by
    simp only [Prod.mk.injEq,← he,e.injective.eq_iff]

/-- Membership in a mask enumerated by a residue predicate. -/
theorem mem_filter_at {N : ℕ} [NeZero N] (p : ℕ → Prop) [DecidablePred p] (x : Plane)
    (hp : ∀ a b, a % N = b % N → (p a ↔ p b)) (q : CyclicPoint) :
    cyclicPoint N q ∈ cyclicTileSet N (((List.range N).filter fun n => decide (p n)).map (x,·))
      ↔ x = q.1 ∧ p q.2 := by
  rw [mem_cyclicTileSet_at]
  constructor
  · rintro ⟨w,hw,hx,he⟩
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hw
    exact ⟨hx,(hp _ _ he).mp (of_decide_eq_true (List.mem_filter.mp hn).2)⟩
  · rintro ⟨hx,hq⟩
    refine ⟨(x,q.2%N),List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.mod_lt _ (NeZero.pos N)),decide_eq_true ((hp _ _ (Nat.mod_mod _ _)).mpr hq)⟩,rfl⟩,
      hx,Nat.mod_mod _ _⟩

theorem mem_arithmeticLift_at {N : ℕ} [NeZero N] (h : arithmeticOrder ∣ N)
    {lows : List ℕ} (hlows : ∀ r ∈ lows, r ∣ N) (F : CyclicTile) (p : CyclicPoint) :
    cyclicPoint N p ∈ cyclicTileSet N (SlotParameters.numericalArithmeticLift N arithmeticOrder lows F)
      ↔ cyclicPoint arithmeticOrder p ∈ cyclicTileSet arithmeticOrder F ∧ KernelTest lows p.2 := by
  letI : NeZero arithmeticOrder := ⟨by rw [arithmeticOrder_factor]; exact (Nat.mul_pos smallArithmeticOrder_pos discardedOrder_pos).ne'⟩
  rw [mem_cyclicTileSet_at,mem_cyclicTileSet_at]
  simp only [SlotParameters.numericalArithmeticLift,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨f,hf,n,⟨_,hz,hk⟩,rfl⟩,hxy,hzn⟩
    exact ⟨⟨f,hf,hxy,hz.symm.trans (eq_mod_of_eq_mod h hzn)⟩,(kernelTest_congr hlows hzn).mp hk⟩
  · rintro ⟨⟨f,hf,hxy,hz⟩,hk⟩
    let n := p.2 % N
    have he : n % N = p.2 % N := Nat.mod_mod ..
    exact ⟨(f.1,n),⟨f,hf,n,⟨Nat.mod_lt _ (NeZero.pos N),
      (eq_mod_of_eq_mod h he).trans hz.symm,(kernelTest_congr hlows he).mpr hk⟩,rfl⟩,hxy,he⟩

private theorem arithmeticLows_dvd_order :
    ∀ r ∈ guardedModuli arithmeticRows, r ∣ arithmeticOrder := by decide +kernel

def discardedPrime (g : Bool) : ℕ := if g then 199 else 163

def discardedShift (g : Bool) : Plane := if g then (1,0) else (1,-2)

private theorem mem_discarded_at (g : Bool) (p : CyclicPoint) :
    cyclicPoint arithmeticOrder p ∈ cyclicTileSet arithmeticOrder (discardedArithmeticMask g)
      ↔ KernelTest (guardedModuli arithmeticRows) p.2 ∧
        ((p.1 = 0 ∧ p.2 % discardedPrime g ≠ 0) ∨
          (p.1 = discardedShift g ∧ p.2 % discardedPrime g = 0)) := by
  letI : NeZero arithmeticOrder := ⟨by rw [arithmeticOrder_factor]; exact (Nat.mul_pos smallArithmeticOrder_pos discardedOrder_pos).ne'⟩
  have he : discardedArithmeticMask g =
      sharedInvariance arithmeticRows (discardedPrime g) 1 (discardedShift g) none := by cases g <;> rfl
  have hd : discardedPrime g ∣ arithmeticOrder := by cases g <;> decide +kernel
  have hz (n : ℕ) :
      Congruences ((List.range arithmeticRows.length).map fun j => (rowR arithmeticRows j,0)) n ↔
        KernelTest (guardedModuli arithmeticRows) n := by
    simp [Congruences,KernelTest,guardedModuli]
  have hpair (a b : ℕ) (hab : a % arithmeticOrder = b % arithmeticOrder) :
      UsefulZero (discardedPrime g) 1 a ↔ UsefulZero (discardedPrime g) 1 b := by
    simp only [UsefulZero,eq_mod_of_eq_mod hd hab,Nat.mod_one, and_true]
  rw [he]
  simp only [sharedInvariance,invarianceCodes,reduceCtorEq,ite_false]
  simp only [cyclicTileSet,List.toFinset_append,Finset.image_union,Finset.mem_union]
  change (cyclicPoint arithmeticOrder p ∈ cyclicTileSet arithmeticOrder _ ∨
    cyclicPoint arithmeticOrder p ∈ cyclicTileSet arithmeticOrder _) ↔ _
  rw [mem_filter_at (hp := fun x y h => and_congr (kernelTest_congr arithmeticLows_dvd_order h) (not_congr (hpair _ _ h))),
    mem_filter_at (hp := fun x y h => and_congr ((hz x).trans ((kernelTest_congr arithmeticLows_dvd_order h).trans (hz y).symm))
      (hpair _ _ h))]
  simp only [UsefulZero,Nat.mod_one,and_true]
  change (_ = _ ∧ _ ∧ _) ∨ (_ = _ ∧ (Congruences _ _ ∧ _)) ↔ _
  rw [hz]
  constructor
  · rintro (⟨hp,hk,ha⟩ | ⟨hp,hk,ha⟩)
    · exact ⟨hk,Or.inl ⟨hp.symm,ha⟩⟩
    · exact ⟨hk,Or.inr ⟨hp.symm,ha⟩⟩
  · rintro ⟨hk,⟨hp,ha⟩ | ⟨hp,ha⟩⟩
    · exact Or.inl ⟨hp.symm,hk,ha⟩
    · exact Or.inr ⟨hp.symm,hk,ha⟩

theorem mem_discardedLift_at {N R : ℕ} [NeZero N] (h : arithmeticOrder ∣ N)
    {lows : List ℕ} (hlows : ∀ r ∈ lows, r ∣ N)
    (hk : ∀ n, KernelTest (guardedModuli arithmeticRows ++ lows) n ↔ n % R = 0)
    (g : Bool) (p : CyclicPoint) :
    cyclicPoint N p ∈ cyclicTileSet N (SlotParameters.numericalArithmeticLift N arithmeticOrder lows
      (discardedArithmeticMask g)) ↔ p.2 % R = 0 ∧
        ((p.1 = 0 ∧ p.2 % discardedPrime g ≠ 0) ∨
          (p.1 = discardedShift g ∧ p.2 % discardedPrime g = 0)) := by
  rw [mem_arithmeticLift_at h hlows,mem_discarded_at,← hk]
  simp only [KernelTest,List.mem_append,or_imp,forall_and]
  tauto

private theorem tiles_zero_section {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {D : Finset G} {F : Finset (G × H)} {S : Set G} (d : H → G)
    (hf : ∀ p, p ∈ F ↔ p.1 - d p.2 ∈ D) (hs : Tiles D S) :
    Tiles F ((fun x => (x,(0 : H))) '' S) := by
  change Stacking.Covers _ _ at hs ⊢
  rw [Stacking.covers_iff_unique_tile] at hs ⊢
  intro p
  obtain ⟨a,ha,hu⟩ := hs (p.1-d p.2)
  let v := ((a : G)+d p.2,p.2)
  have hv : v ∈ F := (hf v).mpr (by simpa [v] using a.property)
  refine ⟨⟨v,hv⟩,⟨p.1-v.1,?_,Prod.ext rfl (sub_self _).symm⟩,?_⟩
  · convert ha using 1
    dsimp [v]
    abel
  · rintro w ⟨x,hx,he⟩
    have hw : (w : G × H).2 = p.2 := (sub_eq_zero.mp (congrArg Prod.snd he).symm).symm
    have hw' : (w : G × H).1-d p.2 ∈ D := by rw [← hw]; exact (hf _).mp w.property
    have hxy : p.1 - (w:G × H).1 = x := (congrArg Prod.fst he).symm
    have hh : p.1-d p.2 - ((w : G × H).1-d p.2) = x := by rw [← hxy]; abel
    have huniq := hu ⟨_,hw'⟩ (by
      change p.1-d p.2 - ((w : G × H).1-d p.2) ∈ S
      rwa [hh])
    apply Subtype.ext
    refine Prod.ext ?_ hw
    change (w : G × H).1 = (a:G)+d p.2
    exact sub_eq_iff_eq_add.mp (congrArg Subtype.val huniq)

theorem tiles_discardedLift {M R : ℕ} [NeZero M] (hc : M.Coprime discardedOrder)
    (h : arithmeticOrder ∣ M*discardedOrder)
    (hR : 0 < R) (hd : R ∣ M) {lows : List ℕ} (hlows : ∀ r ∈ lows, r ∣ M*discardedOrder)
    (hk : ∀ n, KernelTest (guardedModuli arithmeticRows ++ lows) n ↔ n % R = 0)
    (g : Bool) (S : Set (Plane × ZMod M))
    (hs : Tiles (cyclicTileSet M (SlotParameters.numericalKernel (M*discardedOrder) R)) S) :
    Tiles (cyclicTileSet (M*discardedOrder) (SlotParameters.numericalArithmeticLift (M*discardedOrder) arithmeticOrder lows
      (discardedArithmeticMask g))) ((quotientEquiv hc).symm '' ((fun x => (x,(0 : ZMod discardedOrder))) '' S)) := by
  letI : NeZero (M*discardedOrder) := ⟨(Nat.mul_pos (NeZero.pos M) discardedOrder_pos).ne'⟩
  let e := quotientEquiv hc
  let F := cyclicTileSet (M*discardedOrder) (SlotParameters.numericalArithmeticLift (M*discardedOrder) arithmeticOrder lows
    (discardedArithmeticMask g))
  let δ := discardedShift g
  have ha : discardedPrime g ∣ discardedOrder := by cases g <;> decide
  let shift (u : ZMod discardedOrder) : Plane × ZMod M :=
    if ZMod.castHom ha (ZMod (discardedPrime g)) u = 0 then (δ,0) else 0
  have hF (p) : p ∈ F.map e.toEmbedding ↔
      p.1-shift p.2 ∈ cyclicTileSet M (SlotParameters.numericalKernel (M*discardedOrder) R) := by
    obtain ⟨q,rfl⟩ := e.surjective p
    let r : CyclicPoint := (q.1,q.2.val)
    have he : cyclicPoint (M*discardedOrder) r = q := Prod.ext rfl (ZMod.natCast_zmod_val q.2)
    rw [← he]
    have hm : e (cyclicPoint (M*discardedOrder) r) ∈ F.map e.toEmbedding ↔
        cyclicPoint (M*discardedOrder) r ∈ F := by
      constructor
      · intro hp
        obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hp
        exact e.injective he ▸ hx
      · intro hp
        exact Finset.mem_map.mpr ⟨_,hp,rfl⟩
    rw [hm,quotientEquiv_point]
    unfold F
    rw [mem_discardedLift_at h hlows hk]
    have hz : ZMod.castHom ha (ZMod (discardedPrime g)) (r.2 : ZMod discardedOrder) = 0
        ↔ r.2 % discardedPrime g = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_iff_mod_eq_zero
    have hmem (p : CyclicPoint) :
        cyclicPoint M p ∈ cyclicTileSet M (SlotParameters.numericalKernel (M*discardedOrder) R)
        ↔ p.1 = 0 ∧ p.2 % R = 0 := by
      have hfull := fullFibres_numericalKernel (dvd_mul_right M discardedOrder) hR hd
      rw [← quotientMap_point (dvd_mul_right M discardedOrder),← hfull]
      exact mem_numericalKernel' hR (hd.trans (dvd_mul_right M discardedOrder)) p
    by_cases ht : r.2 % discardedPrime g = 0
    · simp only [shift,ite_eq_left (hz.mpr ht),Prod.mk_sub_mk,cyclicPoint,sub_zero]
      change _ ↔ cyclicPoint M (r.1-δ,r.2) ∈ _
      rw [hmem,sub_eq_zero]
      simp [ht,δ,and_comm]
    · simp only [shift,ite_eq_right (mt hz.mp ht),sub_zero]
      rw [hmem]
      simp [ht,and_comm]
  have ht := tiles_zero_section shift hF hs
  apply (tiles_map_addEquiv e F _).mp
  simpa [e,Set.image_image,Function.comp_def] using ht

end
end TranslationTiling.FiniteCompiler.Effective
