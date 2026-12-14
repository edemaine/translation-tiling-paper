import TranslationTiling.FiniteCompiler.Effective.SeedQuotientAssembly
import TranslationTiling.FiniteCompiler.Effective.SparseColumn
import TranslationTiling.Rails.SparseFrame
import TranslationTiling.Compiler.SparseJumps

/-! Assemble the stacked tile with both shells and keep the smaller polycube. -/


namespace TranslationTiling.Compiler.RectangularLattice

open Compiler.Effective
open scoped Classical
noncomputable section

@[fun_prop] theorem observedJumps_primrec : Primrec (fun z : ℕ×CyclicTile => observedJumps z.1 z.2) := by
  unfold observedJumps
  apply appendList (Primrec.const (List.range 7))
  apply flatMapList Primrec.snd
  apply iteValue (by fun_prop) (Primrec.const [])
  have hfilter : Primrec (fun z : (ℕ×CyclicTile)×CyclicPoint =>
      (List.range (8*z.1.1+3)).filter (fun (j : ℕ) =>
        decide ((((j:ℤ)-(4*z.1.1+1:ℕ))+z.2.2)%(z.1.1:ℤ)=0))) :=
    filterList (by fun_prop) (by fun_prop)
  apply flatMapList hfilter
  exact mapList (Primrec.const (List.range 5)) (by fun_prop)

end
end TranslationTiling.Compiler.RectangularLattice

namespace TranslationTiling.Rails.SparsePalette
open FourLayer (gridMap)
open scoped Classical
noncomputable section

theorem frame_nonempty (X : Tile 3) [NeZero X.length] (B : ℕ) (J : List ℕ) (E : Tile 3) (hE : E≠[]) :
    assembleFrame X B J E≠[] := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil E hE
  let W := frameWidth X.length B J
  let H := frameDepth X.length
  let c := frameColor X B J
  have ht := Thin.tip_mem (w := W) (h := H) (by unfold W frameWidth; omega)
    (by unfold H frameDepth; omega) (slotCode X) c 0
  have h := (SparseAssembly.mem_assemble X W H c E (gridMap (Thin.scales W H) u+Thin.tip 0)).mpr
    ⟨u,hu,Thin.tip 0,ht,rfl⟩
  intro he
  change _ ∈ assembleFrame X B J E at h
  rw [he] at h
  exact List.not_mem_nil h

end
end TranslationTiling.Rails.SparsePalette

namespace TranslationTiling.FiniteCompiler.Effective
open Compiler Compiler.Effective Compiler.StripLift Rails.Strips
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

def sparseReserveData (z : GuardedAssemblyBySlopeData) : ReserveData :=
  ((z.2.length-1,z.1.1.1,z.1.1.2.1,z.1.1.2.2),0,z.1.2.1)

def sparseStack (z : GuardedAssemblyBySlopeData) : CyclicTileData :=
  let c := reservedPartitionWith true (sparseReserveData z)
  shearData (z.1.1.1*c.1,stackCodes (z.1.1.1,c,z.2))

theorem sparseStack_computable : Computable sparseStack := by
  have hc := (reservedPartitionWith_computable true).comp
    (show Primrec sparseReserveData by unfold sparseReserveData; fun_prop).to_comp
  have h : Primrec (fun z : GuardedAssemblyBySlopeData×PartitionCertificate =>
      (z.1.1.1.1*z.2.1,stackCodes (z.1.1.1.1,z.2,z.1.2))) :=
    (by fun_prop : Primrec (fun z : GuardedAssemblyBySlopeData×PartitionCertificate =>
      z.1.1.1.1*z.2.1)).pair (stackCodes_primrec.comp (by fun_prop))
  exact ((shearData_primrec.comp h).to_comp.comp (Computable.id.pair hc)).of_eq (fun _ => rfl)

def sparseJumps (z : GuardedAssemblyBySlopeData) : List ℕ :=
  RectangularLattice.observedJumps z.1.2.1 (sparseStack z).2

def guardedSparseAssembly (z : GuardedAssemblyBySlopeData) : Tile 3 :=
  Rails.SparsePalette.assembleFrame (Rails.RectangularStrips.slots (fun s => z.1.2.2.getD s 0))
    (RectangularLattice.height (4*z.1.2.1+1)) (sparseJumps z) (RectangularLattice.integerTile (sparseStack z))

private theorem observedJumps_computable :
    Computable (fun z : ℕ×CyclicTile => RectangularLattice.observedJumps z.1 z.2) :=
  @Primrec.to_comp (ℕ×CyclicTile) (List ℕ) _ _
    (fun z => RectangularLattice.observedJumps z.1 z.2) RectangularLattice.observedJumps_primrec

attribute [local irreducible] sparseStack RectangularLattice.observedJumps Rails.SparsePalette.assembleFrame in
theorem guardedSparseAssembly_computable : Computable guardedSparseAssembly := by
  have ht : Computable (fun z : GuardedAssemblyBySlopeData => RectangularLattice.integerTile (sparseStack z)) :=
    RectangularLattice.integerTile_primrec.to_comp.comp sparseStack_computable
  have hstack : Computable (fun z : GuardedAssemblyBySlopeData => (sparseStack z).2) :=
    Computable.snd.comp sparseStack_computable
  have hperiod : Primrec (fun z : GuardedAssemblyBySlopeData => z.1.2.1) := by fun_prop
  have hinput : Computable (fun z : GuardedAssemblyBySlopeData => (z.1.2.1,(sparseStack z).2)) :=
    hperiod.to_comp.pair hstack
  have hJ : Computable sparseJumps :=
    (Computable.comp (f := fun x : ℕ×CyclicTile => RectangularLattice.observedJumps x.1 x.2)
      (g := fun z : GuardedAssemblyBySlopeData => (z.1.2.1,(sparseStack z).2))
      observedJumps_computable hinput).of_eq (fun _ => rfl)
  have hslots : Primrec (fun z : GuardedAssemblyBySlopeData =>
      Rails.RectangularStrips.slots (fun s => z.1.2.2.getD s 0)) :=
    Rails.RectangularStrips.slots_primrec.comp (show Primrec
      (fun z : GuardedAssemblyBySlopeData => z.1.2.2) by fun_prop)
  have hheight : Primrec (fun z : GuardedAssemblyBySlopeData => RectangularLattice.height (4*z.1.2.1+1)) := by
    unfold RectangularLattice.height
    fun_prop
  unfold guardedSparseAssembly
  exact Rails.SparsePalette.assembleFrame_computable.comp
    (ht.pair (hslots.to_comp.pair (hheight.to_comp.pair hJ)))

def sparseVolumeCap (H : List ℕ) (R mass q jumps : ℕ) : ℕ :=
  45*(mass*q)*Rails.SparsePalette.sparseFrameCap
    (Rails.RectangularStrips.tightCountCap (fun s => H.getD s 0))
    (RectangularLattice.height (4*R+1)) jumps

theorem sparseVolumeCap_mono {H : List ℕ} {R M p q j S : ℕ} (hp : p≤q) (hj : j≤S) :
    sparseVolumeCap H R M p j≤sparseVolumeCap H R M q S := by
  unfold sparseVolumeCap Rails.SparsePalette.sparseFrameCap
  gcongr

/-- The part of the frame bound beyond the term proportional to the period. -/
def sparseFrameOverhead (A S : ℕ) : ℕ :=
  (3*A+12+24*(S+1))*(34*A+136)+68*404

theorem sparseFrameOverhead_mono {A B S J : ℕ} (ha : A≤B) (hs : S≤J) :
    sparseFrameOverhead A S≤sparseFrameOverhead B J := by
  unfold sparseFrameOverhead
  gcongr

private theorem sparseFrameCap_of_period {A S R : ℕ} (h : sparseFrameOverhead A S≤R) :
    Rails.SparsePalette.sparseFrameCap A (12*R+404) S ≤ 8*(817*R) := by
  unfold Rails.SparsePalette.sparseFrameCap
  apply Nat.mul_le_mul_left 8
  rw [Nat.mul_add 68 (12*R) 404,show 68*(12*R) = 816*R by rw [← Nat.mul_assoc],
    add_comm (816*R),← add_assoc]
  change sparseFrameOverhead A S+816*R ≤ _
  have hR : R+816*R=817*R := by
    calc
      _ = (1+816)*R := by rw [Nat.add_mul,one_mul]
      _ = _ := rfl
  exact (Nat.add_le_add_right h _).trans_eq hR

theorem sparseVolumeCap_linear {H : List ℕ} {R M q S : ℕ}
    (h : sparseFrameOverhead (Rails.RectangularStrips.tightCountCap (fun s => H.getD s 0)) S≤R) :
    sparseVolumeCap H R M q S ≤ 294120*(M*R)*q := by
  have hB : RectangularLattice.height (4*R+1)=12*R+404 := by
    unfold RectangularLattice.height
    ring
  have hshape := sparseFrameCap_of_period h
  simp only [sparseVolumeCap,hB]
  calc
    _ ≤ 45*(M*q)*(8*(817*R)) := Nat.mul_le_mul_left (45*(M*q)) hshape
    _ = (45*8*817)*(M*R)*q := by ac_rfl
    _ = _ := rfl

theorem guardedSparseAssembly_facts {N P X R M : ℕ} {H : List ℕ} {Fs : List CyclicTile}
    (hN : 0<N) (hP : 3<P) (hX : 2313≤X) (hpr : PrimeBound N P)
    (hP₁ : P≤X^2) (hP₂ : P+3≤2*X^2)
    (hR : 0<R) (hRN : R∣N) (hs : 0<Fs.length) (hsX : Fs.length≤X)
    (hne : ∀ F∈Fs, F≠[]) (hmass : ∀ F∈Fs, (cyclicTileSet N F).card≤M)
    (hstrip : ∀ F∈Fs, ∀ f∈F, TestSupportAt 35 (fun s => H.getD s 0) f.1)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N)∈
      cyclicTileSet N (Fs.getD 0 [])) :
    let z : GuardedAssemblyBySlopeData := (((N,P,X),R,H),Fs)
    let U := guardedSparseAssembly z
    U≠[] ∧ FaceConnected U ∧
      ((∃ B : Set (Plane×ZMod N), ∀ i : Fin Fs.length,
        FiniteCompiler.Tiles (cyclicTileSet N (Fs.getD i.val [])) B) ↔ TranslationTiling.Tiles U) ∧
      ∀ S, (sparseJumps z).toFinset.card≤S →
        U.length≤sparseVolumeCap H R M (reservedPrimeCapWith true X P) S := by
  let z : GuardedAssemblyBySlopeData := (((N,P,X),R,H),Fs)
  let d := sparseReserveData z
  have hl : 5 ≤ Stacking.differenceLog X := by
    unfold Stacking.differenceLog
    have hh := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : 2*X≠0)).mpr
      (show 2^4 ≤ 2*X by omega)
    omega
  have hd : ReserveReady d :=
    ⟨⟨hN,by change Fs.length-1+1 ≤ X; omega,hP₁,hpr⟩,
      by change 0 < Fs.length-1+1; omega,hl,hP₂⟩
  let c := reservedPartitionWith true d
  let data := (N*c.1,stackCodes (N,c,Fs))
  let S := shearData data
  obtain ⟨hc,hcop,hbound,hres⟩ := reservedPartitionWith_prime_spec true d hd
  have hq : P<c.1 := hc.2.1
  have hpos : 0<S.1 := Nat.mul_pos hN hc.1.pos
  have hlarge : 4*R<2*S.1 := by
    have h₁ := Nat.mul_le_mul_right c.1 (Nat.le_of_dvd hN hRN)
    have h₂ := Nat.mul_lt_mul_of_pos_left (show 4<2*c.1 by omega) hR
    change _<2*(N*c.1)
    nlinarith only [h₁,h₂]
  have hbase : S.2≠[] := by simpa [S,shearData,data] using stackCodes_nonempty N c Fs hs hc hne
  have hcol (j : ℕ) : ∃ v : ℕ, j≤v ∧ v≤j+4*R ∧ R∣v ∧
      ((0:Plane),(v:ZMod S.1))∈cyclicTileSet S.1 S.2 := by
    obtain ⟨v,h₁,h₂,h₃,h₄⟩ :=
      stack_hasForwardColumnMultiple true N P Fs c hc hcop hN ⟨0,hs⟩ R hR hres hker j
    refine ⟨v,h₁,h₂,h₃,?_⟩
    change _ ∈ cyclicTileSet (shearData data).1 (shearData data).2
    rw [shearData_set]
    exact Finset.mem_image.mpr ⟨_,h₄,rfl⟩
  let slots := Rails.RectangularStrips.slots (fun s => H.getD s 0)
  let B := RectangularLattice.height (4*R+1)
  let J := sparseJumps z
  let E := RectangularLattice.integerTile S
  let U := Rails.SparsePalette.assembleFrame slots B J E
  have hhop := RectangularLattice.forward_restricted_hop_connected S (fun s => H.getD s 0) R
    hpos (dvd_mul_of_dvd_left hRN c.1) hlarge hcol
    (shearData_support data _ _ (stack_support N c Fs _ hstrip)) {k | k∈J}
    (fun _ hi => RectangularLattice.observedJumps_short R S.2 hi)
    (fun _ hf hf' _ _ hu he hd => RectangularLattice.observedJumps_long R S.2 hf hf' hu he hd)
  have hvalid := Rails.RectangularStrips.valid (fun s => H.getD s 0)
  change U≠[] ∧ FaceConnected U ∧ _ ∧ _
  refine ⟨Rails.SparsePalette.frame_nonempty slots B J E (RectangularLattice.integerTile_nonempty S hbase),
    Rails.SparsePalette.frame_connected slots B J hvalid E (Rails.RectangularStrips.path _) hhop,?_,?_⟩
  · exact (stackCodes_correct_coprime N P hN Fs hs c hc hcop).trans
      ((shearData_tiling data).trans ((RectangularLattice.integerTile_correct S hpos hbase).trans
        (Rails.SparsePalette.frame_correct slots B J hvalid E).symm))
  · intro size hj
    have hm := stack_mass N P hN Fs hs c hc hcop _ hmass
    have hr := (RectangularLattice.integerTile_card S hpos).trans
      (Nat.mul_le_mul_left _ ((show (cyclicTileSet S.1 S.2).card≤M*c.1 by
        rw [shearData_card data]; exact hm).trans (Nat.mul_le_mul_left _ hbound)))
    have hd : ((List.range B).filter (· ∈ J)).length≤size := by
      have hin : ((List.range B).filter (· ∈ J)).toFinset ⊆ J.toFinset := by
        intro j hj
        rw [List.mem_toFinset,List.mem_filter] at hj
        exact List.mem_toFinset.mpr (of_decide_eq_true hj.2)
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      exact (Finset.card_le_card hin).trans hj
    have hh := Rails.SparsePalette.frame_volume slots.length _ B size J
      (NeZero.pos _) (Rails.RectangularStrips.length_le_tight (fun s => H.getD s 0)) (by
        simpa [Rails.SparsePalette.keptMarks] using Nat.succ_le_succ hd)
    exact (Rails.SparsePalette.frame_bound slots B J E).trans (Nat.mul_le_mul hr hh)

end
end TranslationTiling.FiniteCompiler.Effective

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective Compiler.StripLift Rails.Strips
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

def quotientArgs (z : GuardedAssemblyBySlopeData) : GuardedAssemblyBySlopeData :=
  (((seedQuotientOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),z.2)

@[fun_prop] theorem quotientArgs_primrec : Primrec quotientArgs := by
  unfold quotientArgs seedQuotientOrder
  fun_prop

def seedSparseAssembly (z : GuardedAssemblyBySlopeData) : Tile 3 :=
  guardedSparseAssembly (quotientArgs z)

theorem seedSparseAssembly_computable : Computable seedSparseAssembly :=
  guardedSparseAssembly_computable.comp quotientArgs_primrec.to_comp

def seedBestAssembly (z : GuardedAssemblyBySlopeData) : Tile 3 :=
  let baseline := seedQuotientAssembly z
  let sparse := seedSparseAssembly z
  if sparse.length≤baseline.length then sparse else baseline

attribute [local irreducible] seedQuotientAssembly seedSparseAssembly in
theorem seedBestAssembly_computable : Computable seedBestAssembly := by
  let select (z : Tile 3×Tile 3) := if z.2.length≤z.1.length then z.2 else z.1
  have h : Primrec select := by unfold select; fun_prop
  exact (h.to_comp.comp (seedQuotientAssembly_computable.pair seedSparseAssembly_computable)).of_eq (fun _ => rfl)

theorem seedSparseAssembly_precise {N P X R J : ℕ} {H : List ℕ} {L : List CyclicTile}
    (hq : SeedQuotientReady N R L) (hN : 0<N) (hP : 3<P) (hX : 2313≤X)
    (hpr : PrimeBound N P) (hP₁ : P≤X^2) (hP₂ : P+3≤2*X^2)
    (hR : 0<R) (hL : 0<L.length) (hsX : L.length≤X)
    (hne : ∀ F∈L, F≠[]) (hmass : ∀ F∈L, (cyclicTileSet N F).card≤J)
    (hstrip : ∀ F∈L, ∀ f∈F, TestSupportAt 35 (fun s => H.getD s 0) f.1)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N) ∈ cyclicTileSet N (L.getD 0 [])) :
    let z : GuardedAssemblyBySlopeData := (((N,P,X),R,H),L)
    let U := seedSparseAssembly z
    U≠[] ∧ FaceConnected U ∧ (coversDeck N L ↔ TranslationTiling.Tiles U) ∧
      ∀ S, (sparseJumps (quotientArgs z)).toFinset.card≤S →
        U.length≤sparseVolumeCap H R (J/(35*discardedOrder)) (reservedPrimeCapWith true X P) S := by
  let M := seedQuotientOrder N
  have he : N=M*(35*discardedOrder) := hq.factor
  have hd : M∣N := ⟨_,he⟩
  have hM : 0<M := Nat.pos_of_ne_zero (fun h => by rw [he,h,zero_mul] at hN; omega)
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero (35*discardedOrder) := ⟨by decide⟩
  have hp : PrimeBound M P := by
    intro p hp
    have hle := Nat.le_of_dvd hN hd
    rcases hpr p (List.mem_range.mpr ((List.mem_range.mp hp).trans_le (Nat.succ_le_succ hle))) with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl fun hh => h (hh.trans hd))
    · exact Or.inr (Or.inr h)
  have hm (F : CyclicTile) (hF : F∈L) : (cyclicTileSet M F).card≤J/(35*discardedOrder) := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<35*discardedOrder)).mpr
    have aux {A : ℕ} (h : A=M*(35*discardedOrder)) (d : M∣A) (hf : FullFibres d F) :
        (cyclicTileSet M F).card*(35*discardedOrder) ≤ (cyclicTileSet A F).card := by
      subst A
      exact fullFibres_mass F hf
    exact (aux he hd (hq.full F hF)).trans (hmass F hF)
  have hk (k : ℤ) : (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod M)∈cyclicTileSet M (L.getD 0 []) := by
    have h := (hq.full _ (getD_mem_of_lt _ _ _ hL) _).mp (hker k)
    change ((0:Plane),ZMod.castHom hd (ZMod M) (((R:ℤ)*k:ℤ) : ZMod N)) ∈ _ at h
    simpa only [map_intCast] using h
  obtain ⟨hne',hc,ht,hv⟩ := guardedSparseAssembly_facts hM hP hX hp hP₁ hP₂ hR
    hq.period_dvd hL hsX hne hm hstrip hk
  exact ⟨hne',hc,(coversDeck_of_fullFibres hd hq.full).trans ((coversDeck_indexed M L).trans ht),hv⟩

def sparseAssemblyVolume (z : GuardedAssemblyBySlopeData) (mass : ℕ) : ℕ :=
  sparseVolumeCap z.1.2.2 z.1.2.1 (mass/(35*discardedOrder))
    (reservedPrimeCapWith true z.1.1.2.2 z.1.1.2.1)
    (sparseJumps (quotientArgs z)).toFinset.card

def seedBestVolume (z : GuardedAssemblyBySlopeData) (mass : ℕ) : ℕ :=
  min (rectangularVolumeCap (fun j => z.1.2.2.getD j 0) z.1.2.1 (mass/35)
    (reservedPrimeCapWith true z.1.1.2.2 z.1.1.2.1)) (discardedOrder*sparseAssemblyVolume z mass)

theorem seedBestAssembly_precise {N P X R J : ℕ} {H : List ℕ} {L : List CyclicTile}
    (hq : SeedQuotientReady N R L) (hN : 0<N) (hP : 3<P) (hX : 2313≤X)
    (hpr : PrimeBound N P) (hP₁ : P≤X^2) (hP₂ : P+3≤2*X^2)
    (hR : 0<R) (hL : 0<L.length) (hsX : L.length≤X)
    (hne : ∀ F∈L, F≠[]) (hmass : ∀ F∈L, (cyclicTileSet N F).card≤J)
    (hstrip : ∀ F∈L, ∀ f∈F, TestSupportAt 35 (fun s => H.getD s 0) f.1)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N) ∈ cyclicTileSet N (L.getD 0 [])) :
    let z : GuardedAssemblyBySlopeData := (((N,P,X),R,H),L)
    let U := seedBestAssembly z
    U≠[] ∧ FaceConnected U ∧ (coversDeck N L ↔ TranslationTiling.Tiles U) ∧
      discardedOrder*U.length≤seedBestVolume z J := by
  obtain ⟨hn₁,hc₁,ht₁,hv₁⟩ :=
    seedQuotientAssembly_precise hq hN hP hX hpr hP₁ hP₂ hR hL hsX hne hmass hstrip hker
  obtain ⟨hn₂,hc₂,ht₂,hv₂⟩ :=
    seedSparseAssembly_precise hq hN hP hX hpr hP₁ hP₂ hR hL hsX hne hmass hstrip hker
  dsimp only
  unfold seedBestAssembly seedBestVolume
  dsimp only
  split
  · rename_i h
    exact ⟨hn₂,hc₂,ht₂,le_min ((Nat.mul_le_mul_left _ h).trans hv₁)
      (Nat.mul_le_mul_left _ (hv₂ _ le_rfl))⟩
  · rename_i h
    exact ⟨hn₁,hc₁,ht₁,le_min hv₁
      (Nat.mul_le_mul_left _ ((Nat.le_of_lt (Nat.lt_of_not_ge h)).trans (hv₂ _ le_rfl)))⟩

end
end TranslationTiling.FiniteCompiler.Effective
