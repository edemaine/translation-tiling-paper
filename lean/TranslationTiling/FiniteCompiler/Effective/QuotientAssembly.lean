import TranslationTiling.FiniteCompiler.Effective.QuotientMaskCodes
import TranslationTiling.FiniteCompiler.Effective.GuardedAssembly

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective Compiler.StripLift Rails.Strips
open scoped Classical
noncomputable section

/-- The first test is the kernel. The next 402 are arithmetic dependence
tests, followed by the two tests on the discarded coordinates. -/
def omitSharedTests (L : List CyclicTile) : List CyclicTile :=
  L.take 403 ++ L.drop 405

@[fun_prop] theorem omitSharedTests_primrec : Primrec omitSharedTests := by
  unfold omitSharedTests
  exact appendList (Primrec.list_take.comp (Primrec.const 403) Primrec.id)
    (Primrec.list_drop.comp (Primrec.const 405) Primrec.id)

theorem omitSharedTests_sublist (L : List CyclicTile) : (omitSharedTests L).Sublist L := by
  unfold omitSharedTests
  have hd : (L.drop 405).Sublist (L.drop 403) := by
    simpa only [List.drop_drop] using List.drop_sublist 2 (L.drop 403)
  have he := (List.Sublist.refl (L.take 403)).append hd
  rwa [List.take_append_drop] at he

theorem omitSharedTests_split (A B : List CyclicTile) (D E : CyclicTile) (h : A.length = 403) :
    omitSharedTests (A ++ D :: E :: B) = A ++ B := by
  unfold omitSharedTests
  have ht : (A ++ D :: E :: B).take A.length = A := by
    induction A with
    | nil => rfl
    | cons a A ih => simp [ih]
  have hd (S : List CyclicTile) : (S ++ D :: E :: B).drop (S.length+2) = B := by
    induction S with
    | nil => rfl
    | cons a S ih => simpa only [List.cons_append,List.length_cons,Nat.succ_add,List.drop_succ_cons] using ih
  rw [← h,ht, show 405 = A.length + 2 by omega,hd A]


def coversDeck (N : ℕ) (L : List CyclicTile) : Prop :=
  ∃ A : Set (Plane × ZMod N), ∀ F ∈ L, Tiles (cyclicTileSet N F) A

theorem coversDeck_full {M : ℕ} (hc : M.Coprime discardedOrder)
    {L : List CyclicTile} (hfull : ∀ F ∈ L, FullFibres (dvd_mul_right M discardedOrder) F) :
    coversDeck (M*discardedOrder) L ↔ coversDeck M L := by
  constructor
  · rintro ⟨S,hS⟩
    exact ⟨Prod.fst '' (quotientEquiv hc '' S),fun F hF =>
      ((tiles_fullFibres hc (hfull F hF) S).mp (hS F hF)).2⟩
  · rintro ⟨S,hS⟩
    let T : Set ((Plane × ZMod M) × ZMod discardedOrder) := (fun x => (x,0)) '' S
    let Q := (quotientEquiv hc).symm '' T
    have eQ : quotientEquiv hc '' Q = T := by simp [Q,Set.image_image,Function.comp_def]
    have hinj : Set.InjOn Prod.fst T := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
      exact congrArg (fun x => (x,(0 : ZMod discardedOrder))) he
    have hT : Prod.fst '' T = S := by simp [T,Set.image_image,Function.comp_def]
    refine ⟨Q,fun F hF => (tiles_fullFibres hc (hfull F hF) Q).mpr ?_⟩
    rw [eQ,hT]
    exact ⟨hinj,hS F hF⟩

theorem coversDeck_indexed (N : ℕ) (L : List CyclicTile) :
    coversDeck N L ↔ ∃ A : Set (Plane × ZMod N),
      ∀ i : Fin L.length, Tiles (cyclicTileSet N (L.getD i.val [])) A := by
  unfold coversDeck
  apply exists_congr
  intro A
  constructor
  · intro h i
    exact h _ (getD_mem_of_lt _ _ _ i.isLt)
  · intro h F hF
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hF
    simpa only [List.getD_eq_getElem _ _ i.isLt,List.get_eq_getElem] using h i

theorem coversDeck_omitShared {M : ℕ} (hc : M.Coprime discardedOrder)
    {K D E : CyclicTile} {A B : List CyclicTile} (hlen : A.length = 402)
    (hfull : ∀ F ∈ K :: (A ++ B), FullFibres (dvd_mul_right M discardedOrder) F)
    (hdiscard : ∀ S : Set (Plane × ZMod M), Tiles (cyclicTileSet M K) S →
      let lift := (quotientEquiv hc).symm '' ((fun x => (x,(0 : ZMod discardedOrder))) '' S)
      Tiles (cyclicTileSet (M*discardedOrder) D) lift ∧
        Tiles (cyclicTileSet (M*discardedOrder) E) lift) :
    coversDeck (M*discardedOrder) (K :: (A ++ D :: E :: B)) ↔
      coversDeck M (omitSharedTests (K :: (A ++ D :: E :: B))) := by
  rw [show K :: (A ++ D :: E :: B) = (K :: A) ++ D :: E :: B from rfl,
    omitSharedTests_split _ _ _ _ (by simp [hlen])]
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨Prod.fst '' (quotientEquiv hc '' S),?_⟩
    intro F hF
    have hm : F ∈ (K :: A) ++ D :: E :: B := by
      rcases List.mem_append.mp hF with ha | hb
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (by simp [hb])
    exact ((tiles_fullFibres hc (hfull F hF) S).mp (hS F hm)).2
  · rintro ⟨S,hS⟩
    let T : Set ((Plane × ZMod M) × ZMod discardedOrder) := (fun x => (x,0)) '' S
    let Q := (quotientEquiv hc).symm '' T
    have eQ : quotientEquiv hc '' Q = T := by simp [Q,Set.image_image,Function.comp_def]
    have hinj : Set.InjOn Prod.fst T := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
      exact congrArg (fun x => (x,(0 : ZMod discardedOrder))) he
    have hT : Prod.fst '' T = S := by simp [T,Set.image_image,Function.comp_def]
    have ⟨hd,he⟩ := hdiscard S (hS K (by simp))
    refine ⟨Q,?_⟩
    intro F hF
    simp only [List.mem_append,List.mem_cons] at hF
    rcases hF with hF | rfl | rfl | hF
    · have hm : F ∈ (K :: A) ++ B := List.mem_append_left _ (List.mem_cons.mpr hF)
      exact (tiles_fullFibres hc (hfull F hm) Q).mpr (by rw [eQ,hT]; exact ⟨hinj,hS F hm⟩)
    · exact hd
    · exact he
    · have hm : F ∈ (K :: A) ++ B := List.mem_append_right _ hF
      exact (tiles_fullFibres hc (hfull F hm) Q).mpr (by rw [eQ,hT]; exact ⟨hinj,hS F hm⟩)

def quotientAssembly (z : GuardedAssemblyData) : Tile 3 :=
  guardedAssembly (((reducedOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),
    omitSharedTests z.2)

def quotientAssemblyBySlope (z : GuardedAssemblyBySlopeData) : Tile 3 :=
  guardedAssemblyBySlope
    (((reducedOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),omitSharedTests z.2)

def quotientAssemblyAllBySlope (z : GuardedAssemblyBySlopeData) : Tile 3 :=
  guardedAssemblyBySlope
    (((reducedOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),z.2)

theorem quotientAssemblyAllBySlope_computable : Computable quotientAssemblyAllBySlope :=
  guardedAssemblyBySlope_computable.comp (show Primrec
    (fun z : GuardedAssemblyBySlopeData =>
      (((reducedOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),z.2)) from by
        unfold reducedOrder
        fun_prop).to_comp

theorem quotientAssembly_computable : Computable quotientAssembly :=
  guardedAssembly_computable.comp (show Primrec
    (fun (z : GuardedAssemblyData) => (((reducedOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),
      omitSharedTests z.2)) from by unfold reducedOrder; fun_prop).to_comp

theorem quotientAssemblyBySlope_computable : Computable quotientAssemblyBySlope :=
  guardedAssemblyBySlope_computable.comp (show Primrec
    (fun (z : GuardedAssemblyBySlopeData) => (((reducedOrder z.1.1.1,z.1.1.2.1,z.1.1.2.2),z.1.2.1,z.1.2.2),
      omitSharedTests z.2)) from by unfold reducedOrder; fun_prop).to_comp

/-- The numerical properties that allow the same geometric assembly to run in
the smaller cyclic factor. -/
structure QuotientReady (N R : ℕ) (L : List CyclicTile)
    (kept : List CyclicTile := omitSharedTests L) : Prop where
  divides : discardedOrder ∣ N
  coprime : (reducedOrder N).Coprime discardedOrder
  period_dvd : R ∣ reducedOrder N
  head_mem : L.getD 0 [] ∈ kept
  head_eq : (kept).getD 0 [] = L.getD 0 []
  full : ∀ F ∈ kept, FullFibres (reducedOrder_dvd N divides) F
  covers : coversDeck N L ↔ coversDeck (reducedOrder N) kept
  sublist : kept.Sublist L

theorem quotientReady_full {N R : ℕ} {L : List CyclicTile} (hne : L ≠ [])
    (hdiv : discardedOrder ∣ N) (hcop : (reducedOrder N).Coprime discardedOrder)
    (hp : R ∣ reducedOrder N)
    (hfull : ∀ F ∈ L, FullFibres (reducedOrder_dvd N hdiv) F) :
    QuotientReady N R L L :=
  ⟨hdiv,hcop,hp,getD_mem_of_lt _ _ _ (List.length_pos_iff.mpr hne),rfl,hfull,
    (by
      obtain ⟨M,hM⟩ : ∃ M, N = M*discardedOrder :=
        ⟨reducedOrder N,reducedOrder_factor hdiv⟩
      subst N
      have he : reducedOrder (M*discardedOrder) = M := Nat.mul_div_cancel _ discardedOrder_pos
      rw [he] at hcop
      have hf : ∀ F ∈ L, FullFibres (dvd_mul_right M discardedOrder) F := by
        simpa only [he] using hfull
      simpa only [he] using coversDeck_full hcop hf),
    List.Sublist.refl _⟩

private theorem QuotientReady.mass {N R J : ℕ} {L kept : List CyclicTile}
    (h : QuotientReady N R L kept) (hN : 0<N)
    (hmass : ∀ F ∈ L, (cyclicTileSet N F).card ≤ J) :
    ∀ F ∈ kept, (cyclicTileSet (reducedOrder N) F).card ≤ J/discardedOrder := by
  intro F hF
  have heq : ∀ {N M : ℕ} (he : N=M*discardedOrder)
      (hc : M.Coprime discardedOrder) (hd : M ∣ N),
      FullFibres hd F → (cyclicTileSet N F).card = (cyclicTileSet M F).card*discardedOrder := by
    rintro _ _ rfl hc _ hf
    letI : NeZero discardedOrder := ⟨discardedOrder_pos.ne'⟩
    exact fullFibres_card hc hf
  have hc := heq (reducedOrder_factor h.divides) h.coprime _ (h.full F hF)
  exact (Nat.le_div_iff_mul_le discardedOrder_pos).mpr
    (hc ▸ hmass F (h.sublist.subset hF))

private theorem QuotientReady.primeBound {N R P : ℕ} {L kept : List CyclicTile}
    (h : QuotientReady N R L kept) (hn : 0<N) (hp : PrimeBound N P) :
    PrimeBound (reducedOrder N) P := by
  intro p hp'
  have hm := Nat.le_of_dvd hn (reducedOrder_dvd N h.divides)
  rcases hp p (List.mem_range.mpr ((List.mem_range.mp hp').trans_le (Nat.succ_le_succ hm))) with h'|h'|h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl (fun hd => h' (hd.trans (reducedOrder_dvd N h.divides))))
  · exact Or.inr (Or.inr h')

private theorem QuotientReady.project_column {N R : ℕ} {L kept : List CyclicTile}
    (h : QuotientReady N R L kept)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N) ∈
      cyclicTileSet N (L.getD 0 [])) :
    ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod (reducedOrder N)) ∈
      cyclicTileSet (reducedOrder N) ((kept).getD 0 []) := by
  intro k
  rw [h.head_eq]
  have hp := (h.full _ h.head_mem _).mp (hker k)
  change ((0:Plane), ZMod.castHom (reducedOrder_dvd N h.divides) (ZMod (reducedOrder N))
    ((R:ℤ)*k : ℤ)) ∈ _ at hp
  rwa [map_intCast] at hp

private theorem QuotientReady.reduced_pos {N R : ℕ} {L kept : List CyclicTile}
    (h : QuotientReady N R L kept) (hN : 0<N) : 0<reducedOrder N := by
  have he := reducedOrder_factor h.divides
  exact Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at he; omega)

theorem quotientAssemblyBySlope_precise {N P X R J : ℕ} {H : List ℕ} {L kept : List CyclicTile}
    (hq : QuotientReady N R L kept)
    (hN : 0 < N) (hP : 3 < P) (hX : 2313 ≤ X) (hpr : PrimeBound N P)
    (hP₁ : P ≤ X^2) (hP₂ : P+3 ≤ 2*X^2)
    (hR : 0 < R) (hsX : L.length ≤ X)
    (hne : ∀ F ∈ L, F ≠ [])
    (hmass : ∀ F ∈ L, (cyclicTileSet N F).card ≤ J)
    (hstrip : ∀ F ∈ L, ∀ f ∈ F, TestSupportAt 35 (fun s => H.getD s 0) f.1)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N) ∈ cyclicTileSet N (L.getD 0 [])) :
    let U := guardedAssemblyBySlope (((reducedOrder N,P,X),R,H),kept)
    U ≠ [] ∧ FaceConnected U ∧ (coversDeck N L ↔ TranslationTiling.Tiles U) ∧
      discardedOrder*U.length ≤ rectangularVolumeCap (fun s => H.getD s 0) R J
        (reservedPrimeCapWith true X P) := by
  have hm := hq.reduced_pos hN
  have hs := hq.sublist
  obtain ⟨hne',hconn,hiff,hvol⟩ := guardedAssemblyBySlope_precise
    hm hP hX (hq.primeBound hN hpr) hP₁ hP₂ hR (Nat.le_of_dvd hm hq.period_dvd)
    (List.length_pos_of_mem hq.head_mem) (hs.length_le.trans hsX)
    (fun F hF => hne F (hs.subset hF)) (hq.mass hN hmass)
    (fun F hF => hstrip F (hs.subset hF)) (hq.project_column hker)
  refine ⟨hne',hconn,hq.covers.trans ((coversDeck_indexed ..).trans hiff),?_⟩
  apply (Nat.mul_le_mul_left discardedOrder hvol).trans
  unfold rectangularVolumeCap
  have hJ := Nat.div_mul_le_self J discardedOrder
  calc
    _ = 45 * ((J / discardedOrder * discardedOrder) * reservedPrimeCapWith true X P) *
        Rails.Thin.bestCap (Rails.RectangularStrips.tightCountCap (fun s => H.getD s 0)) (3*(4*R+1)+401) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hJ))

theorem quotientAssembly_facts {N P X R H J : ℕ} {L : List CyclicTile}
    (hq : QuotientReady N R L)
    (hN : 0 < N) (hP : 3 < P) (hX : 2313 ≤ X) (hpr : PrimeBound N P)
    (hP₁ : P ≤ X^2) (hP₂ : P+3 ≤ 2*X^2)
    (hR : 0 < R) (hsX : L.length ≤ X)
    (hne : ∀ F ∈ L, F ≠ [])
    (hmass : ∀ F ∈ L, (cyclicTileSet N F).card ≤ J)
    (hstrip : ∀ F ∈ L, ∀ f ∈ F, TestSupportAt 35 (fun _ => H) f.1)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N) ∈ cyclicTileSet N (L.getD 0 [])) :
    let U := quotientAssembly (((N,P,X),R,H),L)
    U ≠ [] ∧ FaceConnected U ∧ (coversDeck N L ↔ TranslationTiling.Tiles U) ∧
      discardedOrder*U.length ≤ reservedVolumeCap 35 (fun _ => H) R J (reservedCap X P) := by
  have hm := hq.reduced_pos hN
  have hs := omitSharedTests_sublist L
  obtain ⟨hne',hconn,hiff,hvol⟩ := guardedAssembly_facts
    hm hP hX (hq.primeBound hN hpr) hP₁ hP₂ hR (Nat.le_of_dvd hm hq.period_dvd)
    (List.length_pos_of_mem hq.head_mem) (hs.length_le.trans hsX)
    (fun F hF => hne F (hs.subset hF)) (hq.mass hN hmass)
    (fun F hF => hstrip F (hs.subset hF)) (hq.project_column hker)
  refine ⟨hne',hconn,hq.covers.trans ((coversDeck_indexed ..).trans hiff),?_⟩
  apply (Nat.mul_le_mul_left discardedOrder hvol).trans
  unfold reservedVolumeCap
  let a := countCapAt 35 (fun _ => H)
  let B := railHeight (3*R+1)
  have hJ := Nat.div_mul_le_self J discardedOrder
  calc
    _ = Size.mssPieceCap * ((J / discardedOrder * discardedOrder) * reservedCap X P) *
        (216*(4*a+7*(B+2)+1)*(4*a+1)) := by dsimp only [a,B]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hJ))

end
end TranslationTiling.FiniteCompiler.Effective
