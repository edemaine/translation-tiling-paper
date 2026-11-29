import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalGuards
import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuard
import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalInvariance

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler Compiler.Effective FiniteCompiler.Effective
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)
local instance rankedAxisNumericalGuardProofDecEq : DecidableEq (SharedCoordinates.Ambient s.layout) :=
  fun a b => Classical.propDecidable (a = b)

def readModuli : Observation k m → ℕ × ℕ
  | .inl i => ((fourValueLayout 0).firstSize i,(fourValueLayout 0).secondSize i)
  | .inr (.inl (i,j)) => (1,s.marker i j)
  | .inr (.inr i) => (1,s.fallback i)

theorem observe_decode_zero (j : Observation k m) (n : ℕ) :
    s.observe j (decode s.layout n) = 0 ↔
      n % (s.readModuli j).1 = 0 ∧ n % (s.readModuli j).2 = 0 := by
  rcases j with i | ⟨i,j⟩ | i
  · let A := (fourValueLayout 0).firstSize i
    let B := (fourValueLayout 0).secondSize i
    change ((n : ZMod A),(n : ZMod B)) = (0,0) ↔ n % A = 0 ∧ n % B = 0
    simp only [Prod.mk.injEq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  · change s.observeMarker i j (decode s.layout n) = 0 ↔ n % 1 = 0 ∧ n % s.marker i j = 0
    rw [s.observedMarker_decode]
    simp [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_one]
  · change s.observeFallback i (decode s.layout n) = 0 ↔ n % 1 = 0 ∧ n % s.fallback i = 0
    rw [s.observedFallback_decode]
    simp [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,Nat.mod_one]

variable {t : ℕ} [NeZero t] (B : ZMod t → s.GuardBlock)

theorem numericalGuard_correct_of_rows (rows : List CycleRow)
    (hrows : ∀ n : ℕ, CycleTest rows n ↔
      ∀ i : RankedRow k m, (n : SharedCoordinates.Low s.layout i) =
        (s.guardShift B (s.guardObservation B (decode s.layout n))).2 i) :
    (cycleCodes (order s.layout) rows).toFinset.image (decodePoint s.layout) = s.guardMask B := by
  let P (f : Factor s.layout) : Prop :=
    ∀ i : RankedRow k m, (baseProjection s.layout (0,f)).2 i =
      (s.guardShift B (s.guardObservation B f)).2 i
  have he (n : ℕ) : decide (CycleTest rows n) = true ↔ P (decode s.layout n) := by
    rw [decide_eq_true_eq,hrows]
    exact forall_congr' (fun i => by rw [show (baseProjection s.layout (0,decode s.layout n)).2 i =
      (n : SharedCoordinates.Low s.layout i) from CyclicShear.low_natCast _ _])
  ext x
  change x ∈ (((List.range (order s.layout)).filter fun n => decide (CycleTest rows n)).map
    fun n => ((0:Plane),n)).toFinset.image (decodePoint s.layout) ↔ x ∈ s.guardMask B
  refine (decoded_range_filter_iff s.layout s.crt 0 (fun n => decide (CycleTest rows n)) P he x).trans ?_
  rw [s.mem_guardMask B]
  constructor
  · rintro ⟨hp,hv⟩
    exact Prod.ext hp (funext hv)
  · intro h
    exact ⟨congrArg Prod.fst h,fun i => congrFun (congrArg Prod.snd h) i⟩

theorem readModuli_pos (j : Observation k m) : 0 < (s.readModuli j).1 ∧ 0 < (s.readModuli j).2 := by
  rcases j with i | ⟨i,j⟩ | i
  · exact (fourValueModuli_positive i).2
  · exact ⟨Nat.one_pos,(s.prime_isPrime (.inl (i,.inr j))).pos⟩
  · exact ⟨Nat.one_pos,(s.prime_isPrime (.inr i)).pos⟩

theorem trigger_row_test (i : RankedRow k m) (a b u n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    CycleRowTest (s.layout.lowSize i,a,b,triggerTable a b u) n ↔
      (n : SharedCoordinates.Low s.layout i) =
        if n%a = 0 ∧ n%b = 0 then 0 else (u : SharedCoordinates.Low s.layout i) := by
  letI : NeZero a := ⟨ha.ne'⟩
  letI : NeZero b := ⟨hb.ne'⟩
  letI : NeZero (s.layout.lowSize i) := ⟨(s.layout.lowSize_pos i).ne'⟩
  have h := triggerTable_apply u ((n : ZMod a),(n : ZMod b))
  simp only [ZMod.val_natCast,show (0 : ZMod a × ZMod b) = (0,0) from rfl,Prod.mk.injEq,
    ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] at h
  unfold CycleRowTest
  dsimp only
  rw [h]
  split
  · simp [ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  · change n % s.layout.lowSize i = u % s.layout.lowSize i ↔
      (n : ZMod (s.layout.lowSize i)) = (u : ZMod (s.layout.lowSize i))
    rw [← (ZMod.val_injective _).eq_iff,ZMod.val_natCast,ZMod.val_natCast]

private def rowForMoves (i : RankedRow k m) (moves : List MoveCode) : CycleRow :=
  let (_,a,b,u) := moves.getD ((moves.map Prod.fst).idxOf (rowNumber i)) (0,1,1,0)
  (s.layout.lowSize i,a,b,triggerTable a b u)

theorem guardRows_test (cycle : List ReadCode) (n : ℕ) :
    CycleTest (guardRows k m cycle) n ↔
      ∀ i : RankedRow k m, CycleRowTest ((parameters k m).rowForMoves i (guardMoves cycle)) n := by
  let P := parameters k m
  have h (i : RankedRow k m) :
      P.rowForMoves i (guardMoves cycle) =
        (let r := (numericalRow k m (rowNumber i)).1
         let moves := guardMoves cycle
         let (_,a,b,u) := moves.getD ((moves.map Prod.fst).idxOf (rowNumber i)) (0,1,1,0)
         (r,a,b,triggerTable a b u)) := by
    unfold rowForMoves
    rw [numericalRow_eq]
  unfold CycleTest guardRows
  simp only [List.mem_map,List.mem_range,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro hall i
    refine hall _ (rowNumber i) ⟨?_,(h i).symm⟩
    rw [←rowEquiv_val]
    exact (rowEquiv k m i).isLt
  · rintro hall x j ⟨hj,rfl⟩
    let i := (rowEquiv k m).symm ⟨j,hj⟩
    have hval : rowNumber i = j := by rw [←rowEquiv_val,Equiv.apply_symm_apply]
    have ht := hall i
    change CycleRowTest (P.rowForMoves i (guardMoves cycle)) n at ht
    rw [h i,hval] at ht
    exact ht

theorem rowForMoves_not_mem (i : RankedRow k m) (moves : List MoveCode)
    (h : rowNumber i ∉ moves.map Prod.fst) :
    s.rowForMoves i moves = (s.layout.lowSize i,1,1,[0]) := by
  unfold rowForMoves
  rw [List.idxOf_eq_length_iff.mpr h,List.length_map,List.getD_eq_default]
  · rfl
  · exact Nat.le_refl _

theorem rowForMoves_mem (i : RankedRow k m) (moves : List MoveCode)
    (hkeys : (moves.map Prod.fst).Nodup) (a b u : ℕ) (hm : (rowNumber i,a,b,u) ∈ moves) :
    s.rowForMoves i moves = (s.layout.lowSize i,a,b,triggerTable a b u) := by
  obtain ⟨j,hj,hv⟩ := List.mem_iff_getElem.mp hm
  have hk : (moves.map Prod.fst)[j]'(by simpa only [List.length_map] using hj) = rowNumber i := by
    rw [List.getElem_map,hv]
  have hi : (moves.map Prod.fst).idxOf (rowNumber i) = j := by
    rw [←hk]
    exact hkeys.idxOf_getElem _ _
  unfold rowForMoves
  rw [hi,List.getD_eq_getElem moves _ hj,hv]


def optionalModuli (j : Option (Observation k m)) : ℕ × ℕ :=
  (j.map s.readModuli).getD (1,1)

private theorem observeOptional_decode_zero (j : Option (Observation k m)) (n : ℕ) :
    s.observeOptional j (decode s.layout n) = 0 ↔
      n % (s.optionalModuli j).1 = 0 ∧ n % (s.optionalModuli j).2 = 0 := by
  cases j
  · simp [observeOptional,optionalModuli,Nat.mod_one]
  · exact s.observe_decode_zero _ n

private theorem optionalModuli_pos (j : Option (Observation k m)) :
    0 < (s.optionalModuli j).1 ∧ 0 < (s.optionalModuli j).2 := by
  cases j
  · exact ⟨Nat.one_pos,Nat.one_pos⟩
  · exact s.readModuli_pos _

def displacement (b : GuardBlock s) (head : Bool) (i : RankedRow k m) :
    SharedCoordinates.Low s.layout i :=
  if head then b.headShift i else b.enterShift i

def observedBy (j : ZMod t) (head : Bool) : Option (Observation k m) :=
  if head then (B j).head else some (B (j-1)).exit

private theorem shift_eq_one_move (z : ZMod t) (kind : Bool) (i : RankedRow k m)
    (sep : ∀ j other, (j,other) ≠ (z,kind) → s.displacement (B j) other i = 0) (f : Factor s.layout) :
    (s.guardShift B (s.guardObservation B f)).2 i =
      if s.observeOptional (s.observedBy B z kind) f = 0 then 0 else s.displacement (B z) kind i := by
  unfold guardShift
  simp only [Finset.sum_apply,Pi.add_apply]
  rw [Finset.sum_eq_single z]
  · cases kind
    · have h := sep z true (by simp)
      change (B z).headShift i = 0 at h
      change (if s.observe (B (z-1)).exit f = 0 then 0 else (B z).enterShift) i +
        (if s.observeOptional (B z).head f = 0 then 0 else (B z).headShift) i =
          if s.observe (B (z-1)).exit f = 0 then 0 else (B z).enterShift i
      by_cases he : s.observe (B (z-1)).exit f = 0 <;>
        by_cases hf : s.observeOptional (B z).head f = 0 <;> simp [he,hf,h]
    · have h := sep z false (by simp)
      change (B z).enterShift i = 0 at h
      change (if s.observe (B (z-1)).exit f = 0 then 0 else (B z).enterShift) i +
        (if s.observeOptional (B z).head f = 0 then 0 else (B z).headShift) i =
          if s.observeOptional (B z).head f = 0 then 0 else (B z).headShift i
      by_cases he : s.observe (B (z-1)).exit f = 0 <;>
        by_cases hf : s.observeOptional (B z).head f = 0 <;> simp [he,hf,h]
  · intro j _ hj
    have he := sep j false (by intro h; exact hj (congrArg Prod.fst h))
    have hh := sep j true (by intro h; exact hj (congrArg Prod.fst h))
    change (B j).enterShift i = 0 at he
    change (B j).headShift i = 0 at hh
    split <;> split <;> simp [Pi.zero_apply,he,hh]
  · simp

private theorem shift_eq_no_move (i : RankedRow k m)
    (hz : ∀ j kind, s.displacement (B j) kind i = 0) (f : Factor s.layout) :
    (s.guardShift B (s.guardObservation B f)).2 i = 0 := by
  unfold guardShift
  simp only [Finset.sum_apply,Pi.add_apply]
  apply Finset.sum_eq_zero
  intro j _
  have he := hz j false
  have hh := hz j true
  change (B j).enterShift i = 0 at he
  change (B j).headShift i = 0 at hh
  split <;> split <;> simp [Pi.zero_apply,he,hh]

/-- Each low row has either no displacement or one displacement triggered
by a single read. This specification is independent of the cycle ordering. -/
def GuardMovesMatch (cycle : List ReadCode) : Prop :=
  ((guardMoves cycle).map Prod.fst).Nodup ∧
    ∀ i : RankedRow k m,
      (rowNumber i ∉ (guardMoves cycle).map Prod.fst ∧ ∀ j kind, s.displacement (B j) kind i = 0) ∨
      ∃ z kind u,
        (let p := s.optionalModuli (s.observedBy B z kind)
         (rowNumber i,p.1,p.2,u) ∈ guardMoves cycle) ∧
        (u : SharedCoordinates.Low s.layout i) = s.displacement (B z) kind i ∧
        (∀ j other, (j,other) ≠ (z,kind) → s.displacement (B j) other i = 0)

theorem numericalGuard_correct (Bc : ZMod t → (parameters k m).GuardBlock) (cycle : List ReadCode)
    (h : (parameters k m).GuardMovesMatch Bc cycle) :
    (numericalGuard k m cycle).toFinset.image (decodePoint (parameters k m).layout) =
      (parameters k m).guardMask Bc := by
  let P := parameters k m
  unfold numericalGuard
  rw [numericalOrder_eq]
  apply P.numericalGuard_correct_of_rows Bc
  intro n
  rw [guardRows_test]
  apply forall_congr'
  intro i
  rcases h.2 i with ⟨hkeys,hz⟩ | ⟨j,kind,u,hm,hu,hsep⟩
  · rw [P.rowForMoves_not_mem _ _ hkeys,P.shift_eq_no_move Bc _ hz,cycleRowTest_zero,
      ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  · let p := P.optionalModuli (P.observedBy Bc j kind)
    have hp := P.optionalModuli_pos (P.observedBy Bc j kind)
    have hobs := P.observeOptional_decode_zero (P.observedBy Bc j kind) n
    rw [P.rowForMoves_mem _ _ h.1 _ _ _ hm,P.trigger_row_test _ _ _ _ _ hp.1 hp.2,
      P.shift_eq_one_move Bc j kind i hsep,hobs,hu]
    by_cases he : n % p.1 = 0 ∧ n % p.2 = 0
    · simp only [p] at he
      simp only [if_pos he]
    · simp only [p] at he
      simp only [if_neg he]
      exact Iff.rfl


end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
