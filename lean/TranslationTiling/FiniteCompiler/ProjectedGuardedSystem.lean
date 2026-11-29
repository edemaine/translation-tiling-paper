import TranslationTiling.FiniteCompiler.GuardedSystem
import TranslationTiling.SudokuArithmetic.ProjectedQueryGuards

namespace TranslationTiling.FiniteCompiler.GuardedCompiler

open PairSmall
open Sudoku.PairBoard (ProjectedQueryBoard ProjectedQueryRule ProjectedMatch)
open Sudoku.PartialWord (codes5 codes7)
open scoped Classical

noncomputable section

local instance projectedGuardedFrame : SeedFrame := compactSeedFrame
local instance projectedGuardedPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance projectedGuardedPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {U : LeanWang.TileSet} {d : ℕ} (code : Code U d)
local instance projectedGuardedAlphabet : AlphabetFamily (system code) := alphabet code

variable (T : LeanWang.TileSet) (out inc : Fin d → Sudoku.PairBoard.ColorPair)

def projectedBad (i : QueryIndex d) : Prop :=
  ¬ ProjectedMatch T i.1 (out i.2.2.2.1) (inc i.2.2.2.2)

def projectedPatterns : List (PartialTest (system code)) :=
  (codes5.map (testP code) ++ codes7.map (testQ code)) ++
    ((Finset.univ : Finset (QueryIndex d)).filter (projectedBad T out inc)).toList.map (queryPattern code)


theorem projectedPatterns_has_arithmetic (p : PartialTest (system code))
    (hp : p ∈ projectedPatterns code T out inc) :
    ∃ i : Column (system code), i.val < 18 ∧ i ∈ p.columns := by
  rcases List.mem_append.mp hp with ha | hq
  · exact patterns_has_arithmetic code p (List.mem_append_left _ ha)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact query_has_arithmetic code i

private def tileIndex (W : WordArray (system code)) (i : Fin 2) (h : ℤ) : Fin d :=
  ⟨(W (atC i) h).val,by
    have ht : (W (atC i) h).val < arity d (atC i) := (W (atC i) h).isLt
    rwa [arity_c] at ht⟩

private theorem tileIndex_on_line (W : WordArray (system code)) (i : Fin 2) (x : Plane) :
    wordC code (fun n => W n (lineValue (system code) n x)) i =
      tileIndex code W i (x.1*Sudoku.PairBoard.position i+x.2) := by
  apply Fin.ext
  simp [wordC,tileIndex,lineValue,system,slope,atC,mul_comm,add_comm]

def projectedBoard (W : WordArray (system code)) : ProjectedQueryBoard :=
  ⟨(board code W).p,(board code W).q,
    fun h => out (tileIndex code W 0 h),fun h => inc (tileIndex code W 1 h)⟩

/-- The guard deck only needs indices of the two color pairs. Their relation
is checked at the zero-slope query, where both heights coincide. -/
theorem projected_of_selection (W : WordArray (system code))
    (hs : ∀ t : Fin 2, ∃ x : Plane, ∀ i, LetterSeedSet (system code) t i
      (W i (lineValue (system code) i x)))
    (h : ∀ x p, p ∈ projectedPatterns code T out inc →
      ¬ p.Matches (fun n => W n (lineValue (system code) n x))) :
    LeanWang.TilesPlane T := by
  have hA := arithmetic_of_avoids code W (fun x p hp _ =>
    h x p (List.mem_append_left _ hp))
  have hseed := nonconstant_of_seeds code W hs
  apply Sudoku.PairBoard.projected_query_soundness T (projectedBoard code out inc W) ?_ hA.1 hA.2 hseed
  intro j c c' a b hp hq
  let w : Word (system code) := fun i => W i (lineValue (system code) i (a,b))
  let i : QueryIndex d := (j,c,c',wordC code w 0,wordC code w 1)
  by_contra hn
  have he : projectedBad T out inc i := by
    unfold projectedBad
    simpa [i,w,tileIndex_on_line,projectedBoard,Sudoku.PairBoard.position,mul_comm,add_comm] using hn
  have hm : queryPattern code i ∈ projectedPatterns code T out inc := List.mem_append_right _
    (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩),rfl⟩)
  exact h (a,b) _ hm ((query_matches code i w).mpr
    ⟨by simpa [i,w,wordP_on_line,projectedBoard] using hp,
      by simpa [i,w,wordQ_on_line,projectedBoard] using hq,rfl,rfl⟩)


section Projection

variable {T}
variable {D : ℕ} (original : Code T D)
local instance projectedGuardedOriginalAlphabet : AlphabetFamily (system original) := alphabet original
variable (encodeOut encodeInc : LeanWang.TileIn T → Fin d)

/-- Replace the Wang labels by their projected indices while preserving all
arithmetic letters on their original columns. -/
def projectSelection (W : WordArray (system original)) : WordArray (system code) :=
  let lift (h : ℤ) : ∀ r : Roles, Letter (system code) (roleEquiv r) := fun r =>
    match r with
     | .inl p => ⟨(pEquiv (readP original W p h)).val,
         by change _ < arity d (atP p); rw [arity_p]; exact Fin.isLt _⟩
     | .inr (.inl q) => ⟨(qEquiv (readQ original W q h)).val,
         by change _ < arity d (atQ q); rw [arity_q]; exact Fin.isLt _⟩
     | .inr (.inr j) => ⟨((if j = 0 then encodeOut else encodeInc) (readC original W j h)).val,
         by change _ < arity d (atC j); rw [arity_c]; exact Fin.isLt _⟩
  fun i h => Equiv.piCongrLeft (fun j => Letter (system code) j) roleEquiv (lift h) i

@[simp] theorem readP_projectSelection (W : WordArray (system original)) (i : Fin 9) (h : ℤ) :
    readP code (projectSelection code original encodeOut encodeInc W) i h =
      readP original W i h := by
  apply pEquiv.injective
  apply Fin.ext
  simp [readP,projectSelection,atP,Equiv.piCongrLeft_apply_apply]

@[simp] theorem readQ_projectSelection (W : WordArray (system original)) (i : Fin 9) (h : ℤ) :
    readQ code (projectSelection code original encodeOut encodeInc W) i h =
      readQ original W i h := by
  apply qEquiv.injective
  apply Fin.ext
  simp [readQ,projectSelection,atQ,Equiv.piCongrLeft_apply_apply]

@[simp] theorem tileIndex_projectSelection (W : WordArray (system original)) (i : Fin 2) (h : ℤ) :
    tileIndex code (projectSelection code original encodeOut encodeInc W) i h =
      (if i = 0 then encodeOut else encodeInc) (readC original W i h) := by
  apply Fin.ext
  simp [tileIndex,projectSelection,atC,Equiv.piCongrLeft_apply_apply]


theorem exists_projected_selection (original : Code T D)
    (hOut : ∀ t, out (encodeOut t) = Sudoku.PairBoard.outgoing t.val)
    (hInc : ∀ t, inc (encodeInc t) = Sudoku.PairBoard.incoming t.val)
    (hT : LeanWang.TilesPlane T) :
    ∃ W : WordArray (system code),
      (∀ t i x, SharedSeed.residue (system code) x ∈ seedActiveRegion (system code) t →
        LetterSeedSet (system code) t i (W i (lineValue (system code) i x))) ∧
      ∀ x p, p ∈ projectedPatterns code T out inc →
        ¬ p.Matches (fun n => W n (lineValue (system code) n x)) := by
  obtain ⟨W,hW,hseed⟩ := exists_wordArray_of_wang original hT
  let V := projectSelection code original encodeOut encodeInc W
  let a (x : Plane) : Word (system original) := fun i => W i (lineValue (system original) i x)
  let b (x : Plane) : Word (system code) := fun i => V i (lineValue (system code) i x)
  have hP (x : Plane) : wordP code (b x) = wordP original (a x) := by
    rw [show wordP code (b x) = _ from wordP_on_line code V x,
      show wordP original (a x) = _ from wordP_on_line original W x]
    funext i
    exact readP_projectSelection code original encodeOut encodeInc W i _
  have hQ (x : Plane) : wordQ code (b x) = wordQ original (a x) := by
    rw [show wordQ code (b x) = _ from wordQ_on_line code V x,
      show wordQ original (a x) = _ from wordQ_on_line original W x]
    funext i
    exact readQ_projectSelection code original encodeOut encodeInc W i _
  have horiginal := (patterns_complete original W
    (fun x p hp _ => patterns_sound original p hp _ (hW x))).2.2
  have hguard : ProjectedQueryRule T (projectedBoard code out inc V) := by
    have he : projectedBoard code out inc V = ProjectedQueryBoard.ofBoard (board original W) := by
      unfold projectedBoard ProjectedQueryBoard.ofBoard
      congr 1 <;> funext <;> simp [V,board,hOut,hInc]
    rw [he]
    exact horiginal.project
  refine ⟨V,?_,?_⟩
  · intro t i x hx
    obtain ⟨r,rfl⟩ := roleEquiv.surjective i
    rcases r with p | q | j
    · apply (seed_p code t V p x).mpr
      have he := (seed_p original t W p x).mp (hseed t (atP p) x hx)
      simpa [V,lineValue,system] using he
    · apply (seed_q code t V q x).mpr
      have he := (seed_q original t W q x).mp (hseed t (atQ q) x hx)
      simpa [V,lineValue,system] using he
    · change LetterSeedSet (system code) t (atC j)
        (V (atC j) (lineValue (system code) (atC j) x))
      fin_cases j <;> trivial
  · intro x p hp hm
    simp only [projectedPatterns,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_filter,
      Finset.mem_univ,true_and] at hp
    rcases hp with (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)|⟨i,hi,rfl⟩
    · have he := (testP_matches code k (b x)).mp hm
      rw [hP x] at he
      exact patterns_sound original _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨k,hk,rfl⟩))) _ (hW x)
        ((testP_matches original k (a x)).mpr he)
    · have he := (testQ_matches code k (b x)).mp hm
      rw [hQ x] at he
      exact patterns_sound original _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨k,hk,rfl⟩))) _ (hW x)
        ((testQ_matches original k (a x)).mpr he)
    · obtain ⟨hp,hq,ho,hi'⟩ := (query_matches code i (b x)).mp hm
      have he := hguard i.1 i.2.1 i.2.2.1 x.1 x.2
        (by simpa [b,wordP_on_line,projectedBoard] using hp)
        (by simpa [b,wordQ_on_line,projectedBoard] using hq)
      apply hi
      simp only [← ho,← hi',b,tileIndex_on_line]
      simpa [projectedBoard,Sudoku.PairBoard.position,mul_comm,add_comm] using he

end Projection

end
end TranslationTiling.FiniteCompiler.GuardedCompiler
