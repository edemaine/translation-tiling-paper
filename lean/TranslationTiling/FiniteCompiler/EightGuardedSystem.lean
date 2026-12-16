import TranslationTiling.SudokuArithmetic.EightPartialWordCertificate5
import TranslationTiling.SudokuArithmetic.EightPartialWordCertificate7
import TranslationTiling.FiniteCompiler.EightGuardedPatterns

namespace TranslationTiling.FiniteCompiler.EightSmall
open PairSmall (Code pEquiv qEquiv)
open Sudoku.PairBoard (QueryMatch)
open Sudoku.EightArithmetic (Guard ProjectedQueryRule ProjectedQueryBoard fullColumn)
open Sudoku.EightPartialWord (codes5 codes7 cover5 cover7)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

local instance : SeedFrame := compactSeedFrame
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

variable {T : LeanWang.TileSet} {d : ℕ} (code : Code T d)
local instance : AlphabetFamily (system code) := family code

/-- For a prefix encoding, exclude each unused word on each Wang slope.
Splitting by the four values of one arithmetic letter keeps the support nonempty. -/
def used : ℕ :=
  if ∀ t, (code.encode t).val < T.length then T.length else d

def padLetter (u : Units5) : PVec := fun i => if i=0 then some u else none

def padPattern (g : Fin 2) (u : Units5) (a : Fin d) :=
  pattern code (padLetter u) (fun _ => none) (fun i => if i=g then some a else none)

def queryUsed (i : QueryIndex d) :=
  i.2.2.2.1.val < used code ∧ i.2.2.2.2.val < used code ∧ badQuery code i

def patterns : List (PartialTest (system code)) :=
  (codes5.map (testP code) ++ codes7.map (testQ code)) ++
    (((Finset.univ : Finset (QueryIndex d)).filter (queryUsed code)).toList.map (queryPattern code) ++
     ((Finset.univ : Finset (Fin 2 × Units5 × Fin d)).filter (fun z => used code ≤ z.2.2.val)).toList.map
       (fun z => padPattern code z.1 z.2.1 z.2.2))

private theorem codes5_nonempty :
    codes5.all (fun m => !(Sudoku.EightPartialWord.decode 5 m).isEmpty)=true := by decide +kernel
private theorem codes7_nonempty :
    codes7.all (fun m => !(Sudoku.EightPartialWord.decode 7 m).isEmpty)=true := by decide +kernel

private theorem decode_nonempty {r : ℕ} {L : List ℕ}
    (h : L.all (fun m => !(Sudoku.EightPartialWord.decode r m).isEmpty)=true)
    {m : ℕ} (hm : m∈L) : Sudoku.EightPartialWord.decode r m≠[] := by
  have he := List.all_eq_true.mp h m hm
  intro h0
  simp [h0] at he

/-- Every forbidden pattern contains an arithmetic letter. Thus the
Wang part of the pattern may be omitted when the Wang alphabet is a singleton. -/
theorem patterns_has_arithmetic (p : PartialTest (system code)) (hp : p ∈ patterns code) :
    ∃ i : Column (system code), i.val < 14 ∧ i ∈ p.columns := by
  simp only [patterns,List.mem_append,List.mem_map] at hp
  rcases hp with (⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩) | (⟨i,_,rfl⟩ | ⟨z,_,rfl⟩)
  · exact pattern_has_arithmetic code _ _ _ (Or.inl (digits_nonempty 5 m
      (decode_nonempty codes5_nonempty hm)))
  · exact pattern_has_arithmetic code _ _ _ (Or.inr (digits_nonempty 7 m
      (decode_nonempty codes7_nonempty hm)))
  · exact query_has_arithmetic code i
  · exact pattern_has_arithmetic code _ _ _ (Or.inl ⟨0,rfl⟩)

/-- A mixed mask can read both arithmetic boards, with distinct
physical slopes for every pair of columns it reads across the two boards. -/
theorem patterns_disjoint (p : PartialTest (system code)) (hp : p ∈ patterns code)
    (u v : Fin 7) (hu : atP u ∈ p.columns) (hv : atQ v ∈ p.columns) :
    Sudoku.EightArithmetic.position 5 u ≠ Sudoku.EightArithmetic.position 7 v := by
  simp only [patterns,List.mem_append,List.mem_map] at hp
  rcases hp with (⟨a,_,rfl⟩ | ⟨b,_,rfl⟩) | (⟨j,_,rfl⟩ | ⟨z,_,rfl⟩)
  · exact False.elim (by simpa using q_present code _ _ _ v hv)
  · exact False.elim (by simpa using p_present code _ _ _ u hu)
  · exact Sudoku.EightArithmetic.mixed_query_disjoint j.1 u v
      (queryLabels_queried 5 j.1 j.2.1 u (p_present code _ _ _ u hu))
      (queryLabels_queried 7 j.1 j.2.2.1 v (q_present code _ _ _ v hv))

  · exact False.elim (by simpa using q_present code _ _ _ v hv)

private theorem readWord (w : Word (system code)) (v : Sudoku.Column → Sudoku.Symbol T)
    (he : ∀ n, w n=encodeWord code v n) :
    (∀ i, wordP code w i=(v (fullColumn 5 i)).1) ∧
    (∀ i, wordQ code w i=(v (fullColumn 7 i)).2.1) ∧
    (∀ i, code.decode (wordC code w i)=(v (fullWangColumn i)).2.2) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact readP_encoded code (fun n _ => w n) v i 0 (he _)
  · intro i
    exact readQ_encoded code (fun n _ => w n) v i 0 (he _)
  · intro i
    exact readC_encoded code (fun n _ => w n) v i 0 (he _)

private theorem arithmetic_P (w : Word (system code)) (hw : Allowed (system code) w) :
    Sudoku.EightPartialWord.IsArithmetic 5 (wordP code w) := by
  obtain ⟨v,⟨a,b,hp,hq,σ,ht⟩,he⟩ := hw
  refine ⟨a,b,hp,fun i u hu hb => ?_⟩
  rw [(readWord code w v he).1 i]
  exact (ht.2 (fullColumn 5 i)).1 u hu hb

private theorem arithmetic_Q (w : Word (system code)) (hw : Allowed (system code) w) :
    Sudoku.EightPartialWord.IsArithmetic 7 (wordQ code w) := by
  obtain ⟨v,⟨a,b,hp,hq,σ,ht⟩,he⟩ := hw
  refine ⟨a,b,hq,fun i u hu hb => ?_⟩
  rw [(readWord code w v he).2.1 i]
  exact (ht.2 (fullColumn 7 i)).2.1 u hu hb

private theorem guard_of_allowed (w : Word (system code)) (hw : Allowed (system code) w) :
    ∀ i : QueryIndex d, Guard 5 i.1 i.2.1 (wordP code w) →
      Guard 7 i.1 i.2.2.1 (wordQ code w) →
      QueryMatch i.1 (code.decode (wordC code w 0)) (code.decode (wordC code w 1)) := by
  intro i hp hq
  obtain ⟨v,hv,he⟩ := hw
  obtain ⟨hP,hQ,hC⟩ := readWord code w v he
  simp only [show wordP code w = _ from funext hP] at hp
  simp only [show wordQ code w = _ from funext hQ] at hq
  rw [hC,hC]
  exact Sudoku.EightArithmetic.allowed_query hv i.1 i.2.1 i.2.2.1 hp hq

theorem patterns_sound (p : PartialTest (system code)) (hp : p∈patterns code)
    (w : Word (system code)) (hw : Allowed (system code) w) : ¬ p.Matches w := by
  intro h
  simp only [patterns,List.mem_append,List.mem_map,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and] at hp
  rcases hp with (⟨m,hm,rfl⟩|⟨m,hm,rfl⟩)|(⟨i,hi,rfl⟩|⟨⟨g,u,a⟩,ha,rfl⟩)
  · exact Sudoku.EightPartialWord.avoids_of_safe (by decide) Sudoku.EightPartialWord.cover5_safe _
      (arithmetic_P code w hw) _ (List.mem_map.mpr ⟨m,hm,rfl⟩) ((testP_matches code m w).mp h)
  · exact Sudoku.EightPartialWord.avoids_of_safe (by decide) Sudoku.EightPartialWord.cover7_safe _
      (arithmetic_Q code w hw) _ (List.mem_map.mpr ⟨m,hm,rfl⟩) ((testQ_matches code m w).mp h)
  · obtain ⟨ha,hb,hc,hd⟩ := (query_matches code i w).mp h
    exact hi.2.2 (by simpa only [hc,hd] using guard_of_allowed code w hw i ha hb)
  · obtain ⟨v,_,he⟩ := hw
    have hh := ((matches_pattern code _ _ _ w).mp h).2.2 g a (by simp)
    have hw' : wordC code w g = code.encode (v (fullWangColumn g)).2.2 := by
      apply Fin.ext
      simpa [encodeWord,atC,wordC] using congrArg Fin.val (he (atC g))
    rw [← hh,hw'] at ha
    unfold used at ha
    split at ha
    · rename_i hbound
      exact (hbound _).not_ge ha
    · exact (Fin.isLt _).not_ge ha

theorem wordP_on_line (W : WordArray (system code)) (x : Plane) :
    wordP code (fun n => W n (lineValue (system code) n x)) =
      (fun i => (projectedBoard code W).p i (x.1*Sudoku.EightArithmetic.position 5 i+x.2)) := by
  funext i
  simp [wordP,projectedBoard,readP,lineValue,system,slope,atP,mul_comm,add_comm]

theorem wordQ_on_line (W : WordArray (system code)) (x : Plane) :
    wordQ code (fun n => W n (lineValue (system code) n x)) =
      (fun i => (projectedBoard code W).q i (x.1*Sudoku.EightArithmetic.position 7 i+x.2)) := by
  funext i
  simp [wordQ,projectedBoard,readQ,lineValue,system,slope,atQ,mul_comm,add_comm]

theorem arithmetic_of_avoids (W : WordArray (system code))
    (h : ∀ x p, p ∈ codes5.map (testP code) ++ codes7.map (testQ code) →
      p.columns.Nonempty → ¬p.Matches (fun n => W n (lineValue (system code) n x))) :
    Sudoku.EightArithmetic.ArithmeticLineRule 5 (projectedBoard code W).p ∧
    Sudoku.EightArithmetic.ArithmeticLineRule 7 (projectedBoard code W).q := by
  refine ⟨?_,?_⟩
  · intro a b
    let w : Word (system code) := fun n => W n (lineValue (system code) n (a,b))
    have hav : ∀ p∈cover5, ¬ Sudoku.EightPartialWord.Matches
        (Sudoku.EightPartialWord.values 5 (wordP code w)) p := by
      intro p hp' hm
      obtain ⟨m,hm',rfl⟩ := List.mem_map.mp hp'
      exact h (a,b) _ (List.mem_append_left _ (List.mem_map.mpr ⟨m,hm',rfl⟩))
        (pattern_nonempty code _ _ _ (Or.inl (digits_nonempty 5 m (decode_nonempty codes5_nonempty hm'))))
        ((testP_matches code m w).mpr hm)
    simpa only [w,wordP_on_line,Sudoku.EightPartialWord.IsArithmetic,Sudoku.EightArithmetic.position] using Sudoku.EightPartialWord.arithmetic_of_covers (by decide)
      Sudoku.EightPartialWord.eightPartial5.unsat (wordP code w) hav
  · intro a b
    let w : Word (system code) := fun n => W n (lineValue (system code) n (a,b))
    have hav : ∀ p∈cover7, ¬ Sudoku.EightPartialWord.Matches
        (Sudoku.EightPartialWord.values 7 (wordQ code w)) p := by
      intro p hp' hm
      obtain ⟨m,hm',rfl⟩ := List.mem_map.mp hp'
      exact h (a,b) _ (List.mem_append_right _ (List.mem_map.mpr ⟨m,hm',rfl⟩))
        (pattern_nonempty code _ _ _ (Or.inr (Or.inl (digits_nonempty 7 m (decode_nonempty codes7_nonempty hm')))))
        ((testQ_matches code m w).mpr hm)
    simpa only [w,wordQ_on_line,Sudoku.EightPartialWord.IsArithmetic,Sudoku.EightArithmetic.position] using Sudoku.EightPartialWord.arithmetic_of_covers (by decide)
      Sudoku.EightPartialWord.eightPartial7.unsat (wordQ code w) hav

theorem patterns_complete (W : WordArray (system code))
    (h : ∀ x p, p∈patterns code → p.columns.Nonempty →
      ¬p.Matches (fun n => W n (lineValue (system code) n x))) :
    Sudoku.EightArithmetic.ArithmeticLineRule 5 (projectedBoard code W).p ∧
    Sudoku.EightArithmetic.ArithmeticLineRule 7 (projectedBoard code W).q ∧ ProjectedQueryRule T (projectedBoard code W) := by
  obtain ⟨hp,hq⟩ := arithmetic_of_avoids code W
    (fun x p hp => h x p (List.mem_append_left _ hp))
  refine ⟨hp,hq,?_⟩
  intro j c c' a b hp' hq'
  let w : Word (system code) := fun n => W n (lineValue (system code) n (a,b))
  let i : QueryIndex d := (j,c,c',wordC code w 0,wordC code w 1)
  by_contra hn
  have hi : badQuery code i := by
    intro hm
    apply hn
    have hh := hm.project
    simpa [i,w,wordC,projectedBoard,readC,lineValue,system,slope,atC,wangPosition,
      mul_comm,add_comm] using hh
  have hlt (g : Fin 2) : (wordC code w g).val < used code := by
    by_contra! hg
    let u := wordP code w 0
    let z := (g,u,wordC code w g)
    have hm : padPattern code g u (wordC code w g) ∈ patterns code :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨z,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩),rfl⟩))
    obtain ⟨i,_,hi⟩ := patterns_has_arithmetic code _ hm
    apply h (a,b) _ hm ⟨i,hi⟩
    apply (matches_pattern code _ _ _ w).mpr
    simp [Satisfies,padLetter,u]
  have hmem : queryPattern code i∈patterns code := List.mem_append.mpr (Or.inr
    (List.mem_append_left _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hlt 0,hlt 1,hi⟩),rfl⟩)))
  exact h (a,b) _ hmem (query_nonempty code i)
    ((query_matches code i w).mpr ⟨by simpa [i,w,wordP_on_line] using hp',by simpa [i,w,wordQ_on_line] using hq',rfl,rfl⟩)


end
end TranslationTiling.FiniteCompiler.EightSmall
