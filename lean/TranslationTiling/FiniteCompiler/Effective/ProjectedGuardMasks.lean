import TranslationTiling.FiniteCompiler.Effective.PackedPatternCorrect
import TranslationTiling.FiniteCompiler.ProjectedGuardedSystem

namespace TranslationTiling.FiniteCompiler.Packed

open PairSmall GuardedCompiler
open Sudoku.PairBoard (ColorPair ProjectedMatch outgoing incoming)
open Compiler.Effective
open scoped Classical

local instance projectedMasksFrame : SeedFrame := compactSeedFrame
local instance projectedMasksPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance projectedMasksPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

def pairAt (pairs : List ColorPair) (i : ℕ) : ColorPair :=
  pairs.getD i (pairs.getD 0 (0,0))

def projectedFails (T : LeanWang.TileSet) (out inc : List ColorPair) (j a b : ℕ) : Bool :=
  let p := pairAt out a
  let q := pairAt inc b
  if j = 0 then decide ((p,q) ∉ T.map (fun t => (outgoing t,incoming t)))
  else if j = 1 then decide (p.1 ≠ q.1) else decide (p.2 ≠ q.2)

theorem projectedFails_iff (T : LeanWang.TileSet) (out inc : List ColorPair)
    (j : Fin 3) (a b : ℕ) :
    projectedFails T out inc j.val a b = true ↔
      ¬ ProjectedMatch T j (pairAt out a) (pairAt inc b) := by
  fin_cases j <;> simp [projectedFails,ProjectedMatch,Prod.ext_iff]

noncomputable def rawProjectedQueries (T : LeanWang.TileSet) (out inc : List ColorPair) (D : ℕ) : List RawMask :=
  guardTemplates.flatMap fun (j,s) =>
    (List.range D).flatMap fun a =>
      ((List.range D).filter (projectedFails T out inc j a)).map fun b => s ++ [some a,some b]

private theorem pairAt_primrec :
    Primrec (fun z : List ColorPair × ℕ => pairAt z.1 z.2) := by
  unfold pairAt
  simp only [List.getD_eq_getElem?_getD]
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.const 0))
      (Primrec.const (0,0)))

private abbrev TestArgs := LeanWang.TileSet × List ColorPair × List ColorPair × ℕ × ℕ × ℕ

private theorem projectedFails_primrec :
    Primrec (fun z : TestArgs => projectedFails z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  let p (z : TestArgs) := pairAt z.2.1 z.2.2.2.2.1
  let q (z : TestArgs) := pairAt z.2.2.1 z.2.2.2.2.2
  have hp : Primrec p := pairAt_primrec.comp (show Primrec (fun z : TestArgs =>
    (z.2.1,z.2.2.2.2.1)) by fun_prop)
  have hq : Primrec q := pairAt_primrec.comp (show Primrec (fun z : TestArgs =>
    (z.2.2.1,z.2.2.2.2.2)) by fun_prop)
  have hjoin : Primrec (fun z : TestArgs => z.1.map (fun t => (outgoing t,incoming t))) := by
    unfold outgoing incoming
    fun_prop
  change Primrec (fun z : TestArgs => if z.2.2.2.1=0 then
    decide ((p z,q z) ∉ z.1.map (fun t => (outgoing t,incoming t)))
    else if z.2.2.2.1=1 then decide ((p z).1≠(q z).1) else decide ((p z).2≠(q z).2))
  fun_prop

abbrev ProjectedQueryArgs := LeanWang.TileSet × List ColorPair × List ColorPair × ℕ
private abbrev ProjectedQueryIndex := (ProjectedQueryArgs × (ℕ × RawMask)) × ℕ

theorem rawProjectedQueries_primrec :
    Primrec (fun z : ProjectedQueryArgs => rawProjectedQueries z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold rawProjectedQueries
  apply flatMapList (Primrec.const guardTemplates)
  apply flatMapList (show Primrec (fun z : ProjectedQueryArgs × (ℕ × RawMask) =>
    List.range z.1.2.2.2) by fun_prop)
  have hf : Primrec (fun z : ProjectedQueryIndex × ℕ => projectedFails z.1.1.1.1 z.1.1.1.2.1
      z.1.1.1.2.2.1 z.1.1.2.1 z.1.2 z.2) :=
    projectedFails_primrec.comp (show Primrec (fun z : ProjectedQueryIndex × ℕ =>
      (z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.2.2.1,z.1.1.2.1,z.1.2,z.2)) by fun_prop)
  apply mapList
  · refine (filterList (p:=fun z : ProjectedQueryIndex => fun b =>
      projectedFails z.1.1.1 z.1.1.2.1 z.1.1.2.2.1 z.1.2.1 z.2 b = true)
      (show Primrec (fun z : ProjectedQueryIndex => List.range z.1.1.2.2.2) by fun_prop)
      (equalValues hf (Primrec.const true))).of_eq ?_
    intro z
    simp
  · show Primrec (fun z : ProjectedQueryIndex × ℕ => z.1.1.2.2 ++ [some z.1.2,some z.2])
    fun_prop

noncomputable section
variable {U : LeanWang.TileSet} {D : ℕ} (C : Code U D)
local instance projectedMasksAlphabet : AlphabetFamily (system C) := alphabet C

theorem rawProjectedMask_membership (T : LeanWang.TileSet) (out inc : List ColorPair) (m : RawMask) :
    m ∈ arithmeticMasks ++ rawProjectedQueries T out inc D ↔
      ∃ p ∈ projectedPatterns C T (fun j => pairAt out j.val) (fun j => pairAt inc j.val),
        testMask C p = m := by
  simp only [rawProjectedQueries,arithmeticMasks,guardTemplates,projectedPatterns,List.mem_append,
    List.mem_map,List.mem_flatMap,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,
    List.mem_filter,List.mem_range]
  constructor
  · rintro ((⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)|⟨_,⟨z,rfl⟩,a,ha,b,⟨hb,h⟩,rfl⟩)
    · exact ⟨_,Or.inl (Or.inl ⟨j,hj,rfl⟩),mask_of_pattern C _ _ _⟩
    · exact ⟨_,Or.inl (Or.inr ⟨j,hj,rfl⟩),mask_of_pattern C _ _ _⟩
    · exact ⟨_,Or.inr ⟨(z.1,z.2.1,z.2.2,⟨a,ha⟩,⟨b,hb⟩),
        (projectedFails_iff T out inc z.1 a b).mp h,rfl⟩,mask_of_query C ⟨a,ha⟩ ⟨b,hb⟩ z⟩
  · rintro ⟨p, (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)|⟨⟨j,u,v,a,b⟩,h,rfl⟩,rfl⟩
    · exact Or.inl (Or.inl ⟨j,hj,(mask_of_pattern C (digits 5 j) (fun _ => none) (fun _ => none)).symm⟩)
    · exact Or.inl (Or.inr ⟨j,hj,(mask_of_pattern C (fun _ => none) (digits 7 j) (fun _ => none)).symm⟩)
    · let z : QueryPhase := (j,u,v)
      exact Or.inr ⟨_,⟨z,rfl⟩,a.val,a.isLt,b.val,⟨b.isLt,(projectedFails_iff T out inc j _ _).mpr h⟩,
        (mask_of_query C a b z).symm⟩

end
end TranslationTiling.FiniteCompiler.Packed
