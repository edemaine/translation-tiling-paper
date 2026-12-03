import TranslationTiling.Rails.RectangularStrips

namespace TranslationTiling.Rails.RectangularStrips

open Compiler.Effective
open scoped Classical
local notation "point" => MSS.Rectangular.point

noncomputable section

private theorem interval_primrec :
    Primrec (fun a : ℤ × ℤ => interval a.1 a.2) := by
  unfold interval
  have hlen : Primrec (fun a : ℤ × ℤ => (a.2+1-a.1).toNat) := by fun_prop
  apply mapList (Primrec.list_range.comp hlen)
  fun_prop

private theorem rect_primrec :
    Primrec (fun z : ℤ × ℤ × ℤ × ℤ => rect z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold rect
  have hx : Primrec (fun z : ℤ × ℤ × ℤ × ℤ => interval z.1 z.2.1) :=
    interval_primrec.comp (show Primrec (fun z : ℤ × ℤ × ℤ × ℤ => (z.1,z.2.1)) by fun_prop)
  apply flatMapList hx
  have hy : Primrec (fun z : (ℤ × ℤ × ℤ × ℤ) × ℤ => interval z.1.2.2.1 z.1.2.2.2) :=
    interval_primrec.comp (show Primrec (fun z : (ℤ × ℤ × ℤ × ℤ) × ℤ => (z.1.2.2.1,z.1.2.2.2)) by fun_prop)
  apply mapList hy
  apply piValue
  intro i
  fin_cases i
  · change Primrec (fun z : ((ℤ × ℤ × ℤ × ℤ) × ℤ) × ℤ => z.1.2)
    fun_prop
  · change Primrec (fun z : ((ℤ × ℤ × ℤ × ℤ) × ℤ) × ℤ => z.2)
    fun_prop
  · exact Primrec.const 0

private theorem patch_primrec : Primrec (fun z : ℕ × ℤ => patch z.1 z.2) := by
  have h : Primrec (fun z : ℕ × ℤ => (24*z.2-1,24*z.2+1,
      advance z.1*z.2-halfWidth z.1,advance z.1*z.2+halfWidth z.1)) := by
    unfold advance halfWidth
    fun_prop
  exact rect_primrec.comp h

private theorem step_primrec : Primrec (fun z : ℕ × ℤ => step z.1 z.2) := by
  have h₁ : Primrec (fun z : ℕ × ℤ =>
      (24*z.2,24*(z.2+1),advance z.1*z.2,advance z.1*z.2)) := by
    unfold advance
    fun_prop
  have h₂ : Primrec (fun z : ℕ × ℤ =>
      (24*(z.2+1),24*(z.2+1),min (advance z.1*z.2) (advance z.1*(z.2+1)),
        max (advance z.1*z.2) (advance z.1*(z.2+1)))) := by
    simp only [min_def,max_def,advance]
    fun_prop
  exact Primrec.list_append.comp (rect_primrec.comp h₁) (rect_primrec.comp h₂)

attribute [local irreducible] patch step rect

private theorem shiftIndex_primrec : Primrec (fun z : (ℕ × ℕ) × ℕ => (z.1.1,(z.2:ℤ)-z.1.2)) := by
  fun_prop

private theorem slopeRange_primrec (c : ℕ) :
    Primrec (fun z : ℕ × ℕ => List.range (2*z.2+c)) := by fun_prop

private theorem stripePatches_primrec :
    Primrec (fun z : ℕ × ℕ => (List.range (2*z.2+1)).flatMap
      fun i : ℕ => patch z.1 ((i:ℤ)-z.2)) := by
  apply flatMapList (slopeRange_primrec 1)
  exact patch_primrec.comp shiftIndex_primrec

private theorem stripeSteps_primrec :
    Primrec (fun z : ℕ × ℕ => (List.range (2*z.2)).flatMap
      fun i : ℕ => step z.1 ((i:ℤ)-z.2)) := by
  have h : Primrec (fun z : ℕ × ℕ => List.range (2*z.2)) := by fun_prop
  apply flatMapList h
  exact step_primrec.comp shiftIndex_primrec

private theorem stripe_primrec :
    Primrec (fun z : ℕ × ℕ =>
      ((List.range (2*z.2+1)).flatMap fun i : ℕ => patch z.1 ((i:ℤ)-z.2)) ++
        ((List.range (2*z.2)).flatMap fun i : ℕ => step z.1 ((i:ℤ)-z.2))) :=
  Primrec.list_append.comp stripePatches_primrec stripeSteps_primrec

private theorem raw_primrec : Primrec (fun H : List ℕ => raw (fun s => H.getD s 0)) := by
  have hinput : Primrec (fun z : List ℕ × ℕ => (z.2,z.1.getD z.2 0)) :=
    Primrec.snd.pair (getList 0 Primrec.fst Primrec.snd)
  unfold raw
  apply Primrec.list_append.comp (Primrec.const (rect (-15) 15 (-6) 6))
  have hs : Primrec (fun _ : List ℕ => List.range 17) := Primrec.const _
  apply flatMapList hs
  exact stripe_primrec.comp hinput

theorem slots_primrec : Primrec (fun H : List ℕ => slots (fun s => H.getD s 0)) := by
  unfold slots
  exact Primrec.list_cons.comp (Primrec.const 0) (filterList (dedup_primrec.comp raw_primrec) (by fun_prop))

end

end TranslationTiling.Rails.RectangularStrips
