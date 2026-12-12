import TranslationTiling.FiniteCompiler.ActivationOffsets
import TranslationTiling.FiniteCompiler.SharedSeedInverse

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.VerticalSeed

open SharedSeed
noncomputable section
set_option maxHeartbeats 2000000

def a (t : Fin 2) := if t=0 then 2 else 3
def b (t : Fin 2) := if t=0 then 439 else 383
def low (t : Fin 2) := if t=0 then 467 else 431
def other (t : Fin 2) := if t=0 then 3 else 2

instance (t : Fin 2) : NeZero (a t) := ⟨by fin_cases t <;> decide⟩
instance (t : Fin 2) : NeZero (b t) := ⟨by fin_cases t <;> decide⟩
instance (t : Fin 2) : NeZero (low t) := ⟨by fin_cases t <;> decide⟩
instance (t : Fin 2) : NeZero (other t) := ⟨by fin_cases t <;> decide⟩

abbrev Δ (t : Fin 2) := ShiftIndex (a t) (b t)
abbrev Input (t : Fin 2) := ZMod (low t) × Δ t
abbrev Index (t : Fin 2) := Input t × ZMod 35
abbrev Pair (t : Fin 2) := ZMod (a t) × ZMod (b t)
abbrev Modulus (t : Fin 2) := (low t * a t * b t) * other t

def shifts (t : Fin 2) : BlockShiftData (Δ t) (a t) (b t) :=
  BlockShiftData.ofMultiplicity (by fin_cases t <;> decide) (by fin_cases t <;> decide)

private def crt (t : Fin 2) : ZMod (Modulus t) ≃+*
    (((ZMod (low t) × ZMod (a t)) × ZMod (b t)) × ZMod (other t)) :=
  (ZMod.chineseRemainder (by fin_cases t <;> decide)).trans
    (RingEquiv.prodCongr
      ((ZMod.chineseRemainder (by fin_cases t <;> decide)).trans
        (RingEquiv.prodCongr (ZMod.chineseRemainder (by fin_cases t <;> decide)) (RingEquiv.refl _)))
      (RingEquiv.refl _))

private def residue (t : Fin 2) (j : Input t) : ZMod (Modulus t) :=
  (crt t).symm (((j.1,(shifts t).rhoA j.2),(shifts t).rhoB j.2),0)

def first (t : Fin 2) : Input t → ℤ :=
  separatedResidueLift (Modulus t) (residue t) (fun j => (Fintype.equivFin (Input t) j).val)

def offset (t : Fin 2) (j : Index t) : Plane := (first t j.1,j.2.val)

theorem offset_injective (t : Fin 2) : Function.Injective (offset t) := by
  intro u v h
  refine Prod.ext ?_ ?_
  · exact separatedResidueLift_injective _ _ _ (Fin.val_injective.comp (Fintype.equivFin _).injective)
      (congrArg Prod.fst h)
  · apply ZMod.val_injective
    exact Int.ofNat.inj (congrArg Prod.snd h)

theorem first_residues (t : Fin 2) (j : Input t) :
    ((((first t j : ZMod (low t)),(first t j : ZMod (a t))), (first t j : ZMod (b t))),
      (first t j : ZMod (other t))) = (((j.1,(shifts t).rhoA j.2),(shifts t).rhoB j.2),0) := by
  have h := congrArg (crt t) (separatedResidueLift_cast (Modulus t) (residue t)
    (fun j => (Fintype.equivFin (Input t) j).val) j)
  rw [residue,RingEquiv.apply_symm_apply] at h
  rw [map_intCast] at h
  exact h

theorem offset_bounds (t : Fin 2) (j : Index t) :
    (offset t j).1.natAbs ≤ 2^53 ∧ (offset t j).2.natAbs < 35 := by
  constructor
  · have hcard : Fintype.card (Input t) = low t*(a t*b t) := by
      rw [Fintype.card_prod,ZMod.card,card_shiftIndex (by fin_cases t <;> decide)
        (by fin_cases t <;> decide)]
    have hc := (Fintype.equivFin (Input t) j.1).isLt.trans_eq hcard
    have hm := ZMod.val_lt (residue t j.1)
    change ((↑(residue t j.1).val + (Modulus t : ℤ) *
      ↑(Fintype.equivFin (Input t) j.1).val) : ℤ).natAbs ≤ _
    rw [← Int.natCast_mul,← Int.natCast_add,Int.natAbs_natCast]
    fin_cases t <;> norm_num [Modulus,a,b,low,other] at hm hc ⊢ <;> omega
  · simpa only [offset,Int.natAbs_natCast] using ZMod.val_lt j.2

abbrev Labels := LabelledResidue 5 1

/-- Reserve three lower-half heights, two upper-half heights, and five free orbits of six. -/
def height : Labels → ZMod 35
  | .inl y => ([1,2,16] : List (ZMod 35)).getD y.val 0
  | .inr (.inl (_,y)) => ([4,13] : List (ZMod 35)).getD y.val 0
  | .inr (.inr (c,y,z)) =>
    ([0,3,5,6,7,8,9,10,11,12,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34] :
      List (ZMod 35)).getD (6*c.val+3*y.val+z.val) 0

def labels : ZMod 35 ≃ Labels :=
  (Equiv.ofBijective height ⟨by decide +kernel, by decide +kernel⟩).symm

@[simp] theorem labels_height (s : Labels) : labels (height s) = s :=
  labels.apply_symm_apply _

def active (t : Fin 2) (y : ZMod 35) : Prop :=
  if t=0 then ActiveOne (labels y) else ActiveTwo (labels y)

def common (x : Plane) : ZMod 35 :=
  sharedOutput labels (Equiv.refl _) x.1 (x.2 : ZMod 35)

private def firstBlocks := LabeledBlocks.digit 2 439 467 14 1 (by decide)
private def secondBlocks := LabeledBlocks.digit 3 383 431 16 1 (by decide)

def useful : (t : Fin 2) → ZMod 35 → ZMod (low t) → Pair t
  | 0,y,u => usefulOne firstBlocks u (labels y)
  | 1,y,u => usefulTwo secondBlocks u (labels y)

def high : (t : Fin 2) → Plane → ZMod (low t) → ZMod (low t)
  | 0,x,u => highOne firstBlocks x.1 u (labels x.2)
  | 1,x,u => highTwo secondBlocks x.1 u (labels x.2)

theorem useful_active (t : Fin 2) (y : ZMod 35) :
    (∃ u v, useful t y u ≠ useful t y v) ↔ active t y := by
  letI : Fact (1 < 439) := ⟨by decide⟩
  letI : Fact (1 < 383) := ⟨by decide⟩
  fin_cases t <;> cases h : labels y with
  | inl z =>
    simp [active,useful,h,ActiveOne,ActiveTwo,usefulOne,usefulTwo] <;> first | exact firstBlocks.C_nonconstant | rfl
  | inr s =>
    rcases s with v|v <;>
      simp [active,useful,h,ActiveOne,ActiveTwo,usefulOne,usefulTwo] <;> first | exact secondBlocks.C_nonconstant | rfl

theorem forward_bijective (t : Fin 2) (x : Plane) (k : ZMod (low t)) :
    Function.Bijective (fun j : Index t =>
      let y := x-offset t j
      ((useful t y.2 (k-j.1.1) + (shifts t).e j.1.2, high t y (k-j.1.1)), common y)) := by
  have hA (j : Index t) := congrArg (fun v => v.1.1.2) (first_residues t j.1)
  have hB (j : Index t) := congrArg (fun v => v.1.2) (first_residues t j.1)
  have ho (j : Index t) := congrArg Prod.snd (first_residues t j.1)
  fin_cases t
  · change ZMod (low 0) at k
    have h := oneForward_bijective firstBlocks (shifts 0) labels (Equiv.refl _)
      (fun j => first 0 j.1) hA hB ho x.1 (x.2 : ZMod 35) k
    rw [show oneForward firstBlocks (shifts 0) labels (Equiv.refl _) (fun j => first 0 j.1)
        x.1 (x.2 : ZMod 35) k = (fun j : Index 0 =>
          let y := x-offset 0 j
          ((useful 0 y.2 (k-j.1.1)+(shifts 0).e j.1.2,high 0 y (k-j.1.1)),common y)) from by
      funext j
      simp [oneForward,offset,useful,high,common,Prod.sub_def] <;> rfl] at h
    exact h
  · change ZMod (low 1) at k
    have h := twoForward_bijective secondBlocks (shifts 1) labels (Equiv.refl _)
      (fun j => first 1 j.1) hA hB ho x.1 (x.2 : ZMod 35) k
    rw [show twoForward secondBlocks (shifts 1) labels (Equiv.refl _) (fun j => first 1 j.1)
        x.1 (x.2 : ZMod 35) k = (fun j : Index 1 =>
          let y := x-offset 1 j
          ((useful 1 y.2 (k-j.1.1)+(shifts 1).e j.1.2,high 1 y (k-j.1.1)),common y)) from by
      funext j
      simp [twoForward,offset,useful,high,common,Prod.sub_def] <;> rfl] at h
    exact h

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.VerticalSeed
