import TranslationTiling.FiniteCompiler.ActivationOffsets
import TranslationTiling.FiniteCompiler.Effective.CommonSeedInverse

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed

open SharedSeed
noncomputable section
set_option maxHeartbeats 2000000

abbrev a (t : Fin 2) := if t=0 then 2 else 3
abbrev b (t : Fin 2) := if t=0 then 41 else 47
abbrev low (_ : Fin 2) := 53
def other (t : Fin 2) := if t=0 then 3*47 else 2*41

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

private def firstBlocks := LabeledBlocks.digit 2 41 53 6 1 (by decide)
private def secondBlocks := LabeledBlocks.digit 3 47 53 2 1 (by decide)

def useful : (t : Fin 2) → ZMod 35 → ZMod (low t) → Pair t
  | 0,y,u => usefulOne firstBlocks u (labels y)
  | 1,y,u => usefulTwo secondBlocks u (labels y)

def high (_ : Fin 2) (x : Plane) (u : ZMod 53) : ZMod 53 :=
  commonHigh firstBlocks secondBlocks x.1 u (labels x.2)

theorem useful_active (t : Fin 2) (y : ZMod 35) :
    (∃ u v, useful t y u ≠ useful t y v) ↔ active t y := by
  letI : Fact (1 < 41) := ⟨by decide⟩
  letI : Fact (1 < 47) := ⟨by decide⟩
  fin_cases t <;> cases h : labels y with
  | inl z =>
    simp [active,useful,h,ActiveOne,ActiveTwo,usefulOne,usefulTwo] <;> first | exact firstBlocks.C_nonconstant | rfl
  | inr s =>
    rcases s with v|v <;>
      simp [active,useful,h,ActiveOne,ActiveTwo,usefulOne,usefulTwo] <;> first | exact secondBlocks.C_nonconstant | rfl

private theorem map_zero_of_dvd {m n : ℕ} (h : m ∣ n) {z : ℤ}
    (hz : (z : ZMod n) = 0) : (z : ZMod m) = 0 := by
  have he := congrArg (ZMod.castHom h (ZMod m)) hz
  simpa only [map_intCast,map_zero] using he

theorem forward_bijective (t : Fin 2) (x : Plane) (k : ZMod (low t)) :
    Function.Bijective (fun j : Index t =>
      let y := x-offset t j
      ((useful t y.2 (k-j.1.1) + (shifts t).e j.1.2, high t y (k-j.1.1)), common y)) := by
  have hA (j : Index t) := congrArg (fun v => v.1.1.2) (first_residues t j.1)
  have hB (j : Index t) := congrArg (fun v => v.1.2) (first_residues t j.1)
  have ho (j : Index t) := congrArg Prod.snd (first_residues t j.1)
  fin_cases t
  · change ZMod (low 0) at k
    have h₃ (j : Index 0) : (first 0 j.1 : ZMod 3) = 0 := by
      simpa using map_zero_of_dvd (show 3 ∣ other 0 by decide) (ho j)
    have h₄ (j : Index 0) : (first 0 j.1 : ZMod 47) = 0 := by
      simpa using map_zero_of_dvd (show 47 ∣ other 0 by decide) (ho j)
    convert
      first_shared_low_bijective firstBlocks secondBlocks (shifts 0) labels (Equiv.refl _)
        (fun j : Index 0 => first 0 j.1) hA hB h₃ h₄ x.1 (x.2 : ZMod 35) k using 1
    all_goals first | rfl | (funext j; simp only [high,useful,offset,common,Prod.sub_def,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val] <;> rfl)
  · change ZMod 53 at k
    have h₃ (j : Index 1) : (first 1 j.1 : ZMod 2) = 0 := by
      simpa using map_zero_of_dvd (show 2 ∣ other 1 by decide) (ho j)
    have h₄ (j : Index 1) : (first 1 j.1 : ZMod 41) = 0 := by
      simpa using map_zero_of_dvd (show 41 ∣ other 1 by decide) (ho j)
    convert
      second_shared_low_bijective firstBlocks secondBlocks (shifts 1) labels (Equiv.refl _)
        (fun j : Index 1 => first 1 j.1) hA hB h₃ h₄ x.1 (x.2 : ZMod 35) k using 1
    all_goals first | rfl | (funext j; simp only [high,useful,offset,common,Prod.sub_def,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val] <;> rfl)

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
