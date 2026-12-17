import TranslationTiling.FiniteCompiler.Effective.CommonSeedCross
namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed

open SharedSeed
noncomputable section
set_option maxHeartbeats 2000000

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
    (offset t j).1.natAbs ≤ 2^28 ∧ (offset t j).2.natAbs < 35 := by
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

/-- Reserve three heights for the first seed, two for the second, and five free orbits of six. -/
def height : Labels → ZMod 35
  | .inl y => ([16,11,31] : List (ZMod 35)).getD y.val 0
  | .inr (.inl (_,y)) => ([22,8] : List (ZMod 35)).getD y.val 0
  | .inr (.inr (c,y,z)) =>
    ([0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34] :
      List (ZMod 35)).getD (6*c.val+3*y.val+z.val) 0

def labels : ZMod 35 ≃ Labels :=
  (Equiv.ofBijective height ⟨by decide +kernel, by decide +kernel⟩).symm

@[simp] theorem labels_height (s : Labels) : labels (height s) = s :=
  labels.apply_symm_apply _

def active (t : Fin 2) (y : ZMod 35) : Prop :=
  if t=0 then ActiveOne (labels y) else ActiveTwo (labels y)

def common (x : Plane) : ZMod 35 :=
  sharedOutput labels (Equiv.refl _) x.1 (x.2 : ZMod 35)


private def firstBlocks := LabeledBlocks.digit 2 41 47 3 1 (by decide)
private def secondBlocks := LabeledBlocks.digit 3 41 47 2 1 (by decide)

def marker (u : ZMod 47) : Labels → ZMod 41
  | .inl _ => (firstBlocks.C u).2
  | .inr (.inl _) => (secondBlocks.C u).2
  | .inr (.inr _) => 0

def useful : (t : Fin 2) → ZMod 35 → ZMod (low t) → Pair t
  | 0,y,u => ((usefulOne firstBlocks u (labels y)).1, marker u (labels y))
  | 1,y,u => ((usefulTwo secondBlocks u (labels y)).1, marker u (labels y))

def high (_ : Fin 2) (x : Plane) (u : ZMod 47) : ZMod 47 :=
  commonHigh firstBlocks secondBlocks x.1 u (labels x.2)

theorem useful_active (t : Fin 2) (y : ZMod 35) :
    (∃ u v, (useful t y u).1 ≠ (useful t y v).1) ↔ active t y := by
  fin_cases t <;> rcases h : labels y with z | (⟨c,z⟩ | ⟨c,z,w⟩) <;>
    simp [active,useful,h,ActiveOne,ActiveTwo,usefulOne,usefulTwo]
  · exact ⟨firstBlocks.decode.symm (.inl (0,0)), firstBlocks.decode.symm (.inl (0,1)), by simp; decide⟩
  · exact ⟨secondBlocks.decode.symm (.inl (0,0)), secondBlocks.decode.symm (.inl (0,1)), by simp; decide⟩

theorem forward_bijective (t : Fin 2) (x : Plane) (k : ZMod (low t)) :
    Function.Bijective (fun j : Index t =>
      let y := x-offset t j
      ((useful t y.2 (k-j.1.1) + (shifts t).e j.1.2, high t y (k-j.1.1)), common y)) := by
  have hA (j : Index t) := congrArg (fun v => v.1.1.2) (first_residues t j.1)
  have hB (j : Index t) := congrArg (fun v => v.1.2) (first_residues t j.1)
  have ho (j : Index t) := congrArg Prod.snd (first_residues t j.1)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp only [Index, Input, Pair, Δ, Fintype.card_prod, ZMod.card,
    card_shiftIndex (show 2 ≤ a t by fin_cases t <;> decide) (show 2 ≤ b t by fin_cases t <;> decide)]; ring⟩
  fin_cases t
  · intro i j he
    apply (oneForward_bijective firstBlocks (shifts 0) labels (Equiv.refl _)
      (fun j : Index 0 => first 0 j.1) hA hB ho x.1 (x.2 : ZMod 35) k).1
    simp only [offset,common,high,useful,Prod.sub_def,Int.cast_sub,Int.cast_natCast,
      ZMod.natCast_zmod_val,Prod.mk.injEq,Prod.add_def] at he
    refine Prod.ext ?_ he.2
    have hr := congrArg (fun z => labels ((Equiv.refl _).symm z)) he.2
    simp only [decode_sharedOutput] at hr
    have hp := he.1
    simp only [oneForward]
    rcases hi : labels ((x.2 : ZMod 35)-i.2) with y | (⟨c,y⟩ | ⟨c,y,w⟩) <;>
      rcases hj : labels ((x.2 : ZMod 35)-j.2) with z | (⟨d,z⟩ | ⟨d,z,v⟩) <;>
      simp only [hi,hj,rotate_apply,rotateMap,Sum.inl.injEq,Sum.inr.injEq,
        Prod.mk.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hr <;>
      simp only [hi,hj,usefulOne,marker,commonHigh,highOne,Prod.add_def,Prod.mk.injEq] at hp ⊢
    · exact hp
    · obtain ⟨hd,hu⟩ := cross 0 secondBlocks (hA i) (hA j) (hB i) (hB j) (ho i) (ho j)
        hp.1.1 hp.1.2 hp.2 hr.2
      exact ⟨⟨hp.1.1, by rw [hd]⟩,hu⟩

    · exact hp
  · intro i j he
    apply (twoForward_bijective secondBlocks (shifts 1) labels (Equiv.refl _)
      (fun j : Index 1 => first 1 j.1) hA hB ho x.1 (x.2 : ZMod 35) k).1
    simp only [offset,common,high,useful,Prod.sub_def,Int.cast_sub,Int.cast_natCast,
      ZMod.natCast_zmod_val,Prod.mk.injEq,Prod.add_def] at he
    refine Prod.ext ?_ he.2
    have hr := congrArg (fun z => labels ((Equiv.refl _).symm z)) he.2
    simp only [decode_sharedOutput] at hr
    have hp := he.1
    simp only [twoForward]
    rcases hi : labels ((x.2 : ZMod 35)-i.2) with y | (⟨c,y⟩ | ⟨c,y,w⟩) <;>
      rcases hj : labels ((x.2 : ZMod 35)-j.2) with z | (⟨d,z⟩ | ⟨d,z,v⟩) <;>
      simp only [hi,hj,rotate_apply,rotateMap,Sum.inl.injEq,Sum.inr.injEq,
        Prod.mk.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] at hr <;>
      simp only [hi,hj,usefulTwo,marker,commonHigh,highTwo,Prod.add_def,Prod.mk.injEq] at hp ⊢

    · obtain ⟨hd,hu⟩ := cross 1 firstBlocks (hA i) (hA j) (hB i) (hB j) (ho i) (ho j)
        hp.1.1 hp.1.2 hp.2 hr
      exact ⟨⟨hp.1.1, by rw [hd]⟩,hu⟩
    · exact hp
    · exact hp

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonVerticalSeed
