import TranslationTiling.FiniteCompiler.SharedSeedInverse

namespace TranslationTiling

noncomputable section

namespace FiniteCompiler.SharedSeed

open scoped Classical

private def conditionalPermutation {K Z : Type*} (active : Z → Prop) (p : Equiv.Perm K)
    (z : Z) : Equiv.Perm K :=
  if active z then p else Equiv.refl K

private def changeHigh {P K Z : Type*} (active : Z → Prop) (p : Equiv.Perm K) :
    ((P × K) × Z) ≃ ((P × K) × Z) where
  toFun v := ((v.1.1, conditionalPermutation active p v.2 v.1.2), v.2)
  invFun v := ((v.1.1, (conditionalPermutation active p v.2).symm v.1.2), v.2)
  left_inv v := by simp
  right_inv v := by simp

private theorem changeHigh_value {P K Z : Type*} (active : Z → Prop) (p : Equiv.Perm K)
    (v : (P × K) × Z) :
    ((changeHigh active p) v).1.2 = conditionalPermutation active p v.2 v.1.2 := rfl

private theorem T_sub_eq {K A B : Type*} {a b : ℕ}
    (D : LabeledBlocks K A B a b) (x h : ℤ)
    (ha : (h : ZMod a) = 0) (hb : (h : ZMod b) = 0) (u : K) :
    D.T (x-h) u = D.T x u := by
  apply D.decode.injective
  simp only [LabeledBlocks.decode_T]
  cases hh : D.decode u with
  | inl c => rcases c with ⟨c,y⟩; simp [LabeledBlocks.labelRotation,Int.cast_sub,ha]
  | inr c => rcases c with ⟨c,y⟩; simp [LabeledBlocks.labelRotation,Int.cast_sub,hb]

def commonHigh {K A B C E : Type*} {b c m copies : ℕ}
    (D₁ : LabeledBlocks K A B 2 b) (D₂ : LabeledBlocks K C E 3 c)
    (x : ℤ) (u : K) : LabelledResidue m copies → K
  | .inl _ => D₁.T x u
  | .inr (.inl _) => D₂.T x u
  | .inr (.inr _) => u

variable {K A B C E Δ R : Type*} [AddCommGroup K] [AddCommGroup R]
variable {b c m copies n : ℕ}

theorem first_shared_low_bijective
    (D₁ : LabeledBlocks K A B 2 b) (D₂ : LabeledBlocks K C E 3 c)
    (S : BlockShiftData Δ 2 b) (e : R ≃ LabelledResidue m copies) (code : R ≃ ZMod n)
    (H : (K × Δ) × R → ℤ)
    (hA : ∀ v, (H v : ZMod 2) = S.rhoA v.1.2)
    (hB : ∀ v, (H v : ZMod b) = S.rhoB v.1.2)
    (hC : ∀ v, (H v : ZMod 3) = 0)
    (hE : ∀ v, (H v : ZMod c) = 0) (x : ℤ) (sx : R) (k : K) :
    Function.Bijective (fun v : (K×Δ)×R =>
      let s := e (sx-v.2)
      let u := k-v.1.1
      let t := x-H v
      ((usefulOne D₁ u s+S.e v.1.2, commonHigh D₁ D₂ t u s),
        sharedOutput e code t (sx-v.2))) := by
  let F := oneForward D₁ S e code H x sx k
  let G := changeHigh (P := ZMod 2 × ZMod b) (fun z => ActiveTwo (e (code.symm z))) (D₂.T x)
  have h := G.bijective.comp (oneForward_bijective D₁ S e code H hA hB hC x sx k)
  convert h using 1
  funext v
  change _ = G (F v)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rfl
  swap
  · rfl
  simp only [F,G,changeHigh_value,oneForward,conditionalPermutation,decode_sharedOutput,activeTwo_rotate]
  cases e (sx-v.2) with
  | inl s => simp [commonHigh,highOne,ActiveTwo]
  | inr s =>
    rcases s with s | s
    · simp [commonHigh,highOne,ActiveTwo]
      exact T_sub_eq D₂ x (H v) (hC v) (hE v) _
    · simp [commonHigh,highOne,ActiveTwo]

theorem second_shared_low_bijective
    (D₁ : LabeledBlocks K A B 2 b) (D₂ : LabeledBlocks K C E 3 c)
    (S : BlockShiftData Δ 3 c) (e : R ≃ LabelledResidue m copies) (code : R ≃ ZMod n)
    (H : (K × Δ) × R → ℤ)
    (hC : ∀ v, (H v : ZMod 3) = S.rhoA v.1.2)
    (hE : ∀ v, (H v : ZMod c) = S.rhoB v.1.2)
    (hA : ∀ v, (H v : ZMod 2) = 0)
    (hB : ∀ v, (H v : ZMod b) = 0) (x : ℤ) (sx : R) (k : K) :
    Function.Bijective (fun v : (K×Δ)×R =>
      let s := e (sx-v.2)
      let u := k-v.1.1
      let t := x-H v
      ((usefulTwo D₂ u s+S.e v.1.2, commonHigh D₁ D₂ t u s),
        sharedOutput e code t (sx-v.2))) := by
  let F := twoForward D₂ S e code H x sx k
  let G := changeHigh (P := ZMod 3 × ZMod c) (fun z => ActiveOne (e (code.symm z))) (D₁.T x)
  have h := G.bijective.comp (twoForward_bijective D₂ S e code H hC hE hA x sx k)
  convert h using 1
  funext v
  change _ = G (F v)
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rfl
  swap
  · rfl
  simp only [F,G,changeHigh_value,twoForward,conditionalPermutation,decode_sharedOutput,activeOne_rotate]
  cases e (sx-v.2) with
  | inl s =>
    simp [commonHigh,highTwo,ActiveOne]
    exact T_sub_eq D₁ x (H v) (hA v) (hB v) _
  | inr s =>
    rcases s with s | s <;> simp [commonHigh,highTwo,ActiveOne]


end FiniteCompiler.SharedSeed

end

end TranslationTiling
