/- Adapted from openai/math, OAI/Geometry/PeriodicTiling, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a. Apache 2.0; see
third_party/openai-math.LICENSE. Decorated alphabet and two-prime residue size;
namespace and imports changed for Lean 4.31. -/
import TranslationTiling.FiniteCompiler.SharedSeedLabels
import TranslationTiling.FiniteCompiler.SharedSeedInactive

namespace TranslationTiling

universe uK uΔ

noncomputable section

namespace FiniteCompiler.SharedSeed

variable {K : Type uK} {Δ : Type uΔ} [AddCommGroup K] {m copies b : ℕ}

def oneLabelEquiv (S : BlockShiftData Δ 2 b) (x : ℤ) (k : K)
    (B : ZMod 3 → (K × Δ) ≃ ((ZMod 2 × ZMod b) × K)) :
    ((K × Δ) × LabelledResidue m copies) ≃ (((ZMod 2 × ZMod b) × K) × LabelledResidue m copies) where
  toFun
    | (v, Sum.inl y) => (B y v, Sum.inl (y + (x : ZMod 3)))
    | (v, Sum.inr (Sum.inl (c, y))) =>
        let w := inactiveEquiv S (x : ZMod 2) k (v, y)
        (w.1, Sum.inr (Sum.inl (c, w.2)))
    | (v, Sum.inr (Sum.inr (c, y, z))) =>
        let w := inactiveEquiv S (x : ZMod 2) k (v, y)
        (w.1, Sum.inr (Sum.inr (c, w.2, z + (x : ZMod 3))))
  invFun
    | (v, Sum.inl q) => ((B (q - (x : ZMod 3))).symm v, Sum.inl (q - (x : ZMod 3)))
    | (v, Sum.inr (Sum.inl (c, q))) =>
        let w := (inactiveEquiv S (x : ZMod 2) k).symm (v, q)
        (w.1, Sum.inr (Sum.inl (c, w.2)))
    | (v, Sum.inr (Sum.inr (c, q, r))) =>
        let w := (inactiveEquiv S (x : ZMod 2) k).symm (v, q)
        (w.1, Sum.inr (Sum.inr (c, w.2, r - (x : ZMod 3))))
  left_inv v := by
    rcases v with ⟨v, y | (⟨c, y⟩ | ⟨c, y, z⟩)⟩
    · simp only [add_sub_cancel_right, Equiv.symm_apply_apply]
    · simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    · simp only [Prod.mk.eta, Equiv.symm_apply_apply, add_sub_cancel_right]
  right_inv v := by
    rcases v with ⟨v, q | (⟨c, q⟩ | ⟨c, q, r⟩)⟩
    · simp only [Equiv.apply_symm_apply, sub_add_cancel]
    · simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [Prod.mk.eta, Equiv.apply_symm_apply, sub_add_cancel]

def twoLabelEquiv (S : BlockShiftData Δ 3 b) (x : ℤ) (k : K)
    (B : (Fin copies × ZMod 2) → (K × Δ) ≃ ((ZMod 3 × ZMod b) × K)) :
    ((K × Δ) × LabelledResidue m copies) ≃ (((ZMod 3 × ZMod b) × K) × LabelledResidue m copies) where
  toFun
    | (v, Sum.inl y) =>
        let w := inactiveEquiv S (x : ZMod 3) k (v, y)
        (w.1, Sum.inl w.2)
    | (v, Sum.inr (Sum.inl (c, y))) =>
        (B (c, y) v, Sum.inr (Sum.inl (c, y + (x : ZMod 2))))
    | (v, Sum.inr (Sum.inr (c, y, z))) =>
        let w := inactiveEquiv S (x : ZMod 3) k (v, z)
        (w.1, Sum.inr (Sum.inr (c, y + (x : ZMod 2), w.2)))
  invFun
    | (v, Sum.inl q) =>
        let w := (inactiveEquiv S (x : ZMod 3) k).symm (v, q)
        (w.1, Sum.inl w.2)
    | (v, Sum.inr (Sum.inl (c, q))) =>
        ((B (c, q - (x : ZMod 2))).symm v,
          Sum.inr (Sum.inl (c, q - (x : ZMod 2))))
    | (v, Sum.inr (Sum.inr (c, q, r))) =>
        let w := (inactiveEquiv S (x : ZMod 3) k).symm (v, r)
        (w.1, Sum.inr (Sum.inr (c, q - (x : ZMod 2), w.2)))
  left_inv v := by
    rcases v with ⟨v, y | (⟨c, y⟩ | ⟨c, y, z⟩)⟩
    · simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    · simp only [add_sub_cancel_right, Equiv.symm_apply_apply]
    · simp only [Prod.mk.eta, Equiv.symm_apply_apply, add_sub_cancel_right]
  right_inv v := by
    rcases v with ⟨v, q | (⟨c, q⟩ | ⟨c, q, r⟩)⟩
    · simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [Equiv.apply_symm_apply, sub_add_cancel]
    · simp only [Prod.mk.eta, Equiv.apply_symm_apply, sub_add_cancel]

end FiniteCompiler.SharedSeed

end

end TranslationTiling
