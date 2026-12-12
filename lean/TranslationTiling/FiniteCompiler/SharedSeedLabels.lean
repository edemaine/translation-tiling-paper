/- Adapted from openai/math, OAI/Geometry/PeriodicTiling, commit
adc7f1241b42e322a6451854ab7e4b4c146bf78a. Apache 2.0; see
third_party/openai-math.LICENSE. Decorated alphabet and two-prime residue size;
namespace and imports changed for Lean 4.31. -/
import TranslationTiling.FiniteCompiler.SharedSeedRegions
import TranslationTiling.FiniteCompiler.Symbols

namespace TranslationTiling

universe uS uK

noncomputable section

namespace FiniteCompiler.SharedSeed

variable [SeedFrame]

def ActiveOne {m copies : ℕ} : LabelledResidue m copies → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def ActiveTwo {m copies : ℕ} : LabelledResidue m copies → Prop
  | Sum.inl _ => False
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr _) => False

def firstLabel {m copies : ℕ} : LabelledResidue m copies → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl v) => v.2
  | Sum.inr (Sum.inr v) => v.2.1

def secondLabel {m copies : ℕ} : LabelledResidue m copies → ZMod 3
  | Sum.inl y => y
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr v) => v.2.2

def rotateMap {m copies : ℕ} (t : ℤ) : LabelledResidue m copies → LabelledResidue m copies
  | Sum.inl y => Sum.inl (y + (t : ZMod 3))
  | Sum.inr (Sum.inl (c, y)) => Sum.inr (Sum.inl (c, y + (t : ZMod 2)))
  | Sum.inr (Sum.inr (c, y, z)) =>
      Sum.inr (Sum.inr (c, y + (t : ZMod 2), z + (t : ZMod 3)))

@[simp] theorem rotateMap_zero {m copies : ℕ} (s : LabelledResidue m copies) :
    rotateMap 0 s = s := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩) <;> simp [rotateMap]

theorem rotateMap_add {m copies : ℕ} (t u : ℤ) (s : LabelledResidue m copies) :
    rotateMap (t + u) s = rotateMap t (rotateMap u s) := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩) <;>
    simp [rotateMap, Int.cast_add, add_comm, add_left_comm]

def rotate {m copies : ℕ} (t : ℤ) : Equiv.Perm (LabelledResidue m copies) where
  toFun := rotateMap t
  invFun := rotateMap (-t)
  left_inv s := by rw [← rotateMap_add, neg_add_cancel, rotateMap_zero]
  right_inv s := by rw [← rotateMap_add, add_neg_cancel, rotateMap_zero]

@[simp] theorem rotate_apply {m copies : ℕ} (t : ℤ) (s : LabelledResidue m copies) :
    rotate t s = rotateMap t s := rfl

@[simp] theorem rotate_zero {m copies : ℕ} (s : LabelledResidue m copies) : rotate 0 s = s :=
  rotateMap_zero s

theorem rotate_add {m copies : ℕ} (t u : ℤ) (s : LabelledResidue m copies) :
    rotate (t + u) s = rotate t (rotate u s) := rotateMap_add t u s

@[simp] theorem activeOne_rotate {m copies : ℕ} (t : ℤ) (s : LabelledResidue m copies) :
    ActiveOne (rotate t s) ↔ ActiveOne s := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩) <;> rfl

@[simp] theorem activeTwo_rotate {m copies : ℕ} (t : ℤ) (s : LabelledResidue m copies) :
    ActiveTwo (rotate t s) ↔ ActiveTwo s := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩) <;> rfl

theorem firstLabel_rotate {m copies : ℕ} (t : ℤ) (s : LabelledResidue m copies)
    (hs : ¬ ActiveOne s) : firstLabel (rotate t s) = firstLabel s + (t : ZMod 2) := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩)
  · exact False.elim (hs trivial)
  · rfl
  · rfl

theorem secondLabel_rotate {m copies : ℕ} (t : ℤ) (s : LabelledResidue m copies)
    (hs : ¬ ActiveTwo s) : secondLabel (rotate t s) = secondLabel s + (t : ZMod 3) := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩)
  · rfl
  · exact False.elim (hs trivial)
  · rfl

theorem rotate_fixed_on_activeOne {m copies : ℕ} {t : ℤ} {s : LabelledResidue m copies}
    (hs : ActiveOne s) (ht : (t : ZMod 3) = 0) : rotate t s = s := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩)
  · simp [rotate, rotateMap, ht]
  · exact False.elim hs
  · exact False.elim hs

theorem rotate_fixed_on_activeTwo {m copies : ℕ} {t : ℤ} {s : LabelledResidue m copies}
    (hs : ActiveTwo s) (ht : (t : ZMod 2) = 0) : rotate t s = s := by
  rcases s with y | (⟨c, y⟩ | ⟨c, y, z⟩)
  · exact False.elim hs
  · simp [rotate, rotateMap, ht]
  · exact False.elim hs

def rotation {S : Type uS} {m copies : ℕ} (e : S ≃ LabelledResidue m copies) (t : ℤ) : Equiv.Perm S :=
  (e.trans (rotate t)).trans e.symm

@[simp] theorem rotation_apply {S : Type uS} {m copies : ℕ}
    (e : S ≃ LabelledResidue m copies) (t : ℤ) (s : S) :
    rotation e t s = e.symm (rotate t (e s)) := rfl

@[simp] theorem label_rotation {S : Type uS} {m copies : ℕ}
    (e : S ≃ LabelledResidue m copies) (t : ℤ) (s : S) :
    e (rotation e t s) = rotate t (e s) := e.apply_symm_apply _

theorem rotation_add {S : Type uS} {m copies : ℕ}
    (e : S ≃ LabelledResidue m copies) (t u : ℤ) (s : S) :
    rotation e (t + u) s = rotation e t (rotation e u s) := by
  simp only [rotation_apply, Equiv.apply_symm_apply, rotate_add]

def sharedOutput {S : Type uS} {m copies D : ℕ}
    (e : S ≃ LabelledResidue m copies) (code : S ≃ ZMod D) (t : ℤ) (s : S) : ZMod D :=
  code (rotation e t s)

@[simp] theorem decode_sharedOutput {S : Type uS} {m copies D : ℕ}
    (e : S ≃ LabelledResidue m copies) (code : S ≃ ZMod D) (t : ℤ) (s : S) :
    e (code.symm (sharedOutput e code t s)) = rotate t (e s) := by
  simp only [sharedOutput, Equiv.symm_apply_apply, label_rotation]

def sharedZ {T : System} [AlphabetFamily T] {m copies : ℕ} {K : Type uK}
    (e : Residues T ≃ LabelledResidue m copies) (code : Residues T ≃ ZMod ((residueModulus ^ 2)))
    (x : Plane) (_k : K) : ZMod ((residueModulus ^ 2)) :=
  sharedOutput e code x.1 ((x.1 : ZMod (residueModulus)), (x.2 : ZMod (residueModulus)))

def commonZ (T : System) {K : Type uK}
    (x : Plane) (_k : K) : ZMod ((residueModulus ^ 2)) :=
  sharedOutput (residueEquiv T) (outputEquiv T) x.1 (residue T x)

end FiniteCompiler.SharedSeed

end

end TranslationTiling
