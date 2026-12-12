import TranslationTiling.FiniteCompiler.PairSmallSystem
import TranslationTiling.SudokuArithmetic.EightBoard
import TranslationTiling.FiniteCompiler.Soundness
import TranslationTiling.FiniteCompiler.CommonSolution
import TranslationTiling.Compiler.Completeness

namespace TranslationTiling.FiniteCompiler.EightSmall
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

open PairSmall (Code pEquiv qEquiv)
open Sudoku.EightArithmetic (position fullColumn)

abbrev Roles := Fin 8 ⊕ (Fin 8 ⊕ Fin 2)

def wangPosition (i : Fin 2) : ℕ := if i = 0 then 2 else 0

def fullWangColumn (i : Fin 2) : Sudoku.Column :=
  ⟨wangPosition i, (by decide +kernel : ∀ j : Fin 2, wangPosition j < Sudoku.Width) i⟩

def roleEquiv : Roles ≃ Fin 18 :=
  ((Equiv.refl (Fin 8)).sumCongr finSumFinEquiv).trans finSumFinEquiv

def atP (n : Fin 8) : Fin 18 := roleEquiv (.inl n)
def atQ (n : Fin 8) : Fin 18 := roleEquiv (.inr (.inl n))
def atC (n : Fin 2) : Fin 18 := roleEquiv (.inr (.inr n))

def arity (d : ℕ) (n : Fin 18) : ℕ :=
  match roleEquiv.symm n with
  | .inl _ => 4
  | .inr (.inl _) => 6
  | .inr (.inr _) => d

def slope (n : Fin 18) : ℤ :=
  match roleEquiv.symm n with
  | .inl j => position 5 j
  | .inr (.inl j) => position 7 j
  | .inr (.inr j) => wangPosition j

variable {T : LeanWang.TileSet} {d : ℕ} (code : Code T d)

def encodeWord (w : Sudoku.Column → Sudoku.Symbol T) (n : Fin 18) : Fin (arity d n) :=
  ⟨match roleEquiv.symm n with
    | .inl j => (pEquiv (w (fullColumn 5 j)).1).val
    | .inr (.inl j) => (qEquiv (w (fullColumn 7 j)).2.1).val
    | .inr (.inr j) => (code.encode (w (fullWangColumn j)).2.2).val,
    by unfold arity; split <;> exact Fin.isLt _⟩

abbrev system (_code : Code T d) : System where
  width := 18
  width_pos := by decide
  alphabet := 0
  slope := slope
  allowed := ∅
  seed _ _ := True

@[instance_reducible] def family : AlphabetFamily (system code) where
  size := arity d
  allowed v := ∃ w, Sudoku.Allowed T w ∧ ∀ n, v n=encodeWord code w n
  seed t n j :=
    match roleEquiv.symm n with
    | .inl _ => ∃ u : (ZMod 5)ˣ, u.val=t.val+1 ∧ (pEquiv u).val=j.val
    | .inr (.inl _) => ∃ u : (ZMod 7)ˣ, u.val=t.val+1 ∧ (qEquiv u).val=j.val
    | .inr (.inr _) => True

local instance : AlphabetFamily (system code) := family code

@[simp] theorem arity_p (n : Fin 8) : arity d (atP n)=4 := by
  simp [arity,atP]
@[simp] theorem arity_q (n : Fin 8) : arity d (atQ n)=6 := by
  simp [arity,atQ]
@[simp] theorem arity_c (n : Fin 2) : arity d (atC n)=d := by
  simp [arity,atC]

def readP (W : WordArray (system code)) (n : Fin 8) (m : ℤ) : (ZMod 5)ˣ :=
  pEquiv.symm ⟨(W (atP n) m).val,by have h : (W (atP n) m).val < arity d (atP n) := (W (atP n) m).isLt; simpa using h⟩
def readQ (W : WordArray (system code)) (n : Fin 8) (m : ℤ) : (ZMod 7)ˣ :=
  qEquiv.symm ⟨(W (atQ n) m).val,by have h : (W (atQ n) m).val < arity d (atQ n) := (W (atQ n) m).isLt; simpa using h⟩
def readC (W : WordArray (system code)) (n : Fin 2) (m : ℤ) : LeanWang.TileIn T :=
  code.decode ⟨(W (atC n) m).val,by have h : (W (atC n) m).val < arity d (atC n) := (W (atC n) m).isLt; simpa using h⟩

def projectedBoard (W : WordArray (system code)) : Sudoku.EightArithmetic.ProjectedQueryBoard :=
  ⟨readP code W,readQ code W,
    fun m => Sudoku.PairBoard.outgoing (readC code W 0 m).val,
    fun m => Sudoku.PairBoard.incoming (readC code W 1 m).val⟩

theorem readP_encoded (W : WordArray (system code)) (w : Sudoku.Column → Sudoku.Symbol T)
    (n : Fin 8) (m : ℤ)
    (h : W (atP n) m=encodeWord code w (atP n)) :
    readP code W n m=(w (fullColumn 5 n)).1 := by
  apply pEquiv.injective
  apply Fin.ext
  simpa [readP,encodeWord,atP] using congrArg Fin.val h

theorem readQ_encoded (W : WordArray (system code)) (w : Sudoku.Column → Sudoku.Symbol T)
    (n : Fin 8) (m : ℤ)
    (h : W (atQ n) m=encodeWord code w (atQ n)) :
    readQ code W n m=(w (fullColumn 7 n)).2.1 := by
  apply qEquiv.injective
  apply Fin.ext
  simpa [readQ,encodeWord,atQ] using congrArg Fin.val h

theorem readC_encoded (W : WordArray (system code)) (w : Sudoku.Column → Sudoku.Symbol T)
    (n : Fin 2) (m : ℤ)
    (h : W (atC n) m=encodeWord code w (atC n)) :
    readC code W n m=(w (fullWangColumn n)).2.2 := by
  have hh : (⟨(W (atC n) m).val,by have h : (W (atC n) m).val < arity d (atC n) := (W (atC n) m).isLt; simpa using h⟩ : Fin d)=code.encode (w (fullWangColumn n)).2.2 := by
    apply Fin.ext
    simpa [encodeWord,atC] using congrArg Fin.val h
  dsimp [readC]
  rw [hh]
  exact code.inverse _

def encodeArray (U : Sudoku.Array T) : WordArray (system code) :=
  fun n m => encodeWord code (fun j => U j m) n

theorem encodeArray_lineRule (U : Sudoku.Array T) (hU : Sudoku.LineRule U) :
    LineRule (system code) (encodeArray code U) := by
  intro x
  refine ⟨fun j => U j (Compiler.lineValue j x),?_,?_⟩
  · simpa [Compiler.lineValue,mul_comm,add_comm] using hU x.1 x.2
  · intro n
    obtain ⟨r,rfl⟩ := roleEquiv.surjective n
    cases r with
    | inl j =>
      apply Fin.ext
      simp [encodeArray,encodeWord,lineValue,system,slope,Compiler.lineValue,fullColumn,fullWangColumn,wangPosition]
    | inr r =>
      cases r with
      | inl j =>
        apply Fin.ext
        simp [encodeArray,encodeWord,lineValue,system,slope,Compiler.lineValue,fullColumn,fullWangColumn,wangPosition]
      | inr j =>
        apply Fin.ext
        simp [encodeArray,encodeWord,lineValue,system,slope,Compiler.lineValue,fullColumn,fullWangColumn,wangPosition]

end
end TranslationTiling.FiniteCompiler.EightSmall
