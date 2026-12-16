import TranslationTiling.FiniteCompiler.Effective.CommonArithmeticCRT
import TranslationTiling.FiniteCompiler.Effective.FreshStack

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight

open SharedCoordinates
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def primeFactors : List ℕ :=
  [5,7,199,163,2,3,41,47,53] ++
    table.flatMap (fun r => r.2.1 :: r.2.2.1 :: r.2.2.2.map Prod.fst)

theorem prime_bound : Effective.PrimeBound (order layout) 2048 := by
  rw [order_eq]
  have hd : fullOrder ∣ (primeFactors ++ primeFactors).prod := by decide +kernel
  have hh : ∀ q ∈ primeFactors, 0 < q ∧ q ≤ 2048 := by decide +kernel
  intro p _
  by_cases hp : p.Prime
  · right
    by_cases h : p ∣ fullOrder
    · right
      obtain ⟨q,hq,hpq⟩ := hp.prime.dvd_prod_iff.mp (h.trans hd)
      have he := hh q (by simpa using hq)
      exact (Nat.le_of_dvd he.1 hpq).trans he.2
    · exact Or.inl h
  · exact Or.inl hp

theorem period_eq : (∏ i : Row, layout.lowSize i) = period := by
  rw [Subsingleton.elim Compiler.columnFintype (Fin.fintype 16),← List.prod_ofFn]
  rfl

def rowData : List (ℕ × ℕ × ℕ) :=
  List.ofFn fun i : Row => (lowSize i,firstSize i,secondSize i)

def numberedRow (i : ℕ) : ℕ × ℕ × ℕ := rowData.getD i (1,1,1)

@[simp] theorem numberedRow_eq (i : Row) :
    numberedRow i.val = (layout.lowSize i,layout.firstSize i,layout.secondSize i) := by
  unfold numberedRow rowData
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]),List.getElem_ofFn]
  rfl

@[fun_prop] theorem numberedRow_primrec : Primrec numberedRow :=
  (Primrec.list_getD (1,1,1)).comp (Primrec.const rowData) Primrec.id


end TranslationTiling.FiniteCompiler.ArithmeticMarkers.CommonEight
