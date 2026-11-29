import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalRows
import TranslationTiling.FiniteCompiler.Effective.RankedAxisActivation
import TranslationTiling.FiniteCompiler.Effective.FixedPrimitives
import TranslationTiling.FiniteCompiler.Effective.SlotNumericalActivation
import TranslationTiling.FiniteCompiler.Effective.AxisSlotNumericalLocalMasks

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates Compiler Compiler.Effective FiniteCompiler.Effective
attribute [local irreducible] slotSearchCap slotPrimeAt primeAt numericalOrder

def numericalCap (code i : ℕ) : ℕ := code / 5^i % 5

@[fun_prop] theorem numericalCap_primrec :
    Primrec (fun z : ℕ × ℕ => numericalCap z.1 z.2) := by
  unfold numericalCap
  fun_prop

def numericalCapRank (c : ℕ) : ℕ :=
  if c = 0 then 0 else if c < 3 then 1 else c-1

def numericalCapWeight (m c : ℕ) : ℕ :=
  ((List.range m).map fun i => numericalCapRank (numericalCap c i)).sum

def rawCap (m : ℕ) (c : Fin (5^m)) : Fin m → RankedAxis.Cap := finFunctionFinEquiv.symm c

theorem rawCap_val (m : ℕ) (c : Fin (5^m)) (i : Fin m) :
    (rawCap m c i).val = numericalCap c.val i.val := rfl

def rawObservation (c i : ℕ) : Prop :=
  let j := i%7
  let cap := numericalCap c (i/7)
  (j = 0 ∧ cap < 4) ∨ (j = 1 ∧ cap < 2) ∨
    (2 ≤ j ∧ cap < 4 ∧ (4 ≤ j ∨ cap = 0 ∨ cap = 2))

instance (c i : ℕ) : Decidable (rawObservation c i) := by
  unfold rawObservation
  infer_instance

def observedPrimes (k m : ℕ) (g : Bool) (d cap : ℕ) : List ℕ :=
  ((List.range (7*m)).filter fun j => decide (rawObservation cap j)).map fun j =>
    let i := j/7
    let a := j%7
    if a < 2 then AxisParameters.axisFallbackAt m
      (AxisParameters.axisFallbackCode m g i (a = 1) false)
    else primeAt k m (SlotParameters.wangCode k m g d i) (a-2)

/-- Inverting the pair of CRT residues recovers the input shift. -/
def inputShift (ps : List ℕ) (h n : ℕ) : List ℕ :=
  ps.map fun p => (h+n)%p

abbrev ActivationModuli := List ℕ × List ℕ × List ℕ × List ℕ

/-- The local CRT modulus has seven group primes and four fallback primes
per slot, independently of the selected cap. -/
def numericalLocalPrimes (k m : ℕ) (g : Bool) (d : ℕ) : List ℕ :=
  let rank := fun i => SlotParameters.wangCode k m g d i
  (List.range m).flatMap fun i =>
    (List.range 11).map fun l =>
      if l < 7 then primeAt k m (rank i) l
      else let a := l-7
           AxisParameters.axisFallbackAt m (AxisParameters.axisFallbackCode m g i (2 ≤ a) (a%2 = 1))

/-- The four lists give selected lows, remaining lows, observed primes and
unobserved local primes. The last list includes the unselected local lows. -/
def activationModuli (k m : ℕ) (g : Bool) (d c : ℕ) : ActivationModuli :=
  let rank := fun i => SlotParameters.wangCode k m g d i
  let cap := numericalCap c
  let axes := (List.range (2*m)).map fun j => (j/2,j%2)
  let selected := fun (j,a) => decide ((a = 0 ∧ cap j < 4) ∨ (a ≠ 0 ∧ cap j < 2))
  let prime := fun (j,a) => primeAt k m (rank j) (5+a)
  let observed := observedPrimes k m g d c
  let chosen := (axes.filter selected).map prime
  let hidden := (numericalLocalPrimes k m g d).filter fun p => decide (p ∉ chosen ∧ p ∉ observed)
  let allKeys := (List.range (20+2*(2*k*m)+8*m)).filter fun j =>
    decide ((numericalRow k m j).1 ∉ chosen)
  let remaining := allKeys.map fun j => (numericalRow k m j).1
  (chosen,remaining,observed,hidden)

def ActivationCheck (data : ActivationModuli) (h n : ℕ) : Prop :=
  let (selected,remaining,observed,hidden) := data
  (∀ r ∈ selected, n % r^2 = h % r^2) ∧ (∀ r ∈ remaining, n % r = 0) ∧
    (∀ p ∈ hidden, h % p = 0) ∧
    (observed.map (fun p => n%p) = numericalSlotShift (inputShift observed h n))

instance (data : ActivationModuli) (h n : ℕ) : Decidable (ActivationCheck data h n) := by
  rcases data with ⟨s,r,o,u⟩
  unfold ActivationCheck
  infer_instance

/-- Enumerating the bounded representatives of the horizontal offset and
the cyclic fibre produces just the ordinary positive activation mask. -/
def numericalActivation (k m : ℕ) (g : Bool) (d c : ℕ) : CyclicTile :=
  let mods := activationModuli k m g d c
  let bound := (numericalLocalPrimes k m g d).prod
  let N := numericalOrder k m
  (List.range bound).flatMap fun h =>
    ((List.range N).filter fun n => decide (ActivationCheck mods h n)).map fun n =>
      (((h:ℤ),-(AxisParameters.slopeNumber g)*h),n)

@[fun_prop] theorem numericalCapRank_primrec : Primrec numericalCapRank := by
  unfold numericalCapRank
  fun_prop

@[fun_prop] theorem rawObservation_primrec :
    PrimrecPred (fun z : ℕ × ℕ => rawObservation z.1 z.2) := by
  unfold rawObservation
  dsimp only
  fun_prop

abbrev ActivationArguments := ℕ × ℕ × Bool × ℕ × ℕ

@[fun_prop] theorem observedPrimes_primrec :
    Primrec (fun z : ActivationArguments => observedPrimes z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold observedPrimes
  apply mapList
  · apply filterList (by fun_prop)
    exact rawObservation_primrec.comp
      (show Primrec (fun z : ActivationArguments × ℕ => (z.1.2.2.2.2,z.2)) by fun_prop)
  · fun_prop

@[fun_prop] theorem inputShift_primrec :
    Primrec (fun z : List ℕ × ℕ × ℕ => inputShift z.1 z.2.1 z.2.2) := by
  unfold inputShift
  exact mapList Primrec.fst (by fun_prop)

@[fun_prop] theorem activationCheck_primrec :
    PrimrecPred (fun z : ActivationModuli × ℕ × ℕ => ActivationCheck z.1 z.2.1 z.2.2) := by
  unfold ActivationCheck
  dsimp only
  apply PrimrecPred.and
  · apply allList (by fun_prop)
    fun_prop
  apply PrimrecPred.and
  · apply allList (by fun_prop)
    fun_prop
  apply PrimrecPred.and
  · apply allList (by fun_prop)
    fun_prop
  have hO : Primrec (fun z : ActivationModuli × ℕ × ℕ =>
      z.1.2.2.1.map fun p => z.2.2 % p) := mapList (by fun_prop) (by fun_prop)
  exact equalValues hO (by fun_prop)


private theorem primrec_list_not_mem {A : Type*} [Primcodable A]
    {f : A → ℕ} {ps : A → List ℕ} (hf : Primrec f) (hp : Primrec ps) :
    PrimrecPred (fun z => f z ∉ ps z) :=
  (someList (p := fun z p => p = f z) hp (equalValues Primrec.snd (hf.comp Primrec.fst))).not.of_eq
    (by intro z; simp)

@[fun_prop] theorem numericalLocalPrimes_primrec :
    Primrec (fun z : ActivationArguments => numericalLocalPrimes z.1 z.2.1 z.2.2.1 z.2.2.2.1) := by
  unfold numericalLocalPrimes
  apply flatMapList (by fun_prop)
  apply mapList (Primrec.const _)
  fun_prop

@[fun_prop] theorem activationModuli_primrec :
    Primrec (fun z : ActivationArguments => activationModuli z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let m (z : ActivationArguments) := z.2.1
  let g (z : ActivationArguments) := z.2.2.1
  let rank (z : ActivationArguments) i := SlotParameters.wangCode z.1 (m z) (g z) z.2.2.2.1 i
  let cap (z : ActivationArguments) i := numericalCap z.2.2.2.2 i
  let ax (z : ActivationArguments) := (List.range (2*m z)).map fun j => (j/2,j%2)
  let S (z : ActivationArguments) :=
    ((ax z).filter fun (j,a) => decide ((a = 0 ∧ cap z j < 4) ∨ (a ≠ 0 ∧ cap z j < 2))).map
      fun (j,a) => primeAt z.1 (m z) (rank z j) (5+a)
  let O (z : ActivationArguments) := observedPrimes z.1 (m z) (g z) z.2.2.2.1 z.2.2.2.2
  let L (z : ActivationArguments) := numericalLocalPrimes z.1 (m z) (g z) z.2.2.2.1
  have hax : Primrec ax := by
    unfold ax m
    exact mapList (by fun_prop) (by fun_prop)
  have hsel : PrimrecPred (fun v : ActivationArguments × (ℕ × ℕ) =>
      (v.2.2 = 0 ∧ cap v.1 v.2.1 < 4) ∨ (v.2.2 ≠ 0 ∧ cap v.1 v.2.1 < 2)) := by
    unfold cap
    fun_prop
  have hS : Primrec S := by
    unfold S rank m g
    exact mapList (filterList (p := fun z v => (v.2 = 0 ∧ cap z v.1 < 4) ∨
      (v.2 ≠ 0 ∧ cap z v.1 < 2)) hax hsel) (by fun_prop)
  have hO : Primrec O := observedPrimes_primrec
  have hL : Primrec L := numericalLocalPrimes_primrec
  let R (z : ActivationArguments) :=
    ((List.range (20+2*(2*z.1*m z)+8*m z)).filter fun j =>
      decide ((numericalRow z.1 (m z) j).1 ∉ S z)).map
      fun j => (numericalRow z.1 (m z) j).1
  have hR : Primrec R := by
    unfold R m
    apply mapList
    · apply filterList (by fun_prop)
      exact primrec_list_not_mem (by fun_prop) (hS.comp Primrec.fst)
    · fun_prop
  let U (z : ActivationArguments) :=
    (L z).filter fun p => decide (p ∉ S z ∧ p ∉ O z)
  have hU : Primrec U :=
    filterList hL ((primrec_list_not_mem Primrec.snd (hS.comp Primrec.fst)).and
      (primrec_list_not_mem Primrec.snd (hO.comp Primrec.fst)))
  exact hS.pair (hR.pair (hO.pair hU))


theorem numericalActivation_primrec : Primrec (fun z : ActivationArguments =>
    numericalActivation z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold numericalActivation
  dsimp only
  let M (z : ActivationArguments) :=
    activationModuli z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hM : Primrec M := activationModuli_primrec
  have hN : Primrec (fun z : ActivationArguments => numericalOrder z.1 z.2.1) := by fun_prop
  have hP := product_primrec.comp numericalLocalPrimes_primrec
  apply flatMapList (Primrec.list_range.comp hP)
  apply mapList
  · apply filterList (Primrec.list_range.comp (hN.comp Primrec.fst))
    exact activationCheck_primrec.comp
      (show Primrec (fun z : (ActivationArguments × ℕ) × ℕ => (M z.1.1,z.1.2,z.2)) by fun_prop)
  · have hS : Primrec AxisParameters.slopeNumber := Primrec.dom_bool _
    fun_prop


end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
