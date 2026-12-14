import TranslationTiling.FiniteCompiler.Effective.CommonEightPrimeWindowCheck
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

private def powResidue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | f+1, k =>
    let b := powResidue n a f (k/2)
    let s := b*b%n
    if k%2=0 then s else s*a%n

private theorem powResidue_eq {n a f k : ℕ} (hk : k<2^f) :
    powResidue n a f k=a^k%n := by
  induction f generalizing k with
  | zero =>
    rw [show k=0 by simpa only [pow_zero,Nat.lt_one_iff] using hk]
    rfl
  | succ f ih =>
    rw [powResidue, ih (by rw [pow_succ] at hk; omega)]
    by_cases h : k%2=0
    · rw [if_pos h, ← Nat.mul_mod, ← pow_add, show k/2+k/2=k by omega]
    · rw [if_neg h,← Nat.mul_mod,← pow_add]
      have hmul (b : ℕ) : (b%n*a)%n=(b*a)%n := by
        calc
          _ = (b%n*(a%n))%n := by rw [Nat.mul_mod (b%n) a n,Nat.mod_mod]
          _ = _ := (Nat.mul_mod b a n).symm
      rw [hmul,← pow_succ,show k/2+k/2+1=k by omega]

/-- Modular exponentiation and the prime factorization of the predecessor
certify a window prime. -/
def windowLucasWithBits (bits n a : ℕ) (fs : List ℕ) : Bool :=
  decide (2≤n ∧ n<2^bits ∧ fs.prod=n-1 ∧ powResidue n a bits (n-1)=1) &&
    fs.all (fun p => decide (2≤p ∧ p.minFac=p ∧ powResidue n a bits ((n-1)/p)≠1))

theorem windowLucasWithBits_prime {bits n a : ℕ} {fs : List ℕ} (h : windowLucasWithBits bits n a fs = true) : n.Prime := by
  simp only [windowLucasWithBits,Bool.and_eq_true] at h
  obtain ⟨h,hf⟩ := h
  obtain ⟨hn,hl,hfs,he⟩ := (of_decide_eq_true h :
    2≤n ∧ n<2^bits ∧ fs.prod=n-1 ∧ powResidue n a bits (n-1)=1)
  haveI : NeZero n := ⟨by omega⟩
  have convertPow (k : ℕ) (hk : k<2^bits) : ((a:ZMod n)^k).val=powResidue n a bits k := by
    rw [powResidue_eq hk,← Nat.cast_pow,ZMod.val_natCast]
  have hone : (1:ZMod n).val=1 := ZMod.val_one'' (by omega)
  apply lucas_primality n (a:ZMod n)
  · apply ZMod.val_injective
    rw [convertPow _ (by omega),he,hone]
  · intro p hp hd
    have hpr : ∀ u∈fs, Prime u := by
      intro u hu
      have h' : 2≤u ∧ u.minFac=u ∧ powResidue n a bits ((n-1)/u)≠1 :=
        of_decide_eq_true (List.all_eq_true.mp hf u hu)
      exact Nat.prime_iff.mp (Nat.prime_def_minFac.mpr ⟨h'.1,h'.2.1⟩)
    have hmem : p∈fs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp) hpr (hfs.symm ▸ hd)
    have h' : 2≤p ∧ p.minFac=p ∧ powResidue n a bits ((n-1)/p)≠1 :=
      of_decide_eq_true (List.all_eq_true.mp hf p hmem)
    intro hw
    have hv := congrArg ZMod.val hw
    rw [convertPow _ ((Nat.div_le_self ..).trans_lt (by omega)),hone] at hv
    exact h'.2.2 hv

abbrev windowLucas := windowLucasWithBits 32

theorem windowLucas_prime {n a : ℕ} {fs : List ℕ} (h : windowLucas n a fs = true) : n.Prime :=
  windowLucasWithBits_prime h

abbrev PrimeWitness := ℕ × ℕ × List ℕ

def certifiedLucasWindow (a b : ℕ) (L : List PrimeWitness) : Bool :=
  L.all fun w => windowLucas w.1 w.2.1 w.2.2 && decide (a<w.1 ∧ w.1≤b)

theorem interval_count_of_lucas {a b : ℕ} {L : List PrimeWitness}
    (h : certifiedLucasWindow a b L = true) (hn : (L.map Prod.fst).IsChain (· < ·)) :
    L.length ≤ (slotPrimeInterval a b).length := by
  have hs : (L.map Prod.fst).toFinset ⊆ (slotPrimeInterval a b).toFinset := by
    intro p hp
    rw [List.mem_toFinset,List.mem_map] at hp
    obtain ⟨w,hw,rfl⟩ := hp
    rw [List.mem_toFinset,mem_slotPrimeInterval]
    have hh := List.all_eq_true.mp h w hw
    simp only [Bool.and_eq_true] at hh
    exact ⟨windowLucas_prime hh.1,of_decide_eq_true hh.2⟩
  have hp : (L.map Prod.fst).Pairwise (· < ·) := List.isChain_iff_pairwise.mp hn
  have he : (L.map Prod.fst).Nodup := hp.imp (fun e => e.ne)
  rw [← List.length_map (f:=Prod.fst) (as:=L),←List.toFinset_card_of_nodup he]
  exact (Finset.card_le_card hs).trans (List.toFinset_card_le _)

end TranslationTiling.FiniteCompiler.Packed.CommonEight
