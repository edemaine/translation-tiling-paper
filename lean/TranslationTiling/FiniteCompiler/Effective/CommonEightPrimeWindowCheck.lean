import TranslationTiling.FiniteCompiler.Effective.CommonSlotPrimeWindow
import Mathlib.Data.List.Chain

namespace TranslationTiling.FiniteCompiler.Packed.CommonEight

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def certified (a b : ℕ) (L : List ℕ) : Bool :=
  L.all fun n => decide ((2 ≤ n ∧ n.minFac = n) ∧ a < n ∧ n ≤ b)

theorem mem_certified {a b : ℕ} {L : List ℕ} {p : ℕ}
    (h : certified a b L = true) (hp : p ∈ L) : p.Prime ∧ a<p ∧ p≤b := by
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true (List.all_eq_true.mp h p hp)
  exact ⟨Nat.prime_def_minFac.mpr h₀,h₁⟩

theorem interval_count_of_certified {a b : ℕ} {L : List ℕ}
    (h : certified a b L = true) (hn : L.IsChain (· < ·)) :
    L.length ≤ (slotPrimeInterval a b).length := by
  have hs : L.toFinset ⊆ (slotPrimeInterval a b).toFinset := by
    intro p hp
    rw [List.mem_toFinset, mem_slotPrimeInterval]
    exact mem_certified h (List.mem_toFinset.mp hp)
  have hp : L.Pairwise (· < ·) := List.isChain_iff_pairwise.mp hn
  have he : L.Nodup := hp.imp (fun e => e.ne)
  rw [← List.toFinset_card_of_nodup he]
  exact (Finset.card_le_card hs).trans (List.toFinset_card_le _)

theorem interval_count_append {a b c u v : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u ≤ (slotPrimeInterval a b).length)
    (hv : v ≤ (slotPrimeInterval b c).length) :
    u+v ≤ (slotPrimeInterval a c).length := by
  simp only [slotPrimeInterval_length] at hu hv ⊢
  have h₁ := Nat.monotone_primeCounting hab
  have h₂ := Nat.monotone_primeCounting hbc
  omega

end TranslationTiling.FiniteCompiler.Packed.CommonEight
