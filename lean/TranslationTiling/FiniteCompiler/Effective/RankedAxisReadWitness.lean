import TranslationTiling.FiniteCompiler.Effective.RankedAxisDependence
import TranslationTiling.FiniteCompiler.Effective.RankedAxisQueries
import TranslationTiling.FiniteCompiler.FixedCycleTests

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

private theorem span_one {n : ℕ} [NeZero n] (x : ZMod n) : ∃ j : ℕ, j • (1 : ZMod n) = x :=
  ⟨x.val, by rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩

private theorem detect {M Y : Type*} [AddCommGroup M] (r : M) (f : M → Y)
    (hr : ∀ x, ∃ j : ℕ, j • r = x) (he : ∃ x y, f x ≠ f y) :
    ∃ x, f x ≠ f (x-r) := by
  let b : (⊤ : AddSubgroup M) := ⟨r,AddSubgroup.mem_top _⟩
  apply digitActive_generator_step b (fun x _ => hr x) f
  obtain ⟨x,y,hxy⟩ := he
  exact ⟨x,y,AddSubgroup.mem_top _,hxy⟩

theorem active_first_step {o : SharedCoordinates.Outputs s.layout}
    {i : WangSlot k m} {j : RankedAxis.Marker} {l : ℤ}
    (h : s.Active o i j l false) :
    ∃ u v, s.markerProfile o i j l u v ≠ s.markerProfile o i j l (u-1) v := by
  obtain ⟨u,w,v,hw⟩ := h
  obtain ⟨z,hz⟩ := detect 1 (fun z => s.markerProfile o i j l z v) span_one ⟨u,w,hw⟩
  exact ⟨z,v,hz⟩

theorem active_second_step {o : SharedCoordinates.Outputs s.layout}
    {i : WangSlot k m} {j : RankedAxis.Marker} {l : ℤ}
    (h : s.Active o i j l true) :
    ∃ u v, s.markerProfile o i j l u v ≠ s.markerProfile o i j l u (v-1) := by
  obtain ⟨u,w,v,hw⟩ := h
  obtain ⟨z,hz⟩ := detect 1 (s.markerProfile o i j l u) span_one ⟨w,v,hw⟩
  exact ⟨u,z,hz⟩

private theorem span_both (i : WangSlot k m) (x : ZMod (s.low i false) × ZMod (s.low i true)) :
    ∃ j : ℕ, j • ((1,1) : ZMod (s.low i false) × ZMod (s.low i true)) = x := by
  have hc : (s.low i false).Coprime (s.low i true) :=
    s.prime_coprime (i := .inl (i,.inl false)) (j := .inl (i,.inl true)) (by simp)
  let e := ZMod.chineseRemainder hc
  let y := e.symm x
  let : NeZero (s.low i false*s.low i true) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have he := (map_natCast e y.val).symm.trans (congrArg e (ZMod.natCast_zmod_val y))
  rw [e.apply_symm_apply] at he
  refine ⟨y.val,?_⟩
  apply Prod.ext
  · change y.val • (1 : ZMod (s.low i false)) = x.1
    rw [nsmul_eq_mul,mul_one]
    exact congrArg Prod.fst he
  · change y.val • (1 : ZMod (s.low i true)) = x.2
    rw [nsmul_eq_mul,mul_one]
    exact congrArg Prod.snd he

theorem active_both_step {o : SharedCoordinates.Outputs s.layout}
    {i : WangSlot k m} {j : RankedAxis.Marker} {l : ℤ}
    (h : s.Active o i j l false ∨ s.Active o i j l true) :
    ∃ u v, s.markerProfile o i j l u v ≠ s.markerProfile o i j l (u-1) (v-1) := by
  let f (z : ZMod (s.low i false) × ZMod (s.low i true)) :=
    s.markerProfile o i j l z.1 z.2
  have he : ∃ x y, f x ≠ f y := by
    rcases h with ⟨u,w,v,h⟩ | ⟨u,w,v,h⟩
    · exact ⟨(u,v),(w,v),h⟩
    · exact ⟨(u,w),(u,v),h⟩
  obtain ⟨⟨u,v⟩,hh⟩ := detect (1,1) f (s.span_both i) he
  exact ⟨u,v,hh⟩

/-- A long-read witness changes both observed values. Independence from the
opposite axes lets the witness coordinates be combined in a single slot. -/
theorem active_long_step {o : SharedCoordinates.Outputs s.layout} (hd : s.MarkerDepends o)
    {i : WangSlot k m} {c : Fin 2} {j : Fin 3} {l : ℤ}
    (hC : s.Active o i (RankedAxis.dedicated c) l false)
    (hL : s.Active o i (RankedAxis.flexible j) l true)
    (hE : ¬ s.Active o i (RankedAxis.flexible j) l false) :
    ∃ u v,
      s.markerProfile o i (RankedAxis.dedicated c) l u v ≠
        s.markerProfile o i (RankedAxis.dedicated c) l (u-1) (v-1) ∧
      s.markerProfile o i (RankedAxis.flexible j) l u v ≠
        s.markerProfile o i (RankedAxis.flexible j) l (u-1) (v-1) := by
  obtain ⟨u,vC,hc⟩ := s.active_first_step hC
  obtain ⟨uL,v,hl⟩ := s.active_second_step hL
  have hj : (RankedAxis.dedicated c).val < 2 := c.isLt
  refine ⟨u,v,?_,?_⟩
  · rw [s.dedicated_independent o hd i _ hj l u v vC,
      s.dedicated_independent o hd i _ hj l (u-1) (v-1) vC]
    exact hc
  · rw [s.inactive_first hE u uL v,s.inactive_first hE (u-1) uL (v-1)]
    exact hl

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
