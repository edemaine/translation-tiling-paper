import TranslationTiling.FiniteCompiler.FixedCycleTests

namespace TranslationTiling.FiniteCompiler.RankedAxis

section
variable {t : ℕ} [NeZero t]
variable {Y H : ZMod t → Type*}
variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (H i)]
variable [∀ i, Fintype (Y i)] [∀ i, Fintype (H i)]

private theorem cyclic_update_bijective
    (f : ∀ i : ZMod t, Y (i - 1) → Y i)
    (h : ∃ j : ZMod t, ∀ y, f j y = f j 0) :
    Function.Bijective (fun v : ∀ i, Y i => fun i => v i + f i (v (i-1))) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  obtain ⟨j,hj⟩ := h
  have heq (i : ZMod t) : x i + f i (x (i-1)) = y i + f i (y (i-1)) := congrFun he i
  have hsame : x j = y j := by
    have hz := heq j
    rw [hj (x (j-1)),hj (y (j-1))] at hz
    exact add_right_cancel hz
  have hstep (i : ZMod t) (hi : x (i-1) = y (i-1)) : x i = y i := by
    have hz := heq i
    rw [hi] at hz
    exact add_right_cancel hz
  let P (i : ZMod t) := x i = y i
  have hiter (n : ℕ) : P (j + (n : ZMod t)) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,add_zero] using hsame
    | succ n ih =>
      have h : P (j + ((n+1 : ℕ) : ZMod t) - 1) := by
        rw [Nat.cast_add,Nat.cast_one,← add_assoc,add_sub_cancel_right]
        exact ih
      exact hstep _ h
  funext i
  have h := hiter (i-j).val
  rw [ZMod.natCast_zmod_val,show j+(i-j)=i by abel] at h
  exact h

/-- Eliminating the first read of a block leaves one variable per edge of the
outer cycle. A block with a constant outgoing response breaks that cycle. -/
theorem block_guard_bijective
    (head : ∀ i : ZMod t, Y (i-1) → H i)
    (tail : ∀ i : ZMod t, Y (i-1) → H i → Y i)
    (h : ∃ j : ZMod t, ∀ b y, tail j y (b - head j y) = tail j 0 (b - head j 0)) :
    Function.Bijective (fun v : (∀ i, Y i) × (∀ i, H i) =>
      ((fun i => v.1 i + tail i (v.1 (i-1)) (v.2 i)),
       (fun i => v.2 i + head i (v.1 (i-1))))) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  let b (i : ZMod t) := x.2 i + head i (x.1 (i-1))
  have hy (i : ZMod t) : y.2 i + head i (y.1 (i-1)) = b i :=
    (congrFun (congrArg Prod.snd he) i).symm
  have hx (i : ZMod t) : x.2 i = b i - head i (x.1 (i-1)) :=
    (eq_sub_iff_add_eq).mpr rfl
  have hy' (i : ZMod t) : y.2 i = b i - head i (y.1 (i-1)) :=
    (eq_sub_iff_add_eq).mpr (hy i)
  let f (i : ZMod t) (u : Y (i-1)) := tail i u (b i-head i u)
  have hf : ∃ j : ZMod t, ∀ u, f j u = f j 0 := by
    obtain ⟨j,hj⟩ := h
    exact ⟨j, hj (b j)⟩
  have hxy : x.1 = y.1 := (cyclic_update_bijective f hf).1 (by
    funext i
    have hz := congrFun (congrArg Prod.fst he) i
    change x.1 i + tail i (x.1 (i-1)) (x.2 i) = y.1 i + tail i (y.1 (i-1)) (y.2 i) at hz
    rw [hx i,hy' i] at hz
    exact hz)
  refine Prod.ext hxy (funext fun i => ?_)
  rw [hx i,hy' i,hxy]

/-- When every read can change after a unit step, the differences at those
witnesses are a nonzero vector triggering all the required moves. -/
theorem block_guard_collision
    (head : ∀ i : ZMod t, Y (i-1) → H i)
    (tail : ∀ i : ZMod t, Y (i-1) → H i → Y i)
    (a : ∀ i : ZMod t, Y i) (b : ∀ i : ZMod t, H i)
    (ha : ∀ i, a i ≠ 0)
    (he : ∀ i, a i = tail i 0 0 - tail i (a (i-1)) (b i))
    (hh : ∀ i, b i = head i 0 - head i (a (i-1))) :
    ¬ Function.Injective (fun v : (∀ i, Y i) × (∀ i, H i) =>
      ((fun i => v.1 i + tail i (v.1 (i-1)) (v.2 i)),
       (fun i => v.2 i + head i (v.1 (i-1))))) := by
  intro hinj
  have h := hinj (a₁ := (a,b)) (a₂ := (0,0)) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact ha 0 (congrFun (congrArg Prod.fst h) 0)
  · change a i + tail i (a (i-1)) (b i) = 0 + tail i 0 0
    rw [zero_add, ← eq_sub_iff_add_eq]
    exact he i
  · change b i + head i (a (i-1)) = 0 + head i 0
    rw [zero_add, ← eq_sub_iff_add_eq]
    exact hh i

theorem block_break_of_constant_exit
    {A B C : Type*} [Zero A] [AddCommGroup B]
    (head : A → B) (tail : A → B → C) (h : ∀ a b, tail a b = tail 0 0) :
    ∀ b a, tail a (b-head a) = tail 0 (b-head 0) :=
  fun b a => (h a (b-head a)).trans (h 0 (b-head 0)).symm

theorem block_break_of_independent_reads
    {A B C : Type*} [Zero A] [AddCommGroup B]
    (head : A → B) (tail : A → B → C)
    (hh : ∀ a, head a = head 0)
    (ht : ∀ a b, tail a b = tail 0 b) :
    ∀ b a, tail a (b-head a) = tail 0 (b-head 0) := by
  intro b a
  rw [hh a,ht a]


end
end TranslationTiling.FiniteCompiler.RankedAxis
