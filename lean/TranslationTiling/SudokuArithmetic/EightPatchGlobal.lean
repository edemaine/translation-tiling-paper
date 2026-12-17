import TranslationTiling.SudokuArithmetic.EightPatchLocal

namespace TranslationTiling.Sudoku.EightPatch
noncomputable section
set_option maxHeartbeats 4000000

theorem prefix_injective {p : Nat} (hp : p=5 ∨ p=7) :
    Function.Injective (fun i : Fin 4 => (position p i.val:ZMod p)) := by
  rcases hp with rfl|rfl <;> unfold Function.Injective <;> decide +kernel

theorem pair_positions {p : Nat} (hp : p=5 ∨ p=7) (k : Fin 2) :
    position p (right k).val = position p (left p k).val+p := by
  rcases hp with rfl|rfl <;> fin_cases k <;> rfl

variable {p : Nat} [Fact p.Prime]

private theorem extend (hp : p=5 ∨ p=7) (W : Board p) (hW : LineRule W)
    {A B C : ZMod p} (hb : B≠0) (t : Int)
    (hw : ∀ m, t≤m → m<t+4 → Agrees W A B C m) : Agrees W A B C (t+4) := by
  have hpair : Pairs W B t := by
    intro k i j _
    let z := A*(position p (left p k).val:ZMod p)+B*((t+i.val:Int):ZMod p)+C
    refine ⟨z,hw _ (by omega) (by omega) _,?_⟩
    have eq : A*(position p (right k).val:ZMod p)+B*((t+j.val:Int):ZMod p)+C =
        z+B*(j.val-i.val:ZMod p) := by
      dsimp [z]
      rw [pair_positions hp,Nat.cast_add,ZMod.natCast_self]
      push_cast; ring
    intro hn
    rw [← eq] at hn ⊢
    exact hw _ (by omega) (by omega) _ hn
  obtain ⟨a,b,c,hb',h⟩ := paired hp W hW t B hb hpair
  have hy := ArithmeticRule.four_residues_injective (p:=p) (by omega : 4≤p) t
  obtain ⟨rfl,rfl,rfl⟩ := NinePatch.overlap_unique _ _ (prefix_injective hp) hy A B C a b c
    (Or.inr (Or.inl hb)) (Or.inr (Or.inl hb')) (by
      intro i j hi hj
      let n : Fin 6 := ⟨i.val,by omega⟩
      exact (hw (t+j.val) (by omega) (by omega) n hi).symm.trans
        (h (t+j.val) (by omega) (by omega) n hj))
  exact h _ (by omega) (by omega)

private theorem forward (hp : p=5 ∨ p=7) (W : Board p) (hW : LineRule W)
    {A B C : ZMod p} (hb : B≠0) (hw : ∀ m, -2≤m → m<3 → Agrees W A B C m)
    (m : Int) (hm : 0≤m) : Agrees W A B C m := by
  have grow (k : Nat) : ∀ y : Int, -2≤y → y<3+k → Agrees W A B C y := by
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      intro y hy hk
      by_cases ht : y<3+k
      · exact ih _ hy ht
      · rw [show y=(k:Int)-1+4 by omega]
        exact extend hp W hW hb _ (fun z hz hz' => ih _ (by omega) (by omega))
  exact grow m.toNat m (by omega) (by omega)

/-- A patch at the two seeds, or at the origin of the next rescaled board,
determines a single global affine approximation. -/
theorem global_affine (hp : p=5 ∨ p=7) (W : Board p) (hW : LineRule W)
    (h : ∃ A B C : ZMod p, B≠0 ∧ ∀ m, -2≤m → m<3 → Agrees W A B C m) :
    ∃ A B C : ZMod p, B≠0 ∧ ∀ m, Agrees W A B C m := by
  obtain ⟨A,B,C,hb,hw⟩ := h
  refine ⟨A,B,C,hb,?_⟩
  intro m
  by_cases hm : 0≤m
  · exact forward hp W hW hb hw m hm
  let V : Board p := fun i y => W i (-y)
  have hv : LineRule V := by
    intro d e
    obtain ⟨a,b,hab,hv⟩ := hW (-d) (-e)
    exact ⟨a,b,hab,fun n y hy => hv n (-y) (by linear_combination -hy)⟩
  have back (y : Int) : Agrees V A (-B) C y ↔ Agrees W A B C (-y) := by
    simp only [Agrees,V,Int.cast_neg,neg_mul,mul_neg]
  have h' := forward hp V hv (neg_ne_zero.mpr hb)
    (fun y hy hy' => (back y).mpr (hw _ (by omega) (by omega))) (-m) (by omega)
  simpa only [neg_neg] using (back _).mp h'

end
end TranslationTiling.Sudoku.EightPatch
