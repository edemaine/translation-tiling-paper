import TranslationTiling.SudokuArithmetic.EightPatchField

namespace TranslationTiling.Sudoku.EightPatch
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

def LineRule {p : Nat} (W : Fin 8 → Int → (ZMod p)ˣ) : Prop :=
  ∀ d e : Int, ∃ a b : ZMod p, (a≠0 ∨ b≠0) ∧ ∀ n,
    a*(position p n.val:ZMod p)+b≠0 →
      (W n (d*(position p n.val:Int)+e)).val=a*(position p n.val:ZMod p)+b

theorem global_affine {p : Nat} [Fact p.Prime] (hp : p=5 ∨ p=7)
    (W : Fin 8 → Int → (ZMod p)ˣ) (hW : LineRule W) :
    ∃ A B C : ZMod p, (A≠0 ∨ B≠0 ∨ C≠0) ∧ ∀ n (m : Int),
      A*(position p n.val:ZMod p)+B*(m:ZMod p)+C≠0 →
        (W n m).val=A*(position p n.val:ZMod p)+B*(m:ZMod p)+C := by
  have hlarge : 4≤p := by rcases hp with rfl|rfl <;> decide
  have hx : Function.Injective (fun i : Fin 4 => (position p i.val:ZMod p)) := by
    intro i j he
    have hmax : ∀ k : Fin 4, position 0 k.val ≤ 4 := by decide +kernel
    have hlt (k : Fin 4) : position p k.val < p := by
      have h := hmax k
      change position p k.val ≤ 4 at h
      omega
    have hnat := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (hlt i),ZMod.val_natCast_of_lt (hlt j)] at hnat
    exact (by decide +kernel : ∀ a b : Fin 4, position 0 a.val = position 0 b.val → a = b)
      i j hnat
  obtain ⟨abc,hn,h⟩ := NinePatch.glue_patches_of_width (by decide) (by decide : 5 ≤ 5)
    (fun n : Fin 8 => (position p n.val:ZMod p)) (fun m : Int => (m:ZMod p)) hx
    (fun t => ArithmeticRule.four_residues_injective hlarge t) (fun n m => (W n m).val) (by
      intro t
      let V : Nat → Nat → ZMod p := fun n y => if hn : n<8 then (W ⟨n,hn⟩ (t-2+y)).val else 1
      have hV : ∀ n<8, ∀ y<9, V n y≠0 := by
        intro n hn y _
        simpa only [V,dif_pos hn] using Units.ne_zero (W ⟨n,hn⟩ (t-2+y))
      have hl : PatchLines V := by
        intro i _
        let l := lineAt p i
        obtain ⟨a,b,hab,hm⟩ := hW l.1 (t-2+l.2)
        refine ⟨a,b,hab,?_⟩
        intro n y hny hv
        have he := entries_spec hny
        have htime : (t-2+y:Int)=l.1*(position p n:Int)+(t-2+l.2) := by
          have hyy := he.2.2
          change (y:Int)=l.1*(position p n:Int)+l.2 at hyy
          omega
        simpa only [V,dif_pos he.1,htime] using hm ⟨n,he.1⟩ hv
      obtain ⟨A,B,C,hn,ha⟩ := field_patch hp V hV hl
      refine ⟨(A,B,C-B*((t-2:Int):ZMod p)),?_,?_⟩
      · by_contra hz
        push Not at hz
        change A=0 ∧ B=0 ∧ C-B*((t-2:Int):ZMod p)=0 at hz
        rcases hn with ha|hb|hc
        · exact ha hz.1
        · exact hb hz.2.1
        · exact hc (by simpa [hz.2.1] using hz.2.2)
      · intro n m htm hmt hv
        let y := (m-t+2).toNat
        have hy : y<7 := by dsimp [y]; omega
        have he : (t-2+y:Int)=m := by dsimp [y]; omega
        have hform : A*(position p n.val:ZMod p)+B*(y:ZMod p)+C=
            A*(position p n.val:ZMod p)+B*(m:ZMod p)+(C-B*((t-2:Int):ZMod p)) := by
          have hcast := congrArg (fun z : Int => (z:ZMod p)) he
          push_cast at hcast ⊢
          linear_combination B*hcast
        have hh := ha n.val n.isLt y (by dsimp [y]; omega) hy (by rwa [hform])
        simpa only [V,dif_pos n.isLt,he,hform] using hh)
  exact ⟨abc.1,abc.2.1,abc.2.2,hn,h⟩

end
end TranslationTiling.Sudoku.EightPatch
