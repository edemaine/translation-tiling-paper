import TranslationTiling.FiniteCompiler.ShearedCyclicTile

namespace TranslationTiling.FiniteCompiler.Effective

open Compiler Compiler.Effective
open scoped Classical
noncomputable section

theorem stack_hasForwardColumnMultiple (four : Bool) (N P : ℕ) (Fs : List CyclicTile) (c : PartitionCertificate)
    (hc : PartitionValid (Fs.length-1) P c) (hcop : Nat.Coprime N c.1)
    (hN : 0<N) (i : Fin Fs.length) (R : ℕ) (hR : 0<R)
    (hr : ReservesWith four c i.val R)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N)∈
      cyclicTileSet N (Fs.getD i.val [])) :
    ∀ z : ℕ, ∃ v : ℕ, z≤v ∧ v≤z+reserveStride four*R ∧ R∣v ∧
      ((0:Plane),(v:ZMod (N*c.1)))∈cyclicTileSet (N*c.1) (stackCodes (N,c,Fs)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero c.1 := ⟨hc.1.ne_zero⟩
  intro z
  let q := c.1
  let stride := reserveStride four
  have hs : 0<stride := by cases four <;> decide
  let j := z/R+1
  let r := j%q
  let next := stride*((r+stride-1)/stride)
  have hq : 0<q := hc.1.pos
  have hrq : r<q := Nat.mod_lt _ hq
  have hn : r≤next ∧ next≤r+stride-1 := by cases four <;> simp [next,stride,reserveStride] <;> omega
  let t := if next<q then next else q
  have ht : r≤t ∧ t≤r+stride-1 := by dsimp only [t]; split <;> omega
  let k := q*(j/q)+t
  have hk : j≤k ∧ k≤j+stride-1 := by
    have hh : r+q*(j/q)=j := Nat.mod_add_div _ _
    dsimp only [k]
    omega
  have hkr : ∃ l< (q+stride-1)/stride, (k:ZMod q)=((stride*l:ℕ):ZMod q) := by
    unfold k t
    push_cast
    simp only [ZMod.natCast_self,zero_mul,zero_add]
    split
    · rename_i hh
      refine ⟨(r+stride-1)/stride,?_ ,by simp [next,Nat.cast_mul]⟩
      cases four <;> simp [next,stride,reserveStride] at hh ⊢ <;> omega
    · exact ⟨0,by cases four <;> simp [stride,reserveStride] <;> omega,by simp⟩
  refine ⟨R*k,?_,?_,dvd_mul_right R k,?_⟩
  · have h := Nat.mul_le_mul_left R hk.1
    have h' := Nat.mod_add_div z R
    have hz := Nat.mod_lt z hR
    dsimp only [j] at h
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  · calc
      R*k ≤ R*(j+stride-1) := Nat.mul_le_mul_left _ hk.2
      _ = R*(z/R)+stride*R := by
        have hj' : j+stride-1=z/R+stride := by
          change z/R+1+stride-1=z/R+stride
          rw [Nat.add_right_comm,Nat.add_sub_cancel]
        rw [hj',Nat.mul_add,Nat.mul_comm R stride]
      _ ≤ z+stride*R := Nat.add_le_add_right (Nat.mul_div_le z R) _
  · obtain ⟨l,hl,he⟩ := hkr
    rw [stackCodes_correct hcop c.2 Fs]
    let e := ZMod.chineseRemainder hcop
    have hval : ((R*k:ℕ):ZMod q)=((R*(stride*l):ℕ):ZMod q) := by simp only [Nat.cast_mul,he]
    refine Finset.mem_image.mpr
      ⟨(((0:Plane),((R*k:ℕ):ZMod N)),((R*k:ℕ):ZMod q)),?_,?_⟩
    · apply Stacking.mem_stack.mpr
      refine ⟨i,?_,?_⟩
      · exact_mod_cast hker k
      · simp only [stackParts,Finset.mem_filter,Finset.mem_univ,true_and,hval,ZMod.val_natCast]
        exact hr l (List.mem_range.mpr hl)
    · have h : e.symm (((R*k:ℕ):ZMod N),((R*k:ℕ):ZMod q)) =
          ((R*k:ℕ):ZMod (N*q)) := by
        apply e.symm_apply_eq.mpr
        rw [map_natCast]
        rfl
      exact Prod.ext (rfl : (0:Plane)=0) h


theorem stack_mem_preserves_residue {N P : ℕ} (Fs : List CyclicTile) (c : PartitionCertificate)
    (hc : PartitionValid (Fs.length-1) P c) (hcop : Nat.Coprime N c.1) (hN : 0<N)
    {f : CyclicPoint} (hf : f∈stackCodes (N,c,Fs)) :
    ∃ A∈Fs, ∃ g∈A, f.1=g.1 ∧ f.2≡g.2 [MOD N] := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero c.1 := ⟨hc.1.ne_zero⟩
  obtain ⟨i,hi,g,hg,j,_,rfl⟩ := by
    simpa only [stackCodes,List.mem_flatMap,List.mem_map,List.mem_range] using hf
  refine ⟨Fs.getD i [],?_,g,hg,rfl,?_⟩
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  · have he := (ZMod.chineseRemainder hcop).apply_symm_apply ((g.2:ZMod N),(j:ZMod c.1))
    rw [← ZMod.natCast_zmod_val ((ZMod.chineseRemainder hcop).symm _),
      ← mergeResidues_correct hcop, map_natCast] at he
    have hv := congrArg (fun z : ZMod N × ZMod c.1 => z.1.val) he
    change (mergeResidues N c.1 g.2 j : ZMod N).val = (g.2 : ZMod N).val at hv
    simpa only [ZMod.val_natCast,Nat.ModEq] using hv

end
end TranslationTiling.FiniteCompiler.Effective
