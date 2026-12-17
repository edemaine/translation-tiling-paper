import TranslationTiling.SudokuArithmetic.EightPatchField
import TranslationTiling.SudokuArithmetic.EightPatchCertificate5
import TranslationTiling.SudokuArithmetic.EightPatchCertificate7
import TranslationTiling.SudokuArithmetic.EightPatchSeed5
import TranslationTiling.SudokuArithmetic.EightPatchSeed7

namespace TranslationTiling.Sudoku.EightPatch
open Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 4000000

abbrev Board (p : Nat) := Fin 6 → Int → (ZMod p)ˣ
variable {p : Nat}

def LineRule (W : Board p) : Prop :=
  ∀ d e : Int, ∃ a b : ZMod p, (a≠0 ∨ b≠0) ∧ ∀ n (y : Int), 6*y=d*(position p n.val:Int)+e →
    a*(position p n.val:ZMod p)+b≠0 →
      (W n y).val=a*(position p n.val:ZMod p)+b

def Seeds (W : Board p) : Prop :=
  ∀ t : Fin 2, (W 0 t.val).val.val ∈ allowed p t.val ∧
    ∀ a : ZMod p, a≠0 → ∃ j : Fin 3,
      (W ⟨j.val+1,by omega⟩ t.val).val ≠ a*(position p (j.val+1):ZMod p)

def left (p : Nat) (k : Fin 2) : Fin 6 := ⟨pairCol p k.val, by unfold pairCol; split_ifs <;> decide⟩
def right (k : Fin 2) : Fin 6 := ⟨4+k.val,by omega⟩

def Pairs (W : Board p) (B : ZMod p) (t : Int) : Prop :=
  ∀ k : Fin 2, ∀ i j : Fin 4, i≠j → ∃ z : ZMod p,
    (z≠0 → (W (left p k) (t+i.val)).val=z) ∧
    (z+B*(j.val-i.val:ZMod p)≠0 → (W (right k) (t+j.val)).val=z+B*(j.val-i.val:ZMod p))

def Agrees (W : Board p) (A B C : ZMod p) (m : Int) : Prop :=
  ∀ n, A*(position p n.val:ZMod p)+B*(m:ZMod p)+C≠0 →
    (W n m).val=A*(position p n.val:ZMod p)+B*(m:ZMod p)+C

variable [Fact p.Prime]
def window (W : Board p) (t : Int) (u : ZMod p) (n y : Nat) : ZMod p :=
  if hn : n<6 then u*(W ⟨n,hn⟩ (t-7+y)).val else 1

theorem classify {extra : Sat.Fmla} (hu : Sat.Fmla.proof (formula p extra) [])
    (W : Board p) (hW : LineRule W) (t : Int) (u : ZMod p) (hne : u≠0)
    (he : (evalPatch (window W t u)).satisfies_fmla extra) :
    ∃ A B C : ZMod p, B≠0 ∧ ∀ m, t≤m → m<t+5 → Agrees W A B C m := by
  have hl : PatchLines (window W t u) := by
    intro i _
    let l := lineAt p i
    obtain ⟨a,b,hab,hm⟩ := hW l.1 (6*(t-7)+l.2)
    refine ⟨u*a,u*b,hab.imp (mul_ne_zero hne) (mul_ne_zero hne),?_⟩
    intro n y hny hv
    have he := entries_spec hny
    have ht : 6*(t-7+y:Int)=l.1*(position p n:Int)+(6*(t-7)+l.2) := by
      have h := he.2.2
      change 6*(y:Int)=l.1*(position p n:Int)+l.2 at h
      omega
    rw [mul_assoc,← mul_add] at hv ⊢
    simpa only [window,dite_eq_left he.1] using congrArg (u*·) (hm ⟨n,he.1⟩ _ ht (right_ne_zero_of_mul hv))
  obtain ⟨a,b,c,hb,ha⟩ := field_patch hu (window W t u) (by
    intro n hn y _
    simpa only [window,dite_eq_left hn] using mul_ne_zero hne (Units.ne_zero (W ⟨n,hn⟩ (t-7+y)))) he hl
  refine ⟨u⁻¹*a,u⁻¹*b,u⁻¹*(c-b*((t-7:Int):ZMod p)),mul_ne_zero (inv_ne_zero hne) hb,?_⟩
  intro m htm hmt n hv
  let y := (m-t+7).toNat
  have hy : y<12 := by dsimp [y]; omega
  have htime : (t-7+y:Int)=m := by dsimp [y]; omega
  have eq : u⁻¹*a*(position p n.val:ZMod p)+u⁻¹*b*(m:ZMod p)+u⁻¹*(c-b*((t-7:Int):ZMod p)) =
      u⁻¹*(a*(position p n.val:ZMod p)+b*(y:ZMod p)+c) := by
    rw [← htime]; push_cast; ring
  rw [eq] at hv ⊢
  have hh := ha n.val n.isLt y (by dsimp [y]; omega) hy (right_ne_zero_of_mul hv)
  simp only [window,dite_eq_left n.isLt,htime] at hh
  rw [← hh,inv_mul_cancel_left₀ hne]

theorem paired (hp : p=5 ∨ p=7) (W : Board p) (hW : LineRule W)
    (t : Int) (u : ZMod p) (hne : u≠0) (h : Pairs W u t) :
    ∃ A B C : ZMod p, B≠0 ∧ ∀ m, t≤m → m<t+5 → Agrees W A B C m := by
  have hu : Sat.Fmla.proof (formula p (pairTests p)) [] := by
    rcases hp with rfl|rfl
    · exact patch5_unsat
    · exact patch7_unsat
  apply classify hu W hW t u⁻¹ (inv_ne_zero hne)
  constructor
  intro c hc
  simp only [pairTests,List.mem_flatMap,List.mem_range] at hc
  obtain ⟨k,hk,i,hi,j,hj,v,hv,hc⟩ := hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hw,hbad⟩ := List.mem_filter.mp hw
  have hw := List.mem_range.mp hw
  intro hl hr
  let K : Fin 2 := ⟨k,hk⟩
  let I : Fin 4 := ⟨i,hi⟩
  let J : Fin 4 := ⟨j,hj⟩
  have hn : I≠J := by
    intro he
    have hij : i=j := congrArg Fin.val he
    simp [compatible,hij] at hbad
  obtain ⟨z,hz,hz'⟩ := h K I J hn
  have read (n : Fin 6) (a b : Nat) (ha : a<4) (hb : b<p)
      (hh : evalPatch (window W t u⁻¹) (cell p n.val (7+a) b)) :
      (u⁻¹*(W n (t+a)).val).val=b := by
    have hx := (assignment_cell (fun n y => (window W t u⁻¹ n y).val) n.isLt (by omega : 7+a<19) hb).mp hh
    simpa only [window,dite_eq_left n.isLt,show t-7+((7+a:Nat):Int)=t+a by omega] using hx
  have h1 := read (left p K) i v hi hv hl
  have h2 := read (right K) j w hj hw hr
  have hx : (u⁻¹*z).val=0 ∨ (u⁻¹*z).val=v := by
    by_cases h0 : z=0
    · simp [h0]
    · exact Or.inr (by rw [← hz h0]; exact h1)
  have hy : (u⁻¹*z+(j-i:ZMod p)).val=0 ∨ (u⁻¹*z+(j-i:ZMod p)).val=w := by
    rw [show u⁻¹*z+(j-i:ZMod p)=u⁻¹*(z+u*(j-i:ZMod p)) by rw [mul_add,inv_mul_cancel_left₀ hne]]
    by_cases h0 : z+u*(j-i:ZMod p)=0
    · simp [h0]
    · exact Or.inr (by rw [← hz' h0]; exact h2)
  have hcast : (u⁻¹*z+(j-i:ZMod p)).val=((u⁻¹*z).val+j+p-i)%p := by
    have hi' : i≤p := by omega
    rw [← ZMod.val_natCast, Nat.cast_sub (by omega : i≤(u⁻¹*z).val+j+p)]
    simp [add_sub_assoc]
  rw [hcast] at hy
  have ok : compatible p i j v w = true := by
    simp only [compatible,Bool.or_eq_true,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq]
    exact Or.inr ⟨_,ZMod.val_lt (u⁻¹*z),hx,hy⟩
  simp [ok] at hbad

theorem start (hp : p=5 ∨ p=7) (W : Board p) (hW : LineRule W)
    (hs : Seeds W) (ha : ∀ m, EightPartialWord.IsArithmetic p (fun n => W n m)) :
    ∃ A B C : ZMod p, B≠0 ∧ ∀ m, -2≤m → m<3 → Agrees W A B C m := by
  have hu : Sat.Fmla.proof (formula p (initial p)) [] := by
    rcases hp with rfl|rfl
    · exact seed5_unsat
    · exact seed7_unsat
  apply classify hu W hW (-2) 1 one_ne_zero
  have read (i y v : Nat) (hi : i<6) (hy : y<19) (hv : v<p) :
      evalPatch (window W (-2) 1) (cell p i y v) ↔ (W ⟨i,hi⟩ (-9+y)).val.val=v := by
    simpa only [evalPatch,window,dite_eq_left hi,one_mul,show (-2:Int)-7= -9 by decide] using
      assignment_cell (fun n y => (window W (-2) 1 n y).val) hi hy hv
  constructor
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp hc
    have ht := List.mem_range.mp ht
    obtain ⟨hz,htr⟩ := hs ⟨t,ht⟩
    have he : (-9:Int)+((9+t:Nat):Int)=(t:Int) := by omega
    apply (satisfies_iff _ _).mpr
    rcases List.mem_append.mp hc with hc|hc
    · obtain rfl := List.mem_singleton.mp hc
      refine ⟨_,List.mem_map.mpr ⟨_,hz,rfl⟩,?_⟩
      simp only [Sat.Valuation.neg,not_not]
      apply (read 0 (9+t) _ (by decide) (by omega) (ZMod.val_lt _)).mpr
      rw [he]; rfl
    · obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hc
      have ha' := List.mem_range.mp ha'
      have hne : ((↑(a+1:Nat)):ZMod p)≠0 := by
        simp only [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,
          Nat.mod_eq_of_lt (by omega : a+1<p)]
        omega
      obtain ⟨i,hi⟩ := htr _ hne
      refine ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,?_⟩
      intro h
      have hm := (read (i.val+1) (9+t) _ (by omega) (by omega)
        (Nat.mod_lt _ (by omega : 0<p))).mp h
      rw [he] at hm
      apply hi
      simpa only [ZMod.natCast_zmod_val,ZMod.natCast_mod,Nat.cast_mul] using
        congrArg (fun x : Nat => (x:ZMod p)) hm
  · unfold horizontal at hc
    let codes := if p=5 then EightPartialWord.codes5 else EightPartialWord.codes7
    have hprime : p.Prime := by rcases hp with rfl|rfl <;> decide
    have hcover : (if p=5 then EightPartialWord.cover5 else EightPartialWord.cover7) =
        codes.map (EightPartialWord.decode p) := by rcases hp with rfl|rfl <;> rfl
    have hsafe : (codes.map (EightPartialWord.decode p)).all
        (fun pat => (EightPartialWord.legal p).all (EightPartialWord.clashes pat)) = true := by
      rcases hp with rfl|rfl
      · exact EightPartialWord.cover5_safe
      · exact EightPartialWord.cover7_safe
    rw [hcover] at hc
    obtain ⟨y,hy,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨pat,hpat,rfl⟩ := List.mem_map.mp hc
    have hh := EightPartialWord.avoids_of_safe hprime hsafe _ (ha (-9+y)) pat hpat
    unfold EightPartialWord.Matches at hh
    push Not at hh
    obtain ⟨iv,hiv,hne⟩ := hh
    have hbd := EightPartialWord.pattern_bounds hprime codes pat (List.mem_append_left _ hpat) iv hiv
    apply (satisfies_iff _ _).mpr
    refine ⟨_,List.mem_map.mpr ⟨iv,hiv,rfl⟩,?_⟩
    intro h
    apply hne
    simpa only [EightPartialWord.values,dite_eq_left hbd.1] using
      (read iv.1 y iv.2 hbd.1 (List.mem_range.mp hy) hbd.2.2).mp h

end
end TranslationTiling.Sudoku.EightPatch
