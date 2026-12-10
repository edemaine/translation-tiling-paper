import TranslationTiling.Rails.ThinRigidity
import TranslationTiling.Rails.ThinRouting

/-! Two layers with one row per planar slot, followed by the vertical rail. -/

namespace TranslationTiling.Rails.Thin

open Compiler.Effective FourLayer
open scoped Classical
noncomputable section

def routingWidth (l : List Move) : ℕ := 2*l.length+2
def width (b : ℕ) (l : List Move) : ℕ := routingWidth l + b + 5
def depth (a : ℕ) : ℕ := a+5

abbrev startOf (a : ℕ) (l : List Move) (i : ℕ) :=
  stateAt a (firstRows a) l i

def row (a : ℕ) (s : List ℕ) (y : ℕ) : ℕ :=
  if y < 4 then 0 else s.getD (min (y-4) (a-1)) 0

def gate (a : ℕ) (s : List ℕ) (m : Move) (y z : ℕ) : ℕ :=
  if m.1 then
    if z=1 ∧ y<a+4 then m.2 else row a s y
  else if y<4 then 0 else
    let i := min (y-4) (a-1)
    if i=m.2 ∨ i=m.2+1 then s.getD (m.2 + if y=a+4 then 0 else z) 0
    else s.getD i 0

def railAt (a b k : ℕ) : ℕ := if 0<k ∧ k<b then a+k else 0

def railColumn (a b k : ℕ) (s : List ℕ) (y z : ℕ) : ℕ :=
  if z=0 then railAt a b k
  else if y=1 then railAt a b (k-1)
  else if y=0 ∨ y=2 then railAt a b (k-(k+y/2)%2)
  else row a s y

def palette (a b : ℕ) (p : List ℕ) (l : List Move) (x y z : ℕ) : ℕ :=
  if x < 2 then row a (firstRows a) y
  else if x < routingWidth l then
    if x%2=0 then gate a (startOf a l ((x-2)/2)) (l.getD ((x-2)/2) (false,0)) y z
    else row a (startOf a l (x/2)) y
  else if x = routingWidth l ∨ width b l-2 ≤ x then row a (lastRows a p) y
  else railColumn a b (x-(routingWidth l+1)) (lastRows a p) y z

def color (a b : ℕ) (p : List ℕ) (l : List Move) (v : Lattice 3) : ℕ :=
  palette a b p l (v 0).toNat (v 1).toNat (v 2).toNat

theorem row_active {a i : ℕ} (hi : i<a) (s : List ℕ) :
    row a s (4+i) = s.getD i 0 := by
  simp [row,show i≤a-1 by omega]

theorem row_top {a : ℕ} (ha : 0<a) (s : List ℕ) :
    row a s (a+4) = s.getD (a-1) 0 := by
  simp [row,show ¬a+4<4 by omega,show a+4-4 = a by omega,show a-1≤a by omega]

theorem normal_column (a b : ℕ) (p : List ℕ) (l : List Move)
    {i : ℕ} (hi : i≤l.length) (y z : ℕ) :
    palette a b p l (2*i+1) y z = row a (startOf a l i) y := by
  by_cases h : i=0
  · simp [h,palette]
  · have hx : ¬ 2*i+1<2 := by omega
    have hc : 2*i+1<routingWidth l := by unfold routingWidth; omega
    rw [palette,if_neg hx,if_pos hc,if_neg (by omega),show (2*i+1)/2=i by omega]

theorem gate_column (a b : ℕ) (p : List ℕ) (l : List Move)
    {i : ℕ} (hi : i<l.length) (y z : ℕ) :
    palette a b p l (2*i+2) y z = gate a (startOf a l i) (l.getD i (false,0)) y z := by
  rw [palette,if_neg (by omega),if_pos (by unfold routingWidth; omega),
    if_pos (by omega),show (2*i+2-2)/2=i by omega]

theorem collar_column (a b : ℕ) (p : List ℕ) (l : List Move)
    {x : ℕ} (hx : x=routingWidth l ∨ width b l-2≤x) (y z : ℕ) :
    palette a b p l x y z = row a (lastRows a p) y := by
  have hc : routingWidth l≤x := by unfold width at hx; omega
  rw [palette,if_neg (by unfold routingWidth at hc; omega),if_neg (by omega),if_pos hx]

theorem rail_column (a b : ℕ) (p : List ℕ) (l : List Move)
    {k : ℕ} (hk : k<b+2) (y z : ℕ) :
    palette a b p l (routingWidth l+1+k) y z = railColumn a b k (lastRows a p) y z := by
  rw [palette,if_neg (by unfold routingWidth; omega),if_neg (by omega),
    if_neg (by unfold width; omega),show routingWidth l+1+k-(routingWidth l+1)=k by omega]

private theorem first_high {a : ℕ} (ha : 0<a) : (firstRows a).getD (a-1) 0=0 := by
  rw [firstRows,get_tabulate (by omega),if_neg (by omega)]

theorem padded_zero (a b : ℕ) (p : List ℕ) (l : List Move) (ha : 0<a)
    (v : Lattice 3) (hv : Rect (scales (width b l) (depth a)) v)
    (hp : Padded (width b l) (depth a) v) : color a b p l (block v)=0 := by
  obtain ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩,⟨hz₀,hz₁⟩⟩ := rect_iff.mp hv
  let x := (v 0/2).toNat
  let y := (v 1/2).toNat
  let z := (v 2).toNat
  have hx : (x:ℤ)=v 0/2 := by dsimp [x]; omega
  have hy : (y:ℤ)=v 1/2 := by dsimp [y]; omega
  change palette a b p l x y z=0
  rcases hp with ⟨hx',hy'⟩|⟨hx',hy'⟩|⟨hx',hy'⟩
  · rw [palette,if_pos (by omega),row,if_pos (by omega)]
  · rw [collar_column a b p l (Or.inr (by omega)),row,if_pos (by omega)]
  · simp only [palette,if_pos (show x<2 by omega),row,if_neg (show ¬y<4 by
      unfold depth at hy'; omega)]
    have he : min (y-4) (a-1)=a-1 := by
      rw [Nat.min_eq_right]
      unfold depth at hy'
      omega
    rw [he,first_high ha]

theorem rail_label (a b i : ℕ) (hi : i<b) :
    railAt a b i = Rails.railLabel a i := by
  unfold railAt Rails.railLabel
  split_ifs <;> omega

@[fun_prop] theorem width_primrec : Primrec (fun z : ℕ × List Move => width z.1 z.2) := by
  unfold width routingWidth
  fun_prop

@[fun_prop] theorem depth_primrec : Primrec depth := by unfold depth; fun_prop

@[fun_prop] private theorem row_primrec :
    Primrec (fun z : ℕ × List ℕ × ℕ => row z.1 z.2.1 z.2.2) := by
  unfold row
  simp only [Nat.min_def]
  fun_prop

@[fun_prop] private theorem gate_primrec :
    Primrec (fun z : ℕ × List ℕ × Move × ℕ × ℕ => gate z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold gate
  simp only [Nat.min_def]
  fun_prop

@[fun_prop] private theorem railColumn_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ =>
      railColumn z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  unfold railColumn railAt
  fun_prop

abbrev PaletteInput := ℕ × ℕ × List ℕ × List Move

@[fun_prop] private theorem palette_primrec :
    Primrec (fun z : PaletteInput × ℕ × ℕ × ℕ =>
      palette z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold palette routingWidth
  fun_prop

@[fun_prop] theorem color_primrec :
    Primrec (fun z : PaletteInput × Lattice 3 =>
      color z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  unfold color
  exact palette_primrec.comp (show Primrec (fun z : PaletteInput × Lattice 3 =>
    (z.1,(z.2 0).toNat,(z.2 1).toNat,(z.2 2).toNat)) by fun_prop)

end
end TranslationTiling.Rails.Thin
