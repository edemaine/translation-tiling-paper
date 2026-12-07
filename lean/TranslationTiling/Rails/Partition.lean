import TranslationTiling.FourLayer.Partition
import TranslationTiling.FourLayer.Rectangle

/-! Two layers suffice for the planar boundary matchings and the vertical rail. -/
namespace TranslationTiling.Rails
open scoped Classical
noncomputable section

def lengthX (a b : ℕ) := 3*a+b+6
def lengthY (a : ℕ) := 2*a+5
def widths (a b : ℕ) : Fin 3→ℕ := ![lengthX a b,lengthY a,2]
def Box (a b : ℕ) (v : Lattice 3) : Prop :=
  0≤v 0 ∧ v 0 < (lengthX a b:ℤ) ∧ 0≤v 1 ∧ v 1 < (lengthY a:ℤ) ∧ 0≤v 2 ∧ v 2≤1

def railLabel (a i : ℕ) := if i=0 then 0 else a+i

def rail (a b : ℕ) (x z : ℤ) : ℕ :=
  let i := x-3*a-3-z
  if 0 < i ∧ i < (b:ℤ) then a+i.toNat else 0

def planar (a : ℕ) (p : ℕ → ℕ) (y : ℤ) (right : Bool) : ℕ :=
  if 4 ≤ y ∧ y < (a:ℤ)+4 then (y-4).toNat
  else if (a:ℤ)+4 ≤ y ∧ y < 2*(a:ℤ)+4 then
    if right then p (y-a-4).toNat else (y-a-4).toNat
  else 0

/-- The two planar row bands meet the fixed columns on the left.
On the right, two checkerboard rows join the lower rail to its shifted upper port. -/
def palette (a b : ℕ) (p q : ℕ → ℕ) (x y z : ℤ) : ℕ :=
  if x < 3*(a:ℤ)+2 then
    if z=0 then planar a p y (decide ((a:ℤ)+2≤x))
    else if x < 2 then 0
    else if x < 2*(a:ℤ)+2 then (x-2).toNat % a
    else if y < (a:ℤ)+4 then (x-2*a-2).toNat else q (x-2*a-2).toNat
  else if x = 3*(a:ℤ)+2 ∨ x=(lengthX a b:ℤ)-1 then planar a p y true
  else if z=0 then rail a b x 0
  else if y=1 then rail a b x 1
  else if y=0 ∨ y=2 then rail a b x ((x-3*a-3+y/2)%2)
  else planar a p y true

def color (a b : ℕ) [NeZero a] (p q : Equiv.Perm (Fin a)) (v : Lattice 3) : ℕ :=
  palette a b (fun i => (p ⟨i%a,Nat.mod_lt _ (NeZero.pos a)⟩).val)
    (fun i => (q ⟨i%a,Nat.mod_lt _ (NeZero.pos a)⟩).val) (v 0) (v 1) (v 2)

def Fiber (a b : ℕ) [NeZero a] (p q : Equiv.Perm (Fin a)) (i : ℕ) (v : Lattice 3) : Prop :=
  Box a b v ∧ color a b p q v=i

theorem box_iff (a b : ℕ) (v : Lattice 3) : Box a b v ↔ FourLayer.Rect (widths a b) v := by
  simp [FourLayer.Rect,Fin.forall_fin_succ,widths,Box]
  omega

theorem widths_pos (a b : ℕ) (k : Fin 3) : 0 < widths a b k := by
  fin_cases k <;> simp [widths,lengthX,lengthY] <;> omega

theorem rail_eq (a b : ℕ) (i : Fin b) (x z : ℤ)
    (hx : x = 3*(a:ℤ)+3+z+i.val) :
    rail a b x z=railLabel a i.val := by
  have hi : x-3*a-3-z=(i.val:ℤ) := by omega
  rw [rail,hi]
  simp only [Int.toNat_natCast,railLabel]
  by_cases h : i.val=0
  · simp [h]
  · rw [if_pos (by have := i.isLt; constructor <;> omega),if_neg h]

theorem rail_zero_iff (a b : ℕ) (x z : ℤ) :
    rail a b x z=0 ↔ x < 3*(a:ℤ)+3+z+1 ∨ 3*(a:ℤ)+3+z+b≤x := by
  unfold rail
  dsimp only
  split_ifs <;> omega

end
end TranslationTiling.Rails
