import TranslationTiling.SudokuArithmetic.QueryGuards

namespace TranslationTiling.Sudoku.PairBoard

open NineArithmetic

abbrev ColorPair := ℕ × ℕ

def outgoing (t : LeanWang.WangTile) : ColorPair := (t.e,t.n)
def incoming (t : LeanWang.WangTile) : ColorPair := (t.w,t.s)

/-- The equal-height query checks tile membership. The other queries
match the horizontal and vertical edge colors, respectively. -/
def ProjectedMatch (T : LeanWang.TileSet) (j : Fin 3) (a b : ColorPair) : Prop :=
  if j = 0 then ∃ t ∈ T, outgoing t = a ∧ incoming t = b
  else if j = 1 then a.1 = b.1 else a.2 = b.2

theorem QueryMatch.project {T : LeanWang.TileSet} {j : Fin 3} {a b : LeanWang.TileIn T}
    (h : QueryMatch j a b) : ProjectedMatch T j (outgoing a.val) (incoming b.val) := by
  fin_cases j
  · have he : a = b := by simpa [QueryMatch] using h
    exact ⟨a.val,a.property,rfl,congrArg (fun t : LeanWang.TileIn T => incoming t.val) he⟩
  · simpa [QueryMatch,ProjectedMatch,LeanWang.WangTile.HMatches,outgoing,incoming] using h
  · simpa [QueryMatch,ProjectedMatch,LeanWang.WangTile.VMatches,outgoing,incoming] using h

structure ProjectedQueryBoard where
  p : PColumn → ℤ → (ZMod 5)ˣ
  q : QColumn → ℤ → (ZMod 7)ˣ
  out : ℤ → ColorPair
  inc : ℤ → ColorPair

def ProjectedQueryBoard.ofBoard {T : LeanWang.TileSet} (W : Board T) : ProjectedQueryBoard :=
  ⟨W.p,W.q,fun m => outgoing (W.tile 0 m).val,fun m => incoming (W.tile 1 m).val⟩

def ProjectedQueryRule (T : LeanWang.TileSet) (W : ProjectedQueryBoard) : Prop :=
  ∀ (j : Fin 3) (c : (ZMod 5)ˣ) (c' : (ZMod 7)ˣ) (d e : ℤ),
    Guard 5 j c (fun i => W.p i (d*NineArithmetic.position 5 i+e)) →
    Guard 7 j c' (fun i => W.q i (d*NineArithmetic.position 7 i+e)) →
    ProjectedMatch T j (W.out e) (W.inc (2*d+e))

theorem GuardedRule.project {T : LeanWang.TileSet} {W : Board T} (h : GuardedRule W) :
    ProjectedQueryRule T (ProjectedQueryBoard.ofBoard W) :=
  fun j c c' d e hp hq => (h j c c' d e hp hq).project

private def shear (W : ProjectedQueryBoard) (D E : ℤ) : ProjectedQueryBoard :=
  ⟨fun i m => W.p i (m+D*NineArithmetic.position 5 i+E),
    fun i m => W.q i (m+D*NineArithmetic.position 7 i+E),
    fun m => W.out (m+E),fun m => W.inc (m+2*D+E)⟩

private theorem shear_rule {T : LeanWang.TileSet} {W : ProjectedQueryBoard}
    (h : ProjectedQueryRule T W) (D E : ℤ) : ProjectedQueryRule T (shear W D E) := by
  intro j c c' d e hp hq
  have he (i : ℕ) : (d+D)*i+(e+E)=d*i+e+D*i+E := by ring
  have h' := h j c c' (d+D) (e+E) (by simpa only [shear,he] using hp)
    (by simpa only [shear,he] using hq)
  simpa only [shear,show 2*(d+D)+(e+E)=2*d+e+2*D+E by ring] using h'

theorem projected_query_soundness (T : LeanWang.TileSet) (W : ProjectedQueryBoard)
    (hg : ProjectedQueryRule T W)
    (hp : NineArithmetic.ArithmeticLineRule 5 W.p)
    (hq : NineArithmetic.ArithmeticLineRule 7 W.q)
    (hc : (∀ i, ∃ x y, W.p i x ≠ W.p i y) ∧ (∀ i, ∃ x y, W.q i x ≠ W.q i y)) :
    LeanWang.TilesPlane T := by
  classical
  apply LeanWang.tilesPlane_of_cofinal_tileableSquares
  intro n
  let t : LeanWang.WangTile := ⟨0,0,0,0⟩
  let A : Board [t] := ⟨W.p,W.q,fun _ _ => ⟨t,by simp⟩⟩
  obtain ⟨D,E,Bp,Bq,hBp,hBq,hp',hq'⟩ := projected_finite_structure (W:=A) hp hq hc n n
  let V := shear W D E
  have hs := shear_rule hg D E
  have ha : Canonical 5 (by decide) V.p Bp n := ⟨hBp,by simpa [V,A,shear,reparametrize] using hp'⟩
  have hb : Canonical 7 (by decide) V.q Bq n := ⟨hBq,by simpa [V,A,shear,reparametrize] using hq'⟩
  have query (M : ℤ) (hnz : M ≠ 0) (j : Fin 3)
      (h5 : padicValInt 5 M ≤ n) (h7 : padicValInt 7 M ≤ n)
      (h5' : 2*querySlope j+1=5 → padicValInt 5 M+1≤n)
      (h7' : 2*querySlope j+1=7 → padicValInt 7 M+1≤n) :
      ProjectedMatch T j (V.out M) (V.inc ((2*querySlope j+1)*M)) := by
    have h := hs j _ _ (M*querySlope j) M
      (canonical_guard 5 (by decide) (by decide) ha M hnz j h5 h5')
      (canonical_guard 7 (by decide) (by decide) hb M hnz j h7 h7')
    simpa only [show 2*(M*querySlope j)+M=(2*querySlope j+1)*M by ring] using h
  have exists_tile (i j : Fin n) : ∃ t ∈ T,
      outgoing t = V.out (height i.val j.val) ∧ incoming t = V.inc (height i.val j.val) := by
    have h := query (height i.val j.val) (height_ne_zero _ _) 0
      (by rw [height_valuation_p]; exact i.isLt.le)
      (by rw [height_valuation_q]; exact j.isLt.le)
      (fun h => (by decide : 2*querySlope 0+1 ≠ 5) h |>.elim)
      (fun h => (by decide : 2*querySlope 0+1 ≠ 7) h |>.elim)
    simpa [ProjectedMatch,show querySlope 0=0 by decide] using h
  choose tile hmem hout hin using exists_tile
  refine ⟨n,le_rfl,tile,hmem,?_,?_⟩
  · intro i j hi
    change (outgoing (tile i j)).1 = (incoming (tile ⟨i.val+1,hi⟩ j)).1
    rw [hout,hin,height_horizontal]
    have h := query (height i.val j.val) (height_ne_zero _ _) 1
      (by rw [height_valuation_p]; exact i.isLt.le)
      (by rw [height_valuation_q]; exact j.isLt.le)
      (fun _ => by rw [height_valuation_p]; omega)
      (fun h => (by decide : 2*querySlope 1+1 ≠ 7) h |>.elim)
    simpa [ProjectedMatch,show querySlope 1=2 by decide,mul_comm] using h
  · intro i j hj
    change (outgoing (tile i j)).2 = (incoming (tile i ⟨j.val+1,hj⟩)).2
    rw [hout,hin,height_vertical]
    have h := query (height i.val j.val) (height_ne_zero _ _) 2
      (by rw [height_valuation_p]; exact i.isLt.le)
      (by rw [height_valuation_q]; exact j.isLt.le)
      (fun h => (by decide : 2*querySlope 2+1 ≠ 5) h |>.elim)
      (fun _ => by rw [height_valuation_q]; omega)
    simpa [ProjectedMatch,show querySlope 2=3 by decide,mul_comm] using h

end TranslationTiling.Sudoku.PairBoard
