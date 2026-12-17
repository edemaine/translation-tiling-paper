import TranslationTiling.SudokuArithmetic.EightQuery
import TranslationTiling.Proofs.CanonicalLineRule

namespace TranslationTiling.Sudoku.EightArithmetic
open PairBoard (ProjectedMatch outgoing incoming)
open scoped Classical
noncomputable section

structure ProjectedQueryBoard where
  p : Column 5 → ℤ → (ZMod 5)ˣ
  q : Column 7 → ℤ → (ZMod 7)ˣ
  out : ℤ → PairBoard.ColorPair
  inc : ℤ → PairBoard.ColorPair

def ProjectedQueryRule (T : LeanWang.TileSet) (W : ProjectedQueryBoard) : Prop :=
  ∀ (j : Fin 3) (c : (ZMod 5)ˣ) (c' : (ZMod 7)ˣ) (d e : ℤ),
    Guard 5 j c (fun i => W.p i (d*position 5 i+e)) →
    Guard 7 j c' (fun i => W.q i (d*position 7 i+e)) →
    ProjectedMatch T j (W.out (2*d+e)) (W.inc e)

def sixth (W : ProjectedQueryBoard) : ProjectedQueryBoard :=
  ⟨fun i m => W.p i (6*m), fun i m => W.q i (6*m),
    fun m => W.out (6*m), fun m => W.inc (6*m)⟩

theorem sixth_rule {T : LeanWang.TileSet} {W : ProjectedQueryBoard}
    (h : ProjectedQueryRule T W) : ProjectedQueryRule T (sixth W) := by
  intro j c c' d e hp hq
  have he (i : ℕ) : 6*d*i+6*e=6*(d*i+e) := by ring
  have h' := h j c c' (6*d) (6*e) (by simpa only [sixth,he] using hp)
    (by simpa only [sixth,he] using hq)
  simpa only [sixth,show 2*(6*d)+6*e=6*(2*d+e) by ring] using h'

def restrictRows (W : ProjectedQueryBoard) (u w : ℤ) : ProjectedQueryBoard :=
  ⟨fun i m => W.p i (w*m+u), fun i m => W.q i (w*m+u),
    fun m => W.out (w*m+u), fun m => W.inc (w*m+u)⟩

theorem restrict_rule {T : LeanWang.TileSet} {W : ProjectedQueryBoard}
    (h : ProjectedQueryRule T W) (u w : ℤ) : ProjectedQueryRule T (restrictRows W u w) := by
  intro j c c' d e hp hq
  have he (i : ℕ) : w*d*i+(w*e+u)=w*(d*i+e)+u := by ring
  have h' := h j c c' (w*d) (w*e+u) (by simpa only [restrictRows,he] using hp)
    (by simpa only [restrictRows,he] using hq)
  simpa only [restrictRows,show 2*(w*d)+(w*e+u)=w*(2*d+e)+u by ring] using h'

private def shear (W : ProjectedQueryBoard) (D E : ℤ) : ProjectedQueryBoard :=
  ⟨fun i m => W.p i (m+D*position 5 i+E),
    fun i m => W.q i (m+D*position 7 i+E),
    fun m => W.out (m+2*D+E),fun m => W.inc (m+E)⟩

private theorem shear_rule {T : LeanWang.TileSet} {W : ProjectedQueryBoard}
    (h : ProjectedQueryRule T W) (D E : ℤ) : ProjectedQueryRule T (shear W D E) := by
  intro j c c' d e hp hq
  have he (i : ℕ) : (d+D)*i+(e+E)=d*i+e+D*i+E := by ring
  have h' := h j c c' (d+D) (e+E) (by simpa only [shear,he] using hp)
    (by simpa only [shear,he] using hq)
  simpa only [shear,show 2*(d+D)+(e+E)=2*d+e+2*D+E by ring] using h'

private theorem projected_finite_structure {W : ProjectedQueryBoard}
    (hP : ArithmeticLineRule 5 W.p) (hQ : ArithmeticLineRule 7 W.q) (hp6 : EightPatch.LineRule W.p) (hq6 : EightPatch.LineRule W.q)
    (hc : EightPatch.Seeds W.p ∧ EightPatch.Seeds W.q) (k l : ℕ) :
    ∃ (D E : ℤ) (Bp : ZMod 5) (Bq : ZMod 7), Bp≠0 ∧ Bq≠0 ∧
      (∀ n m, m≠0 → padicValInt 5 m≤k →
        ((shear W D E).p n m).val=Bp*(lastDigit 5 (by decide) m).val) ∧
      (∀ n m, m≠0 → padicValInt 7 m≤l →
        ((shear W D E).q n m).val=Bq*(lastDigit 7 (by decide) m).val) := by
  obtain ⟨Dp,Ep,Bp,hBp,hp⟩ := arithmetic_finite_structure
    (by decide : Nat.Prime 5) (by decide) (by decide) _ hP hp6 hc.1 k
  obtain ⟨Dq,Eq,Bq,hBq,hq⟩ := arithmetic_finite_structure
    (by decide : Nat.Prime 7) (by decide) (by decide) _ hQ hq6 hc.2 l
  obtain ⟨D,hDp,hDq⟩ := exists_twoPrime_power_residue (k+1) (l+1) Dp Dq
  obtain ⟨E,hEp,hEq⟩ := exists_twoPrime_power_residue (k+1) (l+1) Ep Eq
  have affine_congr (r K : ℕ) (Dr Er : ℤ)
      (hD : (r:ℤ)^K ∣ D-Dr) (hE : (r:ℤ)^K ∣ E-Er) (n m : ℤ) :
      (r:ℤ)^K ∣ (m+D*n+E-Dr*n-Er)-m := by
    rw [show (m+D*n+E-Dr*n-Er)-m=(D-Dr)*n+(E-Er) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hD n) hE
  refine ⟨D,E,Bp,Bq,hBp,hBq,?_,?_⟩
  · intro n m hm hv
    obtain ⟨hnz,hval,hdigit⟩ := digit_congr_bounded 5 (by decide) k hm hv
      (affine_congr 5 (k+1) Dp Ep hDp hEp (position 5 n) m)
    have hh := hp n (m+D*position 5 n+E) hnz (by rwa [hval])
    simpa only [shear,hdigit] using hh
  · intro n m hm hv
    obtain ⟨hnz,hval,hdigit⟩ := digit_congr_bounded 7 (by decide) l hm hv
      (affine_congr 7 (l+1) Dq Eq hDq hEq (position 7 n) m)
    have hh := hq n (m+D*position 7 n+E) hnz (by rwa [hval])
    simpa only [shear,hdigit] using hh

theorem projected_query_soundness (T : LeanWang.TileSet) (W : ProjectedQueryBoard)
    (hg : ProjectedQueryRule T W)
    (hp : ArithmeticLineRule 5 W.p)
    (hq : ArithmeticLineRule 7 W.q)
    (hp6 : EightPatch.LineRule W.p) (hq6 : EightPatch.LineRule W.q)
    (hc : EightPatch.Seeds W.p ∧ EightPatch.Seeds W.q) :
    LeanWang.TilesPlane T := by
  classical
  apply LeanWang.tilesPlane_of_cofinal_tileableSquares
  intro n
  obtain ⟨D,E,Bp,Bq,hBp,hBq,hp',hq'⟩ := projected_finite_structure hp hq hp6 hq6 hc n n
  let V := shear W D E
  have hs := shear_rule hg D E
  have ha : Canonical 5 (by decide) V.p Bp n := ⟨hBp,hp'⟩
  have hb : Canonical 7 (by decide) V.q Bq n := ⟨hBq,hq'⟩
  have query (M : ℤ) (hnz : M ≠ 0) (j : Fin 3)
      (h5 : padicValInt 5 M ≤ n) (h7 : padicValInt 7 M ≤ n)
      (h5' : root 5 j → padicValInt 5 M+1≤n)
      (h7' : root 7 j → padicValInt 7 M+1≤n) :
      ProjectedMatch T j (V.out M) (V.inc (queryValue j 0 * M)) := by
    have he (s : ℤ) : (M*querySlope j)*s+M*queryValue j 0=M*queryValue j s := by
      unfold queryValue
      ring
    have h := hs j _ _ (M*querySlope j) (M*queryValue j 0)
      (by simpa only [he] using
        canonical_guard 5 (by decide) (by decide) ha M hnz j h5 h5')
      (by simpa only [he] using
        canonical_guard 7 (by decide) (by decide) hb M hnz j h7 h7')
    have hout : 2*(M*querySlope j)+M*queryValue j 0=M := by unfold queryValue; ring
    rw [hout] at h
    simpa only [mul_comm M (queryValue j 0)] using h
  have exists_tile (i j : Fin n) : ∃ t ∈ T,
      outgoing t = V.out (height i.val j.val) ∧ incoming t = V.inc (height i.val j.val) := by
    have h := query (height i.val j.val) (height_ne_zero _ _) 0
      (by rw [height_valuation_p]; exact i.isLt.le)
      (by rw [height_valuation_q]; exact j.isLt.le)
      (fun h => (by decide : ¬ root 5 0) h |>.elim)
      (fun h => (by decide : ¬ root 7 0) h |>.elim)
    simpa [ProjectedMatch,show queryValue 0 0=1 by decide] using h
  choose tile hmem hout hin using exists_tile
  refine ⟨n,le_rfl,tile,hmem,?_,?_⟩
  · intro i j hi
    change (outgoing (tile i j)).1 = (incoming (tile ⟨i.val+1,hi⟩ j)).1
    rw [hout,hin,height_horizontal]
    have h := query (height i.val j.val) (height_ne_zero _ _) 1
      (by rw [height_valuation_p]; exact i.isLt.le)
      (by rw [height_valuation_q]; exact j.isLt.le)
      (fun _ => by rw [height_valuation_p]; omega)
      (fun h => (by decide : ¬ root 7 1) h |>.elim)
    simpa [ProjectedMatch,show queryValue 1 0=5 by decide,mul_comm] using h
  · intro i j hj
    change (outgoing (tile i j)).2 = (incoming (tile i ⟨j.val+1,hj⟩)).2
    rw [hout,hin,height_vertical]
    have h := query (height i.val j.val) (height_ne_zero _ _) 2
      (by rw [height_valuation_p]; exact i.isLt.le)
      (by rw [height_valuation_q]; exact j.isLt.le)
      (fun h => (by decide : ¬ root 5 2) h |>.elim)
      (fun _ => by rw [height_valuation_q]; omega)
    simpa [ProjectedMatch,show queryValue 2 0=7 by decide,mul_comm] using h


/-- The common columns are projections of the full canonical Sudoku array. -/
def canonicalBoard {T : LeanWang.TileSet} (τ : ℕ × ℕ → LeanWang.TileIn T) :
    ProjectedQueryBoard :=
  ⟨fun _ m => lastDigit 5 (by decide) m, fun _ m => lastDigit 7 (by decide) m,
    fun m => outgoing ((Sudoku.canonical τ (τ (0,0)) 2 m).2.2).val,
    fun m => incoming ((Sudoku.canonical τ (τ (0,0)) 0 m).2.2).val⟩

def fullColumn (r : ℕ) (i : Column r) : Sudoku.Column :=
  ⟨position r i, by
    by_cases h : r=5
    · subst r
      exact (by decide +kernel : ∀ j : Fin 6, position 5 j < Width) i
    · simpa only [position,EightPatch.position,if_neg h,if_neg (by decide : ¬0=5)] using
        (by decide +kernel : ∀ j : Fin 6, position 0 j < Width) i⟩

/-- The mixed guard can read the two endpoints from any allowed full Sudoku word. -/
theorem allowed_query {T : LeanWang.TileSet} {w : Sudoku.Column → Sudoku.Symbol T}
    (hw : Sudoku.Allowed T w) (j : Fin 3) (c : (ZMod 5)ˣ) (c' : (ZMod 7)ˣ)
    (hP : Guard 5 j c (fun i => (w (fullColumn 5 i)).1))
    (hQ : Guard 7 j c' (fun i => (w (fullColumn 7 i)).2.1)) :
    PairBoard.QueryMatch j (w 2).2.2 (w 0).2.2 := by
    obtain ⟨a,b,hp,hq,σ,ht⟩ := hw
    obtain ⟨hp0,hp1,hbp⟩ := guard_valuations 5 (by decide) (by decide) j c _ hP a b hp
      (S := fun _ => True) (fun _ => trivial) (fun _ => trivial) (fun i _ => (ht.2 (fullColumn 5 i)).1)
    obtain ⟨hq0,hq1,hbq⟩ := guard_valuations 7 (by decide) (by decide) j c' _ hQ a b hq
      (S := fun _ => True) (fun _ => trivial) (fun _ => trivial) (fun i _ => (ht.2 (fullColumn 7 i)).2.1)
    let zp : Fin (threshold 5 a+1) := ⟨0,Nat.zero_lt_succ _⟩
    let zq : Fin (threshold 7 a+1) := ⟨0,Nat.zero_lt_succ _⟩
    let up : Fin (threshold 5 a+1) := ⟨queriedValuation 5 j,Nat.lt_succ_iff.mpr hbp⟩
    let uq : Fin (threshold 7 a+1) := ⟨queriedValuation 7 j,Nat.lt_succ_iff.mpr hbq⟩
    have hsource : (w 2).2.2=σ zp zq := by
      exact (ht.2 2).2.2 0 0 (by simpa [mul_comm] using hp0)
        (by simpa [mul_comm] using hq0) (Nat.zero_le _) (Nat.zero_le _)
    have htarget : (w 0).2.2=σ up uq := by
      simpa [up,uq] using (ht.2 0).2.2 _ _
        (by simpa using hp1) (by simpa using hq1) hbp hbq
    rw [hsource,htarget]
    fin_cases j
    · rfl
    · exact ht.1.1 zp zq up.isLt
    · exact ht.1.2 zp zq uq.isLt


theorem canonicalBoard_rules {T : LeanWang.TileSet}
    (τ : ℕ × ℕ → LeanWang.TileIn T) (hτ : LeanWang.ValidQuarterTiling T τ) :
    ArithmeticLineRule 5 (canonicalBoard τ).p ∧ ArithmeticLineRule 7 (canonicalBoard τ).q ∧
      ProjectedQueryRule T (canonicalBoard τ) := by
  have h := Sudoku.canonical_lineRule τ hτ
  refine ⟨?_,?_,?_⟩
  · intro d e
    obtain ⟨a,b,hp,hq,σ,ht⟩ := h d e
    exact ⟨a,b,hp,fun i u hu hb => (ht.2 (fullColumn 5 i)).1 u hu hb⟩
  · intro d e
    obtain ⟨a,b,hp,hq,σ,ht⟩ := h d e
    exact ⟨a,b,hq,fun i u hu hb => (ht.2 (fullColumn 7 i)).2.1 u hu hb⟩
  · intro j c c' d e hP hQ
    simpa [canonicalBoard,mul_comm d 2] using (allowed_query (h d e) j c c' hP hQ).project

end
end TranslationTiling.Sudoku.EightArithmetic
