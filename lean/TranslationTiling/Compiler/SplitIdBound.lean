import TranslationTiling.Compiler.RankedProjectedCorrectness
import TranslationTiling.Compiler.RankedAxisTotal
import TranslationTiling.Compiler.SplitIdRecoding

namespace TranslationTiling.Compiler.Size

open LeanWang FiniteCompiler FiniteCompiler.Packed FiniteCompiler.Effective Compiler.Effective
open PeriodicWangLayout SplitIdLookup
open Sudoku.PairBoard (ColorPair outgoing incoming)

noncomputable section

private def pairList (out : Bool) (T : TileSet) : List ColorPair :=
  (T.map (colorPair out)).dedup

private theorem pairList_length (out : Bool) (T : TileSet) :
    (pairList out T).length = (alphabet out T).card := by
  calc
    _ = (pairList out T).toFinset.card := (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
    _ = _ := congrArg Finset.card (by ext x; simp [pairList,alphabet])

private theorem pairList_rep (out : Bool) {T : TileSet} (t : TileIn T) :
    ∃ i < (pairList out T).length, pairAt (pairList out T) i=colorPair out t.val := by
  have hm : colorPair out t.val ∈ pairList out T := by
    simp only [pairList,List.mem_dedup]
    exact List.mem_map.mpr ⟨t.val,t.property,rfl⟩
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
  exact ⟨i,hi,by simp [pairAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,he]⟩

def splitAlphabetBudget (T : TileSet) : ℕ :=
  (sideLength T)^2 * (2*2^halfWidth T)

private theorem splitBudget_ge {T : TileSet} (h : 51 ≤ axisInputLog T.length) :
    4 ≤ splitAlphabetBudget T ∧ 48 ≤ axisInputLog (splitAlphabetBudget T) := by
  have hlen : 4≤T.length := by
    by_contra! hn
    have hm : axisInputLog T.length≤axisInputLog 3 :=
      Nat.log_mono_right (Nat.log_mono_right (by omega))
    have hz : axisInputLog 3=0 := by decide
    omega
  have hlogn : Nat.log 2 T.length≠0 := Nat.ne_of_gt
    ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega : (2:ℕ)^1≤T.length))
  have hlog : (2:ℕ)^51 ≤ Nat.log 2 T.length := Nat.pow_le_of_le_log hlogn h
  have hclog := Nat.log_le_clog 2 T.length
  have hq : (2:ℕ)^48 ≤ halfWidth T := by
    have hh : 2*halfWidth T≥Nat.clog 2 T.length := by unfold halfWidth; omega
    omega
  have ha : 2*2^halfWidth T≤splitAlphabetBudget T := by
    have hs : 1≤(sideLength T)^2 := Nat.one_le_pow _ _ (by unfold sideLength; omega)
    unfold splitAlphabetBudget
    simpa using Nat.mul_le_mul_right (2*2^halfWidth T) hs
  have hz : 2≤2^halfWidth T := (show (2:ℕ)^1=2 by decide) ▸
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (le_max_left ..)
  have h₄ : 4≤splitAlphabetBudget T := by omega
  have hm := Nat.log_mono_right (b:=2) (show 2^halfWidth T≤splitAlphabetBudget T by omega)
  rw [Nat.log_pow (by decide : 1<(2:ℕ))] at hm
  refine ⟨h₄,(Nat.le_log_iff_pow_le (by decide) (by omega : Nat.log 2 (splitAlphabetBudget T)≠0)).mpr (hq.trans hm)⟩

/-- For large inputs the two ranked axes use the split-ID pair alphabets. -/
def compileSplitId (T : TileSet) : Tile 3 :=
  let S := recode T
  let n := splitAlphabetBudget T
  let m := 7*axisLengthParameter n
  compileRankedProjectedWith S (pairList true S) (pairList false S)
    (rankedDigits n m) m (RankedAxis.peakWeight m)

attribute [local irreducible] recode compileRankedProjectedWith compileSplitId

theorem compileSplitId_bound (T : TileSet) (h : 51≤axisInputLog T.length) :
    compileSplitId T ≠ [] ∧ FaceConnected (compileSplitId T) ∧
      (TilesPlane T ↔ TranslationTiling.Tiles (compileSplitId T)) ∧
      (scaledCubeCount (compileSplitId T):ℝ) ≤
        (splitAlphabetBudget T+4)^(4.607245*
          (Real.logb 2 (Real.logb 2 (splitAlphabetBudget T+4)) +
            Real.logb 2 (Real.logb 2 (Real.logb 2 (splitAlphabetBudget T+4))))+21) := by
  let S := recode T
  let n := splitAlphabetBudget T
  obtain ⟨h₁,h₂⟩ := splitBudget_ge h
  have hp (out : Bool) (t : TileIn S) : ∃ i<n,
      pairAt (pairList out S) i=colorPair out t.val := by
    obtain ⟨i,hi,he⟩ := pairList_rep out t
    rw [pairList_length] at hi
    exact ⟨i,hi.trans_le (recode_alphabet_le T out),he⟩
  have hS : 0<S.length := recode_length_pos T
  have hres := projected_large_bound S (pairList true S) (pairList false S) n
    h₁ h₂ hS (hp true) (hp false)
  unfold compileSplitId
  obtain ⟨hne,hconn,hiff,hvol⟩ := hres
  exact ⟨hne,hconn,(recode_tilesPlane_iff T).symm.trans hiff,hvol⟩

private theorem cast_clog_le {n : ℕ} (hn : 0<n) :
    (Nat.clog 2 n:ℝ) ≤ Real.logb 2 (n:ℝ)+1 := by
  have h : Nat.clog 2 n≤Nat.log 2 n+1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1<(2:ℕ))).mpr
      (Nat.lt_pow_succ_log_self (by decide) _).le
  exact (show (Nat.clog 2 n:ℝ) ≤ (Nat.log 2 n:ℝ)+1 by exact_mod_cast h).trans
    (add_le_add_left (lg_natLog_le hn) 1)

private theorem sideLength_le (T : TileSet) (hn : 2≤T.length) :
    (sideLength T:ℝ) ≤ 32*(Real.logb 2 ((T.length:ℝ)+2))^2 := by
  let n := T.length
  let x := (n:ℝ)+2
  let u := Real.logb 2 x
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have hn₀ : (0:ℝ)<n := by linarith
  have hu : 2≤u := by
    have h := lg_mono (show (0:ℝ)<2^2 by positivity) (show (2:ℝ)^2≤x by dsimp [x]; linarith)
    simpa [u,lg_two_pow] using h
  have hc := (cast_clog_le (show 0<n by omega)).trans
    (add_le_add_left (lg_mono hn₀ (show (n:ℝ)≤x by dsimp [x]; linarith)) 1)
  have hd := cast_clog_le (show 0<2*n by omega)
  push_cast at hd
  rw [Real.logb_mul (by norm_num) hn₀.ne',Real.logb_self_eq_one (by norm_num)] at hd
  have hlog : Real.logb 2 (n:ℝ)≤u := lg_mono hn₀ (by dsimp [x]; linarith)
  have hb : (halfWidth T:ℝ)≤u := by
    unfold halfWidth
    change ((max 1 ((Nat.clog 2 n+1)/2) : ℕ):ℝ)≤_
    rw [Nat.cast_max,max_le_iff]
    refine ⟨by norm_num; linarith,?_⟩
    have h : (2:ℝ)*(((Nat.clog 2 n+1)/2:ℕ):ℝ) ≤ (Nat.clog 2 n:ℝ)+1 := by
      exact_mod_cast (show 2*((Nat.clog 2 n+1)/2)≤Nat.clog 2 n+1 by omega)
    linarith only [h,show (Nat.clog 2 n:ℝ)≤u+1 from hc,hu]
  have hD : (colorWidth T:ℝ)≤2*u := by
    unfold colorWidth
    change ((max 1 (Nat.clog 2 (2*n)) : ℕ):ℝ)≤_
    rw [Nat.cast_max,max_le_iff]
    exact ⟨by norm_num; linarith,by linarith only [hd,hlog,hu]⟩
  have hside : (sideLength T:ℝ)≤(8*u+9)*(2*u)+3 := by
    unfold sideLength
    push_cast
    gcongr
  exact hside.trans (by nlinarith only [hu, mul_nonneg (show 0≤u-2 by linarith) (show 0≤u by linarith)])

private theorem budget_log_le (T : TileSet) (hn : 2≤T.length) (ha : 4≤splitAlphabetBudget T) :
    let u := Real.logb 2 ((T.length:ℝ)+2)
    Real.logb 2 ((splitAlphabetBudget T:ℝ)+4) ≤ u/2+4*Real.logb 2 u+13 := by
  let x := (T.length:ℝ)+2
  let u := Real.logb 2 x
  let a := (splitAlphabetBudget T:ℝ)
  let L := (sideLength T:ℝ)
  let q := (2^halfWidth T:ℕ)
  have hA : 4≤a := by dsimp only [a]; exact_mod_cast ha
  have hx : 0<x := by dsimp [x]; positivity
  have hu : 0<u := Real.logb_pos (by norm_num) (by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) T.length])
  have h : (a+4)^2≤(2:ℝ)^26*x*u^8 := by
    have h₁ : a=L^2*(2*(q:ℝ)) := by simp [a,splitAlphabetBudget,L,q,Nat.cast_mul,Nat.cast_pow]
    have hq : (q:ℝ)^2≤4*(T.length:ℝ) := by
      exact_mod_cast halfWidth_square_le T (by omega)
    calc
      _ ≤ (2*a)^2 := by gcongr; linarith
      _ = 16*L^4*(q:ℝ)^2 := by rw [h₁]; ring
      _ ≤ 16*(32*u^2)^4*(4*x) := by
        gcongr
        · exact sideLength_le T hn
        · exact hq.trans (by dsimp [x]; linarith)
      _ = _ := by ring
  have hl := lg_mono (show 0<(a+4)^2 by positivity) h
  rw [Real.logb_pow,Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),lg_two_pow,Real.logb_pow] at hl
  norm_num at hl
  change Real.logb 2 (a+4)≤u/2+4*Real.logb 2 u+13
  exact (by change 2*Real.logb 2 (a+4)≤26+u+8*Real.logb 2 u at hl; linarith)

def splitIdPublicBound (n : ℕ) : ℝ :=
  if n≤1 then 2^1075 else
    (n+2)^(2.303623*(Real.logb 2 (Real.logb 2 (n+2))+
      Real.logb 2 (Real.logb 2 (Real.logb 2 (n+2))))+180)*(2:ℝ)^858

private theorem log_input_ge (n : ℕ) (hn : 2≤n) :
    2 ≤ Real.logb 2 ((n:ℝ)+2) := by
  have h : (2:ℝ)≤n := by exact_mod_cast hn
  simpa only [lg_two_pow,Nat.cast_ofNat] using lg_mono (by positivity : (0:ℝ)<2^2)
    (show (2:ℝ)^2≤(n:ℝ)+2 by nlinarith)

private theorem log_input_add_four (n : ℕ) (hn : 2≤n) :
    let u := Real.logb 2 ((n:ℝ)+2)
    let v := Real.logb 2 ((n:ℝ)+4)
    u≤v ∧ v≤u+1 := by
  dsimp only
  refine ⟨lg_mono (by positivity) (by linarith),?_⟩
  have h := lg_mono (show (0:ℝ)<(n:ℝ)+4 by positivity)
    (show (n:ℝ)+4≤2*((n:ℝ)+2) by linarith [Nat.cast_nonneg (α:=ℝ) n])
  simpa only [Real.logb_mul (by norm_num : (2:ℝ)≠0) (by positivity : (n:ℝ)+2≠0),
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),add_comm (1:ℝ)] using h

private theorem splitIdPublicBound_of_log {n : ℕ} (hn : 2 ≤ n) {P : Tile 3}
    (hne : P ≠ []) (hlog :
      let u := Real.logb 2 ((n:ℝ)+2)
      let g := Real.logb 2 u
      Real.logb 2 (scaledCubeCount P:ℝ) ≤ 872+u*(2.303623*(g+Real.logb 2 g)+180)) :
    (P.length:ℝ) ≤ splitIdPublicBound n := by
  let x := (n:ℝ)+2
  let u := Real.logb 2 x
  let g := Real.logb 2 u
  have hp : 0<(P.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hx : 0<x := by dsimp [x]; positivity
  rw [splitIdPublicBound,if_neg (by omega : ¬n≤1)]
  change _ ≤ x^(2.303623*(g+Real.logb 2 g)+180)*(2:ℝ)^858
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp
    (mul_pos (Real.rpow_pos_of_pos hx _) (by positivity))).mp
  rw [Real.logb_mul (Real.rpow_pos_of_pos hx _).ne' (by positivity),lg_two_pow,
    Real.logb_rpow_eq_mul_logb_of_pos hx]
  have h := log_cubeCount_le_of_scaled hne hlog
  convert h using 1
  ring


private theorem compact_split_bound {T : TileSet} (hn : 2≤T.length) (hs : T.length≤729) :
    ((compileCompactSlot T).length:ℝ) ≤ splitIdPublicBound T.length := by
  have hp : 0<((compileCompactSlot T).length:ℝ) :=
    Nat.cast_pos.mpr (List.length_pos_iff.mpr (compileCompactSlot_correct T).1)
  rw [splitIdPublicBound,if_neg (by omega : ¬T.length≤1)]
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hp (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity),lg_two_pow,
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
  have h := compileCompactSlot_split_small_log hn hs
  convert h using 1
  ring

private theorem ranked_large_split_log {n : ℕ} (hn : 4 ≤ n)
    (hb : 48 ≤ axisInputLog n) (hcut : axisInputLog n < 51) :
    let u := Real.logb 2 ((n:ℝ)+2)
    let v := Real.logb 2 ((n:ℝ)+4)
    let g := Real.logb 2 u
    let f := Real.logb 2 v
    v*(4.607245*(f+Real.logb 2 f)+21) ≤ 872+u*(2.303623*(g+Real.logb 2 g)+180) := by
  let u := Real.logb 2 ((n:ℝ)+2)
  let v := Real.logb 2 ((n:ℝ)+4)
  let g := Real.logb 2 u
  let f := Real.logb 2 v
  have hu := log_input_ge n (by omega)
  have ⟨huv,hv⟩ := log_input_add_four n (by omega)
  have ⟨hblo,hbhi⟩ := axis_log_comparison n hn
  change 2≤u at hu
  change u≤v at huv
  change v≤u+1 at hv
  change (axisInputLog n:ℝ)≤f at hblo
  change f<(axisInputLog n:ℝ)+2 at hbhi
  have hu0 : 0<u := by linarith
  have hv0 : 0<v := by linarith
  have hgf : g≤f := lg_mono hu0 huv
  have hf : f≤g+1 := by
    have hh := lg_mono hv0 (show v≤2*u by linarith)
    rwa [Real.logb_mul (by norm_num) hu0.ne',Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hh
  have hg : 47≤g := by linarith [show (48:ℝ)≤axisInputLog n by exact_mod_cast hb]
  have hgmax : g≤52 := by
    linarith [show (axisInputLog n:ℝ)≤50 by exact_mod_cast (show axisInputLog n≤50 by omega)]
  have hlg : Real.logb 2 g≤6 := by
    simpa only [lg_two_pow,Nat.cast_ofNat] using lg_mono (show 0<g by linarith)
      (show g≤(2:ℝ)^6 by norm_num; linarith)
  have hlf : Real.logb 2 f≤Real.logb 2 g+1 := by
    have hh := lg_mono (show 0<f by linarith) (show f≤2*g by linarith)
    rwa [Real.logb_mul (by norm_num) (show g≠0 by linarith),
      Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hh
  have hu2 : (2:ℝ)^47≤u := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (show ((47:ℕ):ℝ)≤g from hg)
    rwa [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hu0] at hh
  have hrate : 4.607245*(f+Real.logb 2 f)+21≤4.607245*(g+Real.logb 2 g)+31 := by
    linarith
  have hrate0 : 0≤4.607245*(f+Real.logb 2 f)+21 := by
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤f by linarith)]
  have hcap : 4.607245*(f+Real.logb 2 f)+21 ≤ u := by
    have hu' : 1000≤u := (by norm_num : (1000:ℝ)≤2^47).trans hu2
    linarith
  have hcmp : 4.607245*(g+Real.logb 2 g)+32≤2.303623*(g+Real.logb 2 g)+180 := by
    linarith
  change v*(4.607245*(f+Real.logb 2 f)+21) ≤ _
  calc
    _ ≤ (u+1)*(4.607245*(f+Real.logb 2 f)+21) := mul_le_mul_of_nonneg_right hv hrate0
    _ ≤ u*(4.607245*(g+Real.logb 2 g)+32) := by
      nlinarith only [mul_le_mul_of_nonneg_left hrate hu0.le,hcap]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hcmp hu0.le]

private theorem compileRankedTotal_split_bound (T : TileSet) (hcut : axisInputLog T.length < 51) :
    ((compileRankedTotal T).length:ℝ) ≤ splitIdPublicBound T.length := by
  by_cases hn : T.length≤1
  · simpa only [rankedPublicBound,splitIdPublicBound,if_pos hn] using
      compileRankedTotal_public_bound T
  have hn' : 2≤T.length := by omega
  unfold compileRankedTotal
  split
  · rename_i hb
    have hn4 : 4≤T.length := by
      by_contra! h
      have hm : axisInputLog T.length≤axisInputLog 3 :=
        Nat.log_mono_right (Nat.log_mono_right (by omega))
      have hz : axisInputLog 3=0 := by decide
      omega
    obtain ⟨hne,_,_,hvol⟩ := compileRankedAxis_correct T (by omega)
    apply splitIdPublicBound_of_log hn' hne
    have hp : 0<(scaledCubeCount (compileRankedAxis T):ℝ) := by exact_mod_cast scaledCubeCount_pos hne
    have he := lg_mono hp (ranked_large_bound T hn4 hb hne hvol)
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at he
    exact (he.trans_eq (mul_comm ..)).trans (ranked_large_split_log hn4 hb hcut)
  · rename_i hb
    split
    · rename_i h
      obtain ⟨hne,_,_,hlog⟩ := ternarySlot_split_log (T:=T) h.1 h.2
      exact splitIdPublicBound_of_log hn' hne hlog
    · rename_i h
      have hne := (compileCompactSlot_correct T).1
      by_cases hlo : T.length≤729
      · exact compact_split_bound hn' hlo
      apply splitIdPublicBound_of_log hn' hne
      have hn64 : (2:ℕ)^64≤T.length := by omega
      have hsame : compileCompactSlot T = compileSlot T := by
        simp [compileCompactSlot,compileSlotTotal,nonemptyInput,
          show ¬ (10 ≤ T.length ∧ T.length ≤ 729) by omega,
          show T.length ≠ 0 by omega]
      rw [hsame]
      have hp : 0 < (scaledCubeCount (compileSlot T):ℝ) := by
        exact_mod_cast scaledCubeCount_pos (hsame ▸ hne)
      exact (lg_mono hp (Nat.cast_le.mpr (compileSlot_large_sharp T (by omega)))).trans
        (slotSharpEstimate_split_log hn64 (by exact Nat.lt_of_not_ge hb))

theorem compileSplitId_public (T : TileSet) (h : 51≤axisInputLog T.length) :
    ((compileSplitId T).length:ℝ) ≤ splitIdPublicBound T.length := by
  let n := T.length
  let x := (n:ℝ)+2
  let u := Real.logb 2 x
  let g := Real.logb 2 u
  let a := splitAlphabetBudget T
  let v := Real.logb 2 ((a:ℝ)+4)
  let f := Real.logb 2 v
  have hn : 4≤T.length := by
    by_contra! hh
    have hm : axisInputLog T.length≤axisInputLog 3 :=
      Nat.log_mono_right (Nat.log_mono_right (by omega))
    have hz : axisInputLog 3=0 := by decide
    omega
  have hn' : 2≤T.length := by omega
  obtain ⟨ha,haxis⟩ := splitBudget_ge h
  have hu : 2≤u := log_input_ge n hn'
  obtain ⟨huv,hvu⟩ := log_input_add_four n hn'
  have huvg := lg_mono (show 0<u by linarith) huv
  have hvg : Real.logb 2 (Real.logb 2 ((n:ℝ)+4))≤g+1 := by
    have hh := lg_mono (show 0<Real.logb 2 ((n:ℝ)+4) by linarith)
      (show Real.logb 2 ((n:ℝ)+4)≤2*u by linarith)
    rwa [Real.logb_mul (by norm_num) (by linarith : u≠0),Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hh
  have hng := (axis_log_comparison n hn).1
  have hn51 : (51:ℝ)≤axisInputLog n := by exact_mod_cast h
  have hg : 50≤g := by linarith only [hvg,hng,hn51]
  have hbig₀ := (axis_fallback_room n hn (show 48≤axisInputLog T.length by omega)).2
  have hbig : 500*g^3≤u := by
    have he := pow_le_pow_left₀ (show 0≤g by linarith) huvg 3
    linarith only [he,hbig₀,hvu,hu]
  have hvol := (compileSplitId_bound T h).2.2.2
  have hf₄₈ : 48≤f := (show (48:ℝ)≤axisInputLog a by exact_mod_cast haxis).trans (axis_log_comparison a ha).1
  have hvpos : 0<v := Real.logb_pos (by norm_num)
    (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have hv : v≤u/2+4*g+13 := budget_log_le T hn' ha
  have hg2 : 50*g^2≤g^3 := by nlinarith only [mul_nonneg (show 0≤g-50 by linarith) (sq_nonneg g)]
  have hg1 : 50*g≤g^2 := by nlinarith only [mul_nonneg (show 0≤g-50 by linarith) (show 0≤g by linarith)]
  have hvu' : v≤u := by linarith only [hv,hbig,hg,hg2,hg1]
  have hf : f≤g := lg_mono hvpos hvu'
  have hlg := lg_mono (show 0<f by linarith) hf
  have hsmall := (axis_log_remainders (g:=g) rfl (by linarith)).2
  have hpos : 0≤4.607245*(f+Real.logb 2 f)+21 := by
    linarith only [hf₄₈,Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤f by linarith)]
  have hrem : (4*g+13)*(4.607245*(g+Real.logb 2 g)+21)≤u := by
    have he := mul_le_mul_of_nonneg_left
      (show 4.607245*(g+Real.logb 2 g)+21≤6*g by linarith only [hsmall,hg])
      (show 0≤4*g+13 by linarith)
    nlinarith only [he,hbig,hg1,hg2]
  have hbound : v*(4.607245*(f+Real.logb 2 f)+21) ≤
      (2.303623*(g+Real.logb 2 g)+180)*u+872 := by
    have hmul := mul_le_mul hv
      (show 4.607245*(f+Real.logb 2 f)+21≤4.607245*(g+Real.logb 2 g)+21 by linarith)
      hpos (by linarith)
    have hdiff : 0≤(g+Real.logb 2 g)*u :=
      mul_nonneg (by linarith [Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤g by linarith)]) (by linarith)
    nlinarith only [hmul,hrem,hdiff,hu]
  have hne := (compileSplitId_bound T h).1
  apply splitIdPublicBound_of_log hn' hne
  have hp : 0<(scaledCubeCount (compileSplitId T):ℝ) := by exact_mod_cast scaledCubeCount_pos hne
  have hlog := lg_mono hp hvol
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog
  exact (hlog.trans_eq (mul_comm ..)).trans (by linarith only [hbound])

theorem compileSplitId_large_log (T : TileSet) (h : 51≤axisInputLog T.length) :
    let u := Real.logb 2 ((T.length:ℝ)+2)
    Real.logb 2 (scaledCubeCount (compileSplitId T):ℝ) ≤
      (2.303623*(Real.logb 2 u+Real.logb 2 (Real.logb 2 u))+11.5)*u := by
  let n := T.length
  let x := (n:ℝ)+2
  let u := Real.logb 2 x
  let g := Real.logb 2 u
  let a := splitAlphabetBudget T
  let v := Real.logb 2 ((a:ℝ)+4)
  let f := Real.logb 2 v
  have hn : 4≤T.length := by
    by_contra! hh
    have hm : axisInputLog T.length≤axisInputLog 3 :=
      Nat.log_mono_right (Nat.log_mono_right (by omega))
    have hz : axisInputLog 3=0 := by decide
    omega
  have hn' : 2≤T.length := by omega
  obtain ⟨ha,haxis⟩ := splitBudget_ge h
  have hu : 2≤u := log_input_ge n hn'
  obtain ⟨huv,hvu⟩ := log_input_add_four n hn'
  have huvg := lg_mono (show 0<u by linarith) huv
  have hvg : Real.logb 2 (Real.logb 2 ((n:ℝ)+4))≤g+1 := by
    have hh := lg_mono (show 0<Real.logb 2 ((n:ℝ)+4) by linarith)
      (show Real.logb 2 ((n:ℝ)+4)≤2*u by linarith)
    rwa [Real.logb_mul (by norm_num) (by linarith : u≠0),Real.logb_self_eq_one (by norm_num),add_comm (1:ℝ)] at hh
  have hng := (axis_log_comparison n hn).1
  have hn51 : (51:ℝ)≤axisInputLog n := by exact_mod_cast h
  have hg : 50≤g := by linarith only [hvg,hng,hn51]
  have hbig₀ := (axis_fallback_room n hn (show 48≤axisInputLog T.length by omega)).2
  have hbig : 500*g^3≤u := by
    have he := pow_le_pow_left₀ (show 0≤g by linarith) huvg 3
    linarith only [he,hbig₀,hvu,hu]
  have hvol := (compileSplitId_bound T h).2.2.2
  have hf₄₈ : 48≤f := (show (48:ℝ)≤axisInputLog a by exact_mod_cast haxis).trans (axis_log_comparison a ha).1
  have hvpos : 0<v := Real.logb_pos (by norm_num)
    (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have hv : v≤u/2+4*g+13 := budget_log_le T hn' ha
  have hg2 : 50*g^2≤g^3 := by nlinarith only [mul_nonneg (show 0≤g-50 by linarith) (sq_nonneg g)]
  have hg1 : 50*g≤g^2 := by nlinarith only [mul_nonneg (show 0≤g-50 by linarith) (show 0≤g by linarith)]
  have hvu' : v≤u := by linarith only [hv,hbig,hg,hg2,hg1]
  have hf : f≤g := lg_mono hvpos hvu'
  have hlg := lg_mono (show 0<f by linarith) hf
  have hsmall := (axis_log_remainders (g:=g) rfl (by linarith)).2
  have hpos : 0≤4.607245*(f+Real.logb 2 f)+21 := by
    linarith only [hf₄₈,Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤f by linarith)]
  have hrem : (4*g+13)*(4.607245*(g+Real.logb 2 g)+21)≤u := by
    have he := mul_le_mul_of_nonneg_left
      (show 4.607245*(g+Real.logb 2 g)+21≤6*g by linarith only [hsmall,hg])
      (show 0≤4*g+13 by linarith)
    nlinarith only [he,hbig,hg1,hg2]
  have hbound : v*(4.607245*(f+Real.logb 2 f)+21) ≤
      (2.303623*(g+Real.logb 2 g)+11.5)*u := by
    have hmul := mul_le_mul hv
      (show 4.607245*(f+Real.logb 2 f)+21≤4.607245*(g+Real.logb 2 g)+21 by linarith)
      hpos (by linarith)
    have hdiff : 0≤(g+Real.logb 2 g)*u :=
      mul_nonneg (by linarith [Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤g by linarith)]) (by linarith)
    nlinarith only [hmul,hrem,hdiff,hu]
  have hne := (compileSplitId_bound T h).1
  have hp : 0<(scaledCubeCount (compileSplitId T):ℝ) := by exact_mod_cast scaledCubeCount_pos hne
  have hlog := lg_mono hp hvol
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog
  exact (hlog.trans_eq (mul_comm ..)).trans hbound

def compileSplitIdTotal (T : TileSet) : Tile 3 :=
  if 51≤axisInputLog T.length then compileSplitId T else compileRankedTotal T

theorem compileSplitIdTotal_facts (T : TileSet) :
    compileSplitIdTotal T ≠ [] ∧ FaceConnected (compileSplitIdTotal T) ∧
      (TilesPlane T ↔ TranslationTiling.Tiles (compileSplitIdTotal T)) ∧
      ((compileSplitIdTotal T).length:ℝ) ≤ splitIdPublicBound T.length := by
  unfold compileSplitIdTotal
  split
  · rename_i h
    obtain ⟨hne,hconn,hiff,_⟩ := compileSplitId_bound T h
    exact ⟨hne,hconn,hiff,compileSplitId_public T h⟩
  · rename_i h
    obtain ⟨hne,hconn,hiff,_⟩ := compileRankedTotal_facts T
    exact ⟨hne,hconn,hiff,compileRankedTotal_split_bound T (Nat.lt_of_not_ge h)⟩

theorem compileSplitIdTotal_public_bound (T : TileSet) :
    ((compileSplitIdTotal T).length:ℝ) ≤ splitIdPublicBound T.length :=
  (compileSplitIdTotal_facts T).2.2.2

attribute [local irreducible] Primrec PrimrecPred Computable

private theorem pairList_primrec (out : Bool) : Primrec (pairList out) := by
  unfold pairList
  have hm : Primrec (fun T : TileSet => T.map (colorPair out)) := by
    apply mapList Primrec.id
    cases out <;> simp [colorPair] <;> fun_prop
  exact dedup_primrec.comp hm

theorem compileSplitId_computable : Computable compileSplitId := by
  let n := splitAlphabetBudget
  let m (T : TileSet) := 7*axisLengthParameter (n T)
  let k (T : TileSet) := rankedDigits (n T) (m T)
  have hn : Primrec n := by unfold n splitAlphabetBudget; fun_prop
  have hm : Primrec m := rankedWidth_primrec.comp hn
  have hk : Primrec k := rankedDigits_primrec.comp (hn.pair hm)
  have hw := RankedAxis.peakWeight_primrec.comp hm
  have ho := (pairList_primrec true).comp recode_primrec
  have hi := (pairList_primrec false).comp recode_primrec
  let args (T : TileSet) :=
    (recode T,pairList true (recode T),pairList false (recode T),k T,m T,RankedAxis.peakWeight (m T))
  have hargs : Primrec args := recode_primrec.pair (ho.pair (hi.pair (hk.pair (hm.pair hw))))
  exact (compileRankedProjectedWith_computable.comp hargs.to_comp).of_eq
    (by intro T; unfold args compileSplitId; rfl)

theorem compileSplitIdTotal_computable : Computable compileSplitIdTotal := by
  have hl := natLog_primrec 2 (by decide)
  have ht : Primrec (fun T : TileSet => decide (51≤axisInputLog T.length)) := by
    unfold axisInputLog
    fun_prop
  exact (Computable.cond ht.to_comp compileSplitId_computable compileRankedTotal_computable).of_eq
    (by intro T; by_cases h : 51≤axisInputLog T.length <;> simp [compileSplitIdTotal,h])

private def splitIdMidArgs (T : TileSet) (m : ℕ) : TileSet × List ColorPair × List ColorPair × ℕ × ℕ × ℕ :=
  let S := recode T
  (S,pairList true S,pairList false S,rankedDigits (splitAlphabetBudget T) m,m,RankedAxis.peakWeight m)

def compileSplitIdWith (T : TileSet) (m : ℕ) : Tile 3 :=
  let z := splitIdMidArgs T m
  compileRankedProjectedWith z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

set_option maxRecDepth 10000 in
theorem compileSplitIdWith_computable (m : ℕ) : Computable (fun T => compileSplitIdWith T m) := by
  let n := splitAlphabetBudget
  let k (T : TileSet) := rankedDigits (n T) m
  have hn : Primrec n := by unfold n splitAlphabetBudget; fun_prop
  have hk : Primrec k := by
    change Primrec (fun T : TileSet => rankedDigits (n T) m)
    exact rankedDigits_primrec.comp (g := fun T : TileSet => (n T,m)) (hn.pair (Primrec.const m))
  have ho := (pairList_primrec true).comp recode_primrec
  have hi := (pairList_primrec false).comp recode_primrec
  have hargs : Primrec (fun T => splitIdMidArgs T m) :=
    recode_primrec.pair (ho.pair (hi.pair (hk.pair (Primrec.const (m,RankedAxis.peakWeight m)))))
  unfold compileSplitIdWith
  exact compileRankedProjectedWith_computable.comp hargs.to_comp

abbrev compileSplitIdMid (T : TileSet) := compileSplitIdWith T 8

theorem compileSplitIdMid_computable : Computable compileSplitIdMid := compileSplitIdWith_computable 8

private theorem splitAlphabetBudget_four (T : TileSet) : 4≤splitAlphabetBudget T := by
  have hs : 1≤(sideLength T)^2 := Nat.one_le_pow _ _ (by unfold sideLength; omega)
  have hb : 1≤halfWidth T := by unfold halfWidth; exact le_max_left ..
  have he : 2≤(2:ℕ)^halfWidth T :=
    (show 2=(2:ℕ)^1 by decide) ▸ Nat.pow_le_pow_right (by decide) hb
  unfold splitAlphabetBudget
  calc
    4 = 1*(2*2) := by decide
    _ ≤ _ := Nat.mul_le_mul hs (Nat.mul_le_mul_left 2 he)

set_option maxRecDepth 10000 in
theorem compileSplitIdWith_facts (T : TileSet) (m : ℕ) (hm : 0<m) :
    compileSplitIdWith T m ≠ [] ∧ FaceConnected (compileSplitIdWith T m) ∧
    (TilesPlane T ↔ TranslationTiling.Tiles (compileSplitIdWith T m)) ∧
    scaledCubeCount (compileSplitIdWith T m) ≤ rankedEstimate (rankedDigits (splitAlphabetBudget T) m) m := by
  let S := recode T
  let n := splitAlphabetBudget T
  let w := RankedAxis.peakWeight m
  let r := RankedAxis.radix m w
  let k := rankedDigits n m
  have hr' : 1<r := ranked_radix_one_lt hm
  have hr : 0<r := by omega
  have hd : 0<r^k := Nat.pow_pos hr
  have hcap : n≤r^k :=
    (Nat.le_pow_clog hr' n).trans (Nat.pow_le_pow_right hr (le_max_right ..))
  have hp (out : Bool) (t : TileIn S) : ∃ i : Fin (r^k),
      pairAt (pairList out S) i.val=colorPair out t.val := by
    obtain ⟨i,hi,he⟩ := pairList_rep out t
    rw [pairList_length] at hi
    exact ⟨⟨i,hi.trans_le ((recode_alphabet_le T out).trans hcap)⟩,he⟩
  obtain ⟨hne,hconn,hiff,hvol⟩ := compileRankedProjectedWith_correct S (pairList true S) (pairList false S)
    k m w (RankedAxis.peakWeight_le m) rfl hd (recode_length_pos T) (hp true) (hp false)
  let F := compileRankedProjectedWith S (pairList true S) (pairList false S) k m w
  unfold compileSplitIdWith splitIdMidArgs
  change F ≠ [] ∧ FaceConnected F ∧ (TilesPlane T ↔ TranslationTiling.Tiles F) ∧
    scaledCubeCount F≤rankedEstimate k m
  exact ⟨hne,hconn,(recode_tilesPlane_iff T).symm.trans hiff,hvol⟩

theorem compileSplitIdMid_facts (T : TileSet) :
    compileSplitIdMid T ≠ [] ∧ FaceConnected (compileSplitIdMid T) ∧
    (TilesPlane T ↔ TranslationTiling.Tiles (compileSplitIdMid T)) ∧
    scaledCubeCount (compileSplitIdMid T) ≤ rankedEstimate (rankedDigits (splitAlphabetBudget T) 8) 8 :=
  compileSplitIdWith_facts T 8 (by decide)

private theorem widthEightRadixLower : 2^26≤RankedAxis.radix 8 (RankedAxis.peakWeight 8) := by
  have h := RankedAxis.pow_le_peak 8
  have he : (3*8+1)*(2:ℕ)^26≤15^8 := by decide
  exact Nat.le_of_mul_le_mul_left (he.trans h) (by decide)


private def intervalStart (b i : ℕ) : ℕ := (64+i)*2^(b-6)
private def intervalMaxDigits (b i : ℕ) : ℕ :=
  ((intervalStart b (i+1)+2)/2+4*(b+2)+13+25)/26

private theorem mid_interval {n : ℕ} (hb : 10≤axisInputLog n) :
    ∃ i<64, intervalStart (axisInputLog n) i≤Nat.log 2 n ∧
      Nat.log 2 n < intervalStart (axisInputLog n) (i+1) := by
  let l := Nat.log 2 n
  let b := axisInputLog n
  let p := (2:ℕ)^(b-6)
  have hp : 0<p := by positivity
  have hlog : l≠0 := by
    intro hz
    change 10≤Nat.log 2 l at hb
    rw [hz] at hb
    exact (by decide : ¬10≤Nat.log 2 0) hb
  have hbl : 2^b≤l := Nat.pow_log_le_self 2 hlog
  have hlb : l<2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
  have h64 : 64*p=2^b := by rw [show (64:ℕ)=2^6 by decide,←pow_add]; congr 1; omega
  have h128 : 128*p=2^(b+1) := by rw [show (128:ℕ)=2^7 by decide,←pow_add]; congr 1; omega
  have hlo : 64≤l/p := (Nat.le_div_iff_mul_le hp).mpr (h64.trans_le hbl)
  have hhi : l/p<128 := (Nat.div_lt_iff_lt_mul hp).mpr (hlb.trans_eq h128.symm)
  let i := l/p-64
  refine ⟨i,by unfold i; omega,?_⟩
  have he : 64+i=l/p := by unfold i; omega
  change (64+i)*p≤l ∧ l<(64+(i+1))*p
  rw [he,show 64+(i+1)=l/p+1 by omega]
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)⟩

private theorem interval_maxDigits_bound (T : TileSet) (hb : 10≤axisInputLog T.length) {i : ℕ}
    (hi : i<64) (hhi : Nat.log 2 T.length < intervalStart (axisInputLog T.length) (i+1)) :
    rankedDigits (splitAlphabetBudget T) 8 ≤ intervalMaxDigits (axisInputLog T.length) i := by
  let n := T.length
  let b := axisInputLog n
  let l := Nat.log 2 n
  let x := (n:ℝ)+2
  let u := Real.logb 2 x
  let A := splitAlphabetBudget T
  let H := intervalStart b (i+1)
  let V := (H+2)/2+4*(b+2)+13
  let K := intervalMaxDigits b i
  have hn : 2≤n := by
    by_contra! h
    have he : axisInputLog n≤axisInputLog 1 :=
      Nat.log_mono_right (Nat.log_mono_right (by omega))
    exact (by decide : ¬10≤axisInputLog 1) (hb.trans he)
  have hu0 : 0<u := by unfold u x; exact Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hu : u≤(H:ℝ)+1 := by
    have hnl : n<2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hh : n+2≤2^(l+2) := by
      rw [show l+2=l+1+1 by omega,pow_succ]
      have hp : 1≤(2:ℕ)^(l+1) := Nat.one_le_pow _ _ (by decide)
      omega
    have h := lg_mono (show 0<x by unfold x; positivity)
      (show x≤(2:ℝ)^(l+2) by unfold x; exact_mod_cast hh)
    rw [lg_two_pow] at h
    have hℕ : l+2≤H+1 := by change l < H at hhi; omega
    exact h.trans (by exact_mod_cast hℕ)
  have hH : H≤2^(b+1) := by
    change (64+(i+1))*2^(b-6)≤2^(b+1)
    rw [show b+1=7+(b-6) by change 10≤b at hb; omega,pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have hg : Real.logb 2 u≤(b:ℝ)+2 := by
    have h₁ : H+1≤2^(b+2) := by
      rw [show b+2=b+1+1 by omega,pow_succ]
      have hp : 1≤(2:ℕ)^(b+1) := Nat.one_le_pow _ _ (by decide)
      omega
    have h := lg_mono hu0 (hu.trans (by exact_mod_cast h₁ : (H:ℝ)+1≤(2:ℝ)^(b+2)))
    rwa [lg_two_pow,Nat.cast_add,Nat.cast_ofNat] at h
  have hV : Real.logb 2 ((A:ℝ)+4)≤V := by
    have h := budget_log_le T hn (splitAlphabetBudget_four T)
    change Real.logb 2 ((A:ℝ)+4)≤u/2+4*Real.logb 2 u+13 at h
    have h₁ : (H:ℝ)+1≤2*((((H+2)/2:ℕ)):ℝ) := by exact_mod_cast (show H+1≤2*((H+2)/2) by omega)
    unfold V
    push_cast
    linarith
  have hK : V≤26*K := by dsimp [K,intervalMaxDigits,V,H]; omega
  have hKpos : 1≤K := by unfold V at hK; omega
  have hlog : Real.logb 2 ((A:ℝ)+4)≤(26*K:ℕ) :=
    hV.trans (by exact_mod_cast hK)
  have hA : A≤(2:ℕ)^(26*K) := by
    have hh : Real.logb 2 ((A:ℝ)+4)≤Real.logb 2 ((2:ℝ)^(26*K)) := by rwa [lg_two_pow]
    have hh' := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp hh
    exact_mod_cast (show (A:ℝ)≤(2:ℝ)^(26*K) by linarith)
  apply max_le hKpos
  apply (Nat.clog_le_iff_le_pow (ranked_radix_one_lt (by decide))).mpr
  rw [pow_mul] at hA
  exact hA.trans (Nat.pow_le_pow_left widthEightRadixLower _)

private theorem lg_natLog_pow_lower (m : ℕ) (hm : 0<m) :
    (Nat.log 2 (m^4):ℝ)≤4*Real.logb 2 (m:ℝ) := by
  have h := lg_natLog_le (Nat.pow_pos hm (n:=4))
  simpa only [Nat.cast_pow,Real.logb_pow,Nat.cast_ofNat] using h

/-- A finite interval certificate suffices without evaluating the selected tiling. -/
theorem compileSplitIdMid_log_le (T : TileSet) (hb : 10≤axisInputLog T.length) (r : ℕ → ℕ)
    (hR : ∀ k K : ℕ, k≤K → rankedEstimate k 8≤2^r K)
    (hcert : ∀ b i : ℕ, 10≤b → b≤50 → i<64 →
      let L := intervalStart b i
      let K := intervalMaxDigits b i
      4000000*r K≤4000000*581+L*(4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (b^4))))
    (hhi : axisInputLog T.length≤50) :
    let u := Real.logb 2 ((T.length:ℝ)+2)
    Real.logb 2 (scaledCubeCount (compileSplitIdMid T):ℝ) ≤
      (2.303623*(Real.logb 2 u+Real.logb 2 (Real.logb 2 u))+88)*u+581 := by
  let n := T.length
  let b := axisInputLog n
  let u := Real.logb 2 ((n:ℝ)+2)
  let g := Real.logb 2 u
  obtain ⟨i,hi,hlo,hhi'⟩ := mid_interval hb
  let L := intervalStart b i
  let K := intervalMaxDigits b i
  have hL : 0<L := by unfold L intervalStart; positivity
  have hn : 2≤n := by
    by_contra! h
    have he : axisInputLog n≤axisInputLog 1 :=
      Nat.log_mono_right (Nat.log_mono_right (by omega))
    exact (by decide : ¬10≤axisInputLog 1) (hb.trans he)
  have hLu : (L:ℝ)≤u :=
    (show (L:ℝ)≤Nat.log 2 n by exact_mod_cast hlo).trans
      ((lg_natLog_le (by omega : 0<n)).trans (lg_mono (by positivity) (by linarith)))
  have hLg : Real.logb 2 (L:ℝ)≤g := lg_mono (by positivity) hLu
  have hlogn : 0<Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega : n≠0)).mpr (by simpa using hn)
  have hbg : (b:ℝ)≤g :=
    (lg_natLog_le hlogn).trans (lg_mono (by positivity) ((lg_natLog_le (by omega : 0<n)).trans
      (lg_mono (show 0<(n:ℝ) by positivity) (by linarith))))
  have hblg : Real.logb 2 (b:ℝ)≤Real.logb 2 g := lg_mono (by positivity) hbg
  have hcert' := hcert b i hb hhi hi
  have hcertℝ : (4000000:ℝ)*r K≤4000000*581+(L:ℝ)*(4000000*88+2303623*
      ((Nat.log 2 (L^4):ℝ)+Nat.log 2 (b^4))) := by exact_mod_cast hcert'
  have hLL : (Nat.log 2 (L^4):ℝ)≤4*g :=
    (lg_natLog_pow_lower L hL).trans (mul_le_mul_of_nonneg_left hLg (by norm_num))
  have hBB : (Nat.log 2 (b^4):ℝ)≤4*Real.logb 2 g :=
    (lg_natLog_pow_lower b (by change 10≤b at hb; omega)).trans (mul_le_mul_of_nonneg_left hblg (by norm_num))
  have hcoef : 0≤2.303623*(g+Real.logb 2 g)+88 := by
    have hg : 10≤g := (show (10:ℝ)≤b by exact_mod_cast hb).trans hbg
    have hlg := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤g by linarith)
    linarith
  have hE : (r K:ℝ)≤(2.303623*(g+Real.logb 2 g)+88)*u+581 := by
    have h₁ := mul_le_mul_of_nonneg_left (show
      4000000*88+2303623*((Nat.log 2 (L^4):ℝ)+Nat.log 2 (b^4)) ≤
        4000000*(2.303623*(g+Real.logb 2 g)+88) by linarith) (show 0≤(L:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hLu hcoef
    nlinarith only [hcertℝ,h₁,h₂]
  have hK := interval_maxDigits_bound T hb hi hhi'
  obtain ⟨hne,_,_,hvol⟩ := compileSplitIdMid_facts T
  have hpos : 0 < (scaledCubeCount (compileSplitIdMid T):ℝ) := by exact_mod_cast scaledCubeCount_pos hne
  have h := lg_mono hpos (show (scaledCubeCount (compileSplitIdMid T):ℝ)≤(2:ℝ)^r K by
    exact_mod_cast hvol.trans (hR _ K hK))
  rw [lg_two_pow] at h
  exact h.trans hE

end
end TranslationTiling.Compiler.Size
