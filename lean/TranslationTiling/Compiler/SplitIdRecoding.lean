import TranslationTiling.Compiler.SplitIdLookup
import TranslationTiling.Compiler.PeriodicWangBlocks
import TranslationTiling.FiniteCompiler.Effective.SlotParameterEvaluation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

namespace TranslationTiling.Compiler.SplitIdLookup

open LeanWang PeriodicWangLayout

def halfWidth (T : TileSet) : ℕ := max 1 ((Nat.clog 2 T.length + 1) / 2)
def colorWidth (T : TileSet) : ℕ := max 1 (Nat.clog 2 (2*T.length))
def sideLength (T : TileSet) : ℕ := (8*halfWidth T+9)*colorWidth T+3

instance splitIdSideLength_neZero (T : TileSet) : NeZero (sideLength T) :=
  ⟨by unfold sideLength; omega⟩

private def sourceColor (side : Fin 4) (t : WangTile) := edgeValue t side

private def polarity (side : Fin 4) : Fin 2 := ⟨side.val % 2,by omega⟩

private def palette (T : TileSet) (parity : Fin 2) : List ℕ :=
  T.flatMap fun u => [edgeValue u ⟨parity.val,by omega⟩,edgeValue u ⟨parity.val+2,by omega⟩]

private def colorCode (T : TileSet) (side : Fin 4) (t : WangTile) : ℕ :=
  (palette T (polarity side)).idxOf (sourceColor side t)

private theorem palette_mem (T : TileSet) (side : Fin 4) (t : WangTile) (ht : t ∈ T) :
    sourceColor side t ∈ palette T (polarity side) := by
  unfold palette
  refine List.mem_flatMap.mpr ⟨t,ht,?_⟩
  fin_cases side <;> simp [sourceColor,polarity]

private theorem colorCode_lt (T : TileSet) (side : Fin 4) (t : WangTile) (ht : t ∈ T) :
    colorCode T side t < 2^(colorWidth T) := by
  have h := List.idxOf_lt_length_of_mem (palette_mem T side t ht)
  have hlen : (palette T (polarity side)).length = 2*T.length := by
    simp [palette,List.length_flatMap,Nat.mul_comm]
  rw [hlen] at h
  exact h.trans_le ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

theorem colors_match_iff (T : TileSet) {a b : WangTile} (ha : a ∈ T) (hb : b ∈ T)
    {s t : Fin 4} (hst : s.val % 2 = t.val % 2) :
    (∀ i < colorWidth T, (colorCode T s a).testBit i = (colorCode T t b).testBit i) ↔
      sourceColor s a = sourceColor t b := by
  have he : polarity s = polarity t := Fin.ext hst
  constructor
  · intro h
    have eq : colorCode T s a = colorCode T t b := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < colorWidth T
      · exact h i hi
      · have hpow : 2^(colorWidth T) ≤ 2^i := Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)
        rw [Nat.testBit_eq_false_of_lt ((colorCode_lt T s a ha).trans_le hpow),
          Nat.testBit_eq_false_of_lt ((colorCode_lt T t b hb).trans_le hpow)]
    unfold colorCode at eq
    rw [← he] at eq
    exact (List.idxOf_inj (palette_mem T s a ha)).mp eq
  · intro h i _
    simp [colorCode,he,h]

private def lookupRow (T : TileSet) : ℕ := 2*halfWidth T+1
private def stripStart (T : TileSet) (j : ℕ) : ℕ :=
  colorWidth T+2+j*(2*halfWidth T+2)

private def stripIndex (T : TileSet) (x : ℕ) : ℕ :=
  (x-(colorWidth T+2))/(2*halfWidth T+2)

private def stripOffset (T : TileSet) (x : ℕ) : ℕ := x-stripStart T (stripIndex T x)
private def center (T : TileSet) (j : ℕ) : ℕ := stripStart T j+halfWidth T
private def bus (T : TileSet) (i : ℕ) : ℕ := if i < halfWidth T then i else i-1
private def colorNet (T : TileSet) (j : ℕ) : ℕ := 2*halfWidth T+j

private def turn (T : TileSet) (j : ℕ) : ℕ :=
  let d := colorWidth T
  lookupRow T + 1 + j%d + (if j/d=1 then d else if j/d=3 then 2*d else 0)

/-- Horizontal edge nets, indexed by the boundary between columns (x-1) and (x). -/
private def horizontal (T : TileSet) (x y : ℕ) : Option ℕ :=
  let b := halfWidth T
  let d := colorWidth T
  let k := y-(lookupRow T+1)
  if 0<y ∧ y≤2*b then
    if d+1<x ∧ x≤sideLength T-2 then some (y-1) else none
  else if lookupRow T<y ∧ k<d then
    if x≤center T k then some (colorNet T k)
    else if center T (2*d+k)<x then some (colorNet T (2*d+k)) else none
  else if d≤k ∧ k<2*d then
    if k-d+1<x ∧ x≤center T k then some (colorNet T k) else none
  else if 2*d≤k ∧ k<3*d then
    let j := k+d
    if k-2*d+1<x ∧ x≤center T j then some (colorNet T j) else none
  else none

/-- Vertical edge nets, indexed by the boundary between rows (y-1) and (y). -/
private def vertical (T : TileSet) (x y : ℕ) : Option ℕ :=
  let b := halfWidth T
  let d := colorWidth T
  if 0<x ∧ x≤d then
    if y≤turn T (d+(x-1)) then some (colorNet T (d+(x-1)))
    else if turn T (3*d+(x-1))<y then some (colorNet T (3*d+(x-1))) else none
  else
    let j := stripIndex T x
    let i := stripOffset T x
    if d+2≤x ∧ j<4*d ∧ i≤2*b then
      if i=b then
        if lookupRow T<y ∧ y≤turn T j then some (colorNet T j) else none
      else
        if bus T i+1<y ∧ y≤lookupRow T then some (bus T i) else none
    else none

private def ports (T : TileSet) (x y : ℕ) : Fin 4 → Option ℕ :=
  ![horizontal T x y,vertical T x y,horizontal T (x+1) y,vertical T x (y+1)]

/-- It suffices to use a horizontal lookup row. The input buses run below
the row and the output turns are above it. -/
def rules (T : TileSet) (p : Role (sideLength T)) : TileSet :=
  let b := halfWidth T
  let d := colorWidth T
  let x := p.1.val
  let y := p.2.val
  let j := stripIndex T x
  let i := stripOffset T x
  if hj : y=lookupRow T ∧ d+2 ≤ x ∧ j < 4*d ∧ i < 2*b+1 then
    if i=b then
      lookup T (2^b) (colorCode T ⟨j/d,by
        have hd : 0 < d := lt_of_lt_of_le (by decide) (le_max_left ..)
        exact (Nat.div_lt_iff_lt_mul hd).mpr hj.2.2.1⟩) (j%d)
    else if i<b then converter (2^b) i (i=0) false
    else converter (2^b) (i-b-1) false (i=2*b)
  else wires (ports T x y)


private theorem rules_at_strip (T : TileSet) (p : Role (sideLength T)) {j i : ℕ}
    (hj : j < 4*colorWidth T) (hi : i < 2*halfWidth T+1)
    (hx : p.1.val = stripStart T j+i) (hy : p.2.val = lookupRow T) :
    rules T p =
      if i=halfWidth T then
        lookup T (2^halfWidth T) (colorCode T ⟨j/colorWidth T,by
          have hd : 0 < colorWidth T := (by decide : 0 < 1).trans_le (le_max_left ..)
          exact (Nat.div_lt_iff_lt_mul hd).mpr hj⟩) (j%colorWidth T)
      else if i<halfWidth T then converter (2^halfWidth T) i (i=0) false
      else converter (2^halfWidth T) (i-halfWidth T-1) false (i=2*halfWidth T) := by
  have hstart : colorWidth T+2 ≤ stripStart T j+i := by unfold stripStart; omega
  have hquot : (stripStart T j+i-(colorWidth T+2))/(2*halfWidth T+2) = j := by
    rw [show stripStart T j+i-(colorWidth T+2)=i+(2*halfWidth T+2)*j by
      unfold stripStart
      rw [Nat.mul_comm j]
      omega]
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega)]
    simp
  unfold rules
  dsimp only
  simp [hx,hy,stripIndex,stripOffset,hquot,hstart,hj,hi]

/-- The finite list of position-tagged Wang tiles for the split-ID layout. -/
def recode (T : TileSet) : TileSet := PeriodicWangLayout.tiles (rules T)


theorem halfWidth_capacity (T : TileSet) : T.length ≤ 2^(halfWidth T)*2^(halfWidth T) := by
  rw [← pow_add]
  apply (Nat.le_pow_clog (by decide : 1 < 2) _).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold halfWidth
  have h := le_max_right 1 ((Nat.clog 2 T.length + 1) / 2)
  omega

theorem recode_alphabet_le (T : TileSet) (outgoing : Bool) :
    (alphabet outgoing (recode T)).card ≤ sideLength T^2 * (2*2^(halfWidth T)) := by
  apply alphabet_card_le
  intro p
  unfold rules
  dsimp only
  split
  · split
    · exact lookup_alphabet_le _ _ (by exact Nat.two_pow_pos _) (halfWidth_capacity T) _ _ outgoing
    · split <;> exact (converter_alphabet_le ..).trans (by omega)
  · exact (wires_alphabet_le _ _).trans (by
      have h : 2^1 ≤ 2^(halfWidth T) :=
        Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_max_left ..)
      omega)


theorem halfWidth_square_le (T : TileSet) (hT : 0 < T.length) :
    (2^(halfWidth T))^2 ≤ 4*T.length := by
  by_cases hn : 1 < T.length
  · let c := Nat.clog 2 T.length
    have hc : 0 < c := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using hn)
    have hsmall : 2^(c-1) < T.length := Nat.pow_pred_clog_lt_self (by decide) hn
    have he : 2*halfWidth T ≤ c-1+2 := by
      unfold halfWidth
      change 2 * max 1 ((c+1)/2) ≤ c-1+2
      omega
    calc
      _ = 2^(2*halfWidth T) := by rw [← pow_mul,Nat.mul_comm]
      _ ≤ 2^(c-1+2) := Nat.pow_le_pow_right (by decide) he
      _ = 4*2^(c-1) := by rw [pow_add,Nat.mul_comm]; rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall.le
  · have he : T.length = 1 := by omega
    norm_num [halfWidth,he]

theorem recode_alphabets_product_le (T : TileSet) (hT : 0 < T.length) :
    (alphabet false (recode T)).card * (alphabet true (recode T)).card ≤
      16*T.length*sideLength T^4 := by
  calc
    _ ≤ (sideLength T^2 * (2*2^(halfWidth T)))^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (recode_alphabet_le T false) (recode_alphabet_le T true)
    _ = 4*(2^(halfWidth T))^2*sideLength T^4 := by ring
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right (sideLength T^4)
        (Nat.mul_le_mul_left 4 (halfWidth_square_le T hT))
      simpa only [← Nat.mul_assoc] using h


private theorem half_pos (T : TileSet) : 0 < halfWidth T := by
  unfold halfWidth
  omega

private theorem color_pos (T : TileSet) : 0 < colorWidth T := by
  unfold colorWidth
  omega

private theorem height_room (T : TileSet) :
    lookupRow T+3*colorWidth T+1 < sideLength T := by
  have h := Nat.mul_le_mul_left (8*halfWidth T+6) (color_pos T)
  unfold lookupRow sideLength
  rw [show (8*halfWidth T+9)*colorWidth T =
    (8*halfWidth T+6)*colorWidth T+3*colorWidth T by ring]
  omega

private theorem strip_room (T : TileSet) {j i : ℕ}
    (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T) :
    stripStart T j+i < sideLength T-2 := by
  have h := Nat.mul_le_mul_right (2*halfWidth T+2) (Nat.succ_le_of_lt hj)
  rw [Nat.succ_eq_add_one,Nat.add_mul] at h
  unfold stripStart sideLength
  rw [show (8*halfWidth T+9)*colorWidth T =
    4*colorWidth T*(2*halfWidth T+2)+colorWidth T by ring]
  omega

private theorem strip_index_offset (T : TileSet) (j i : ℕ)
    (hi : i < 2*halfWidth T+2) :
    stripIndex T (stripStart T j+i)=j ∧ stripOffset T (stripStart T j+i)=i := by
  have hquot : stripIndex T (stripStart T j+i)=j := by
    unfold stripIndex
    rw [show stripStart T j+i-(colorWidth T+2)=i+(2*halfWidth T+2)*j by
      unfold stripStart
      rw [Nat.mul_comm j]
      omega]
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hi]
    simp
  refine ⟨hquot,?_⟩
  simp [stripOffset,hquot]

private def coord (T : TileSet) (x y : ℕ) : Role (sideLength T) := (x,y)
private def BlockArray (T : TileSet) := Plane × Role (sideLength T) → WangTile

private def localTile {T : TileSet} (a : BlockArray T) (p : Plane) (x y : ℕ) :=
  a (p,coord T x y)

private structure Blocks (T : TileSet) (a : BlockArray T) : Prop where
  mem : ∀ p, a p ∈ rules T p.2
  east : ∀ p, (a p).HMatches (a (stepEast p))
  north : ∀ p, (a p).VMatches (a (stepNorth p))

private theorem Blocks.adjE {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) (x y : ℕ) (hx : x+1<sideLength T) :
    (localTile a p x y).e = (localTile a p (x+1) y).w := by
  have he := h.east (p,coord T x y)
  have hx' := Nat.lt_of_succ_lt hx
  simpa [localTile,stepEast,coord,ZMod.val_cast_of_lt hx',hx,LeanWang.WangTile.HMatches] using he

private theorem Blocks.adjN {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) (x y : ℕ) (hy : y+1<sideLength T) :
    (localTile a p x y).n = (localTile a p x (y+1)).s := by
  have he := h.north (p,coord T x y)
  have hy' := Nat.lt_of_succ_lt hy
  simpa [localTile,stepNorth,coord,ZMod.val_cast_of_lt hy',hy,LeanWang.WangTile.VMatches] using he

private theorem Blocks.wire {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {x y : ℕ} (hx : x<sideLength T) (hy : y<sideLength T)
    (hw : y ≠ lookupRow T ∨ x<colorWidth T+2) :
    localTile a p x y ∈ wires (ports T x y) := by
  have hr := h.mem (p,coord T x y)
  have hn : ¬ (y=lookupRow T ∧ colorWidth T+2≤x ∧
      stripIndex T x<4*colorWidth T ∧ stripOffset T x≤2*halfWidth T) := by
    rcases hw with hw | hw
    · exact fun he => hw he.1
    · exact fun he => (not_le_of_gt hw) he.2.1
  simpa [localTile,rules,coord,ZMod.val_cast_of_lt hx,ZMod.val_cast_of_lt hy,hn] using hr

private theorem wired_eq {p : Fin 4 → Option ℕ} {t : WangTile} {i j : Fin 4} {k : ℕ}
    (h : t ∈ wires p) (hi : p i = some k) (hj : p j = some k) :
    edgeValue t i = edgeValue t j := by
  simpa [hi,hj] using (mem_wires p t).mp h |>.2 i j

private theorem Blocks.wire_h {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {x x' y k : ℕ}
    (hxx' : x≤x') (hx' : x'<sideLength T)
    (hw : ∀ z, x<z → z≤x' → localTile a p z y ∈ wires (ports T z y))
    (hp : ∀ z, x<z → z≤x'+1 → horizontal T z y = some k) :
    (localTile a p x y).e = (localTile a p x' y).e := by
  induction x' with
  | zero => have : x = 0 := by omega
            subst x
            rfl
  | succ u ih =>
    by_cases hu : x=u+1
    · subst x
      rfl
    have hxu : x≤u := by omega
    rw [ih hxu (by omega) (fun z hz hzu => hw z hz (by omega))
      (fun z hz hzu => hp z hz (by omega)),h.adjE p u y hx']
    exact wired_eq (hw _ (by omega) le_rfl) (i:=0) (j:=2) (hp (u+1) (by omega) (by omega))
      (hp (u+2) (by omega) (by omega))

private theorem Blocks.wire_v {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {x y y' k : ℕ}
    (hyy' : y≤y') (hy' : y'<sideLength T)
    (hw : ∀ z, y<z → z≤y' → localTile a p x z ∈ wires (ports T x z))
    (hp : ∀ z, y<z → z≤y'+1 → vertical T x z = some k) :
    (localTile a p x y).n = (localTile a p x y').n := by
  induction y' with
  | zero => have : y = 0 := by omega
            subst y
            rfl
  | succ u ih =>
    by_cases hu : y=u+1
    · subst y
      rfl
    have hyu : y≤u := by omega
    rw [ih hyu (by omega) (fun z hz hzu => hw z hz (by omega))
      (fun z hz hzu => hp z hz (by omega)),h.adjN p x u hy']
    exact wired_eq (hw _ (by omega) le_rfl) (i:=1) (j:=3) (hp (u+1) (by omega) (by omega))
      (hp (u+2) (by omega) (by omega))


private theorem bus_row_lt (T : TileSet) {i : ℕ} (hi : i≤2*halfWidth T)
    (hne : i ≠ halfWidth T) : bus T i+1 < lookupRow T := by
  unfold bus lookupRow
  split <;> omega

private theorem horizontal_bus (T : TileSet) {i x : ℕ}
    (hi : i<2*halfWidth T) (hx : colorWidth T+1<x) (hx' : x≤sideLength T-2) :
    horizontal T x (i+1) = some i := by
  simp [horizontal,show i+1≤2*halfWidth T by omega,hx,hx']

private theorem vertical_tap (T : TileSet) {j i y : ℕ}
    (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T) (hne : i ≠ halfWidth T)
    (hy : bus T i+1<y) (hy' : y≤lookupRow T) :
    vertical T (stripStart T j+i) y = some (bus T i) := by
  obtain ⟨h₁,h₂⟩ := strip_index_offset T j i (by omega)
  have hs : colorWidth T+2≤stripStart T j+i := by unfold stripStart; omega
  simp [vertical,h₁,h₂,hs,show ¬(stripStart T j+i≤colorWidth T) by omega,hj,hi,hne,hy,hy']

private theorem vertical_center (T : TileSet) {j y : ℕ} (hj : j<4*colorWidth T)
    (hy : lookupRow T<y) (hy' : y≤turn T j) :
    vertical T (center T j) y = some (colorNet T j) := by
  obtain ⟨h₁,h₂⟩ := strip_index_offset T j (halfWidth T) (by omega)
  have hx : colorWidth T+2≤center T j := by unfold center stripStart; omega
  unfold center at hx ⊢
  simp [vertical,h₁,h₂,hx,show ¬(stripStart T j+halfWidth T≤colorWidth T) by omega,hj,hy,hy',
    show halfWidth T≤2*halfWidth T by omega]

private theorem Blocks.tap {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j i : ℕ} (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T)
    (hne : i ≠ halfWidth T) :
    (localTile a p (colorWidth T+1) (bus T i+1)).e =
      (localTile a p (stripStart T j+i) (lookupRow T)).s := by
  let x := stripStart T j+i
  let y := bus T i+1
  let Y := lookupRow T
  have hx : x<sideLength T-2 := strip_room T hj hi
  have hx₀ : colorWidth T+1<x := by dsimp [x,stripStart]; omega
  have hy : y<Y := bus_row_lt T hi hne
  have hy₀ : bus T i<2*halfWidth T := by dsimp [y,Y,lookupRow] at hy; omega
  have hY : Y<sideLength T := by have := height_room T; dsimp [Y]; omega
  have ha := h.wire_h p (x:=colorWidth T+1) (x':=x) (y:=y) (k:=bus T i)
    (by omega) (by omega)
    (fun z _ hz => h.wire p (by omega) (by omega) (Or.inl (by omega)))
    (fun z hz hz' => horizontal_bus T hy₀ hz (by omega))
  have hb : (localTile a p x y).e = (localTile a p x y).n :=
    wired_eq (h.wire p (by omega) (by omega) (Or.inl (by omega))) (i:=2) (j:=3)
      (horizontal_bus T hy₀ (by omega : colorWidth T+1<x+1) (by omega : x+1≤sideLength T-2))
      (vertical_tap T hj hi hne (show bus T i+1<y+1 by dsimp [y]; omega) (by omega : y+1≤Y))
  have hc := h.wire_v p (x:=x) (y:=y) (y':=Y-1) (k:=bus T i)
    (by omega) (by omega)
    (fun z _ hz => h.wire p (by omega) (by omega) (Or.inl (by omega)))
    (fun z hz hz' => vertical_tap T hj hi hne hz (by omega))
  have hd := h.adjN p x (Y-1) (by omega)
  rw [show Y-1+1=Y by omega] at hd
  exact ha.trans (hb.trans (hc.trans hd))


private theorem side_index (T : TileSet) (s : Fin 4) {i : ℕ} (hi : i<colorWidth T) :
    s.val*colorWidth T+i < 4*colorWidth T := by
  have he := Nat.mul_le_mul_right (colorWidth T) s.isLt
  rw [Nat.succ_eq_add_one,Nat.add_mul] at he
  omega

private theorem side_div_mod (T : TileSet) (s i : ℕ) (hi : i<colorWidth T) :
    (s*colorWidth T+i)/colorWidth T=s ∧ (s*colorWidth T+i)%colorWidth T=i := by
  rw [Nat.mul_comm s, Nat.add_comm]
  exact ⟨by rw [Nat.add_mul_div_left _ _ (color_pos T),Nat.div_eq_of_lt hi]; simp,
    by simp [Nat.add_mod,Nat.mod_eq_of_lt hi]⟩

private theorem turn_at (T : TileSet) (s : ℕ) {i : ℕ} (hi : i<colorWidth T) :
    turn T (s*colorWidth T+i)=lookupRow T+1+i+(if s=1 then colorWidth T else
      if s=3 then 2*colorWidth T else 0) := by
  obtain ⟨ha,hb⟩ := side_div_mod T s i hi
  simp [turn,ha,hb]

private theorem center_lt (T : TileSet) {j : ℕ} (hj : j<4*colorWidth T) :
    center T j<sideLength T-2 := strip_room T hj (by omega)

private theorem center_gt_margin (T : TileSet) (j : ℕ) : colorWidth T+1<center T j := by
  unfold center stripStart
  omega

private theorem center_mono (T : TileSet) : Monotone (center T) := by
  intro i j hij
  unfold center stripStart
  have h := Nat.mul_le_mul_right (2*halfWidth T+2) hij
  omega

private theorem horizontal_above (T : TileSet) (x k : ℕ) :
    horizontal T x (lookupRow T+1+k) =
      if k<colorWidth T then
        if x≤center T k then some (colorNet T k)
        else if center T (2*colorWidth T+k)<x then some (colorNet T (2*colorWidth T+k)) else none
      else if colorWidth T≤k ∧ k<2*colorWidth T then
        if k-colorWidth T+1<x ∧ x≤center T k then some (colorNet T k) else none
      else if 2*colorWidth T≤k ∧ k<3*colorWidth T then
        if k-2*colorWidth T+1<x ∧ x≤center T (k+colorWidth T) then
          some (colorNet T (k+colorWidth T)) else none
      else none := by
  have hr : ¬ (lookupRow T+1+k ≤ 2*halfWidth T) := by
    unfold lookupRow
    omega
  simp [horizontal,hr,show lookupRow T<lookupRow T+1+k by omega]

private theorem horizontal_west (T : TileSet) {i x : ℕ} (hi : i<colorWidth T)
    (hx : x≤center T i) :
    horizontal T x (turn T i) = some (colorNet T i) := by
  rw [show turn T i=lookupRow T+1+i by simpa using turn_at T 0 hi]
  simp [horizontal_above,hi,hx]

private theorem horizontal_east (T : TileSet) {i x : ℕ} (hi : i<colorWidth T)
    (hx : center T (2*colorWidth T+i)<x) :
    horizontal T x (turn T (2*colorWidth T+i)) = some (colorNet T (2*colorWidth T+i)) := by
  rw [show turn T (2*colorWidth T+i)=lookupRow T+1+i by simpa using turn_at T 2 hi]
  have hle := center_mono T (show i≤2*colorWidth T+i by omega)
  simp [horizontal_above,hi,hx,show ¬(x≤center T i) by omega]

private theorem horizontal_south (T : TileSet) {i x : ℕ} (hi : i<colorWidth T)
    (hx : i+1<x) (hx' : x≤center T (colorWidth T+i)) :
    horizontal T x (turn T (colorWidth T+i)) = some (colorNet T (colorWidth T+i)) := by
  rw [show turn T (colorWidth T+i)=lookupRow T+1+i+colorWidth T by
    simpa using turn_at T 1 hi]
  rw [add_assoc,add_comm i, horizontal_above]
  have h := show colorWidth T ≤ colorWidth T+i ∧ colorWidth T+i<2*colorWidth T by omega
  simp [h,hx,hx',show ¬(colorWidth T+i<colorWidth T) by omega]

private theorem horizontal_north (T : TileSet) {i x : ℕ} (hi : i<colorWidth T)
    (hx : i+1<x) (hx' : x≤center T (3*colorWidth T+i)) :
    horizontal T x (turn T (3*colorWidth T+i)) = some (colorNet T (3*colorWidth T+i)) := by
  rw [show turn T (3*colorWidth T+i)=lookupRow T+1+i+2*colorWidth T by
    simpa using turn_at T 3 hi]
  rw [add_assoc,add_comm i, horizontal_above]
  have h := show 2*colorWidth T ≤ 2*colorWidth T+i ∧ 2*colorWidth T+i<3*colorWidth T by omega
  have he : 2*colorWidth T+i+colorWidth T=3*colorWidth T+i := by omega
  simp [h,hx,hx',he,show ¬(2*colorWidth T+i<colorWidth T) by omega,
    show ¬(2*colorWidth T+i<2*colorWidth T) by omega]

private theorem vertical_south (T : TileSet) {i y : ℕ} (hi : i<colorWidth T)
    (hy : y≤turn T (colorWidth T+i)) :
    vertical T (i+1) y = some (colorNet T (colorWidth T+i)) := by
  simp [vertical,hy,show i+1≤colorWidth T by omega]

private theorem vertical_north (T : TileSet) {i y : ℕ} (hi : i<colorWidth T)
    (hy : turn T (3*colorWidth T+i)<y) :
    vertical T (i+1) y = some (colorNet T (3*colorWidth T+i)) := by
  have he : turn T (colorWidth T+i) ≤ turn T (3*colorWidth T+i) := by
    rw [show turn T (colorWidth T+i)=lookupRow T+1+i+colorWidth T by
      simpa using turn_at T 1 hi]
    rw [show turn T (3*colorWidth T+i)=lookupRow T+1+i+2*colorWidth T by
      simpa using turn_at T 3 hi]
    omega
  simp [vertical,hy,show i+1≤colorWidth T by omega,show ¬(y≤turn T (colorWidth T+i)) by omega]

private theorem turn_bounds (T : TileSet) (s : Fin 4) {i : ℕ} (hi : i<colorWidth T) :
    lookupRow T < turn T (s.val*colorWidth T+i) ∧
      turn T (s.val*colorWidth T+i)<sideLength T-1 := by
  rw [turn_at T _ hi]
  have h := height_room T
  split_ifs <;> omega


private theorem mem_converter {t : WangTile} {q i : ℕ} {w e : Bool} :
    t ∈ converter q i w e ↔ ∃ u<q, t.s=(u.testBit i).toNat ∧
      t.w=(if w then 0 else u) ∧ t.e=(if e then 0 else u) ∧ t.n=0 := by
  simp only [converter,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl,rfl,rfl,rfl⟩
  · rintro ⟨u,hu,hs,hw,he,hn⟩
    refine ⟨u,hu,?_⟩
    cases t
    simp_all

private def onStrip {T : TileSet} (a : BlockArray T) (p : Plane) (j i : ℕ) :=
  localTile a p (stripStart T j+i) (lookupRow T)

private theorem Blocks.strip_rule {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j i : ℕ} (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T) :
    onStrip a p j i ∈
      if i=halfWidth T then lookup T (2^halfWidth T)
        (colorCode T ⟨j/colorWidth T,(Nat.div_lt_iff_lt_mul (color_pos T)).mpr hj⟩)
        (j%colorWidth T)
      else if i<halfWidth T then converter (2^halfWidth T) i (i=0) false
      else converter (2^halfWidth T) (i-halfWidth T-1) false (i=2*halfWidth T) := by
  have hx : stripStart T j+i < sideLength T := by have := strip_room T hj hi; omega
  have hy : lookupRow T<sideLength T := by have := height_room T; omega
  have hr := h.mem (p,coord T (stripStart T j+i) (lookupRow T))
  rwa [rules_at_strip T _ hj (by omega) (ZMod.val_cast_of_lt hx) (ZMod.val_cast_of_lt hy)] at hr

private theorem Blocks.lookup_index {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j : ℕ} (hj : j<4*colorWidth T) :
    ∃ i : Fin T.length,
      (onStrip a p j (halfWidth T)).w=i.val/2^(halfWidth T) ∧
      (onStrip a p j (halfWidth T)).e=i.val%2^(halfWidth T) ∧
      (onStrip a p j (halfWidth T)).n=
        ((colorCode T ⟨j/colorWidth T,(Nat.div_lt_iff_lt_mul (color_pos T)).mpr hj⟩ T[i]).testBit
          (j%colorWidth T)).toNat ∧ (onStrip a p j (halfWidth T)).s=0 := by
  apply mem_lookup.mp
  simpa using h.strip_rule p hj (i:=halfWidth T) (by omega)

private theorem Blocks.strip_adj {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j i : ℕ} (hj : j<4*colorWidth T) (hi : i<2*halfWidth T) :
    (onStrip a p j i).e = (onStrip a p j (i+1)).w := by
  have hx := strip_room T hj (i:=i+1) (by omega)
  simpa only [onStrip,add_assoc] using h.adjE p (stripStart T j+i) (lookupRow T) (by omega)

private theorem eq_on_interval {α : Type*} {f : ℕ → α} {l r : ℕ}
    (h : l ≤ r) (hn : ∀ i, l ≤ i → i < r → f i = f (i+1)) : f l = f r := by
  have hop : ∀ j, l ≤ j → j ≤ r → f l=f j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro; rfl
    | succ n hn' ih =>
      intro hr
      exact (ih (by omega)).trans (hn _ hn' (by omega))
  exact hop r h le_rfl

private theorem Blocks.leftBit {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j i : ℕ} (hj : j<4*colorWidth T) (hi : i<halfWidth T) :
    (onStrip a p j i).s =
      (((onStrip a p j (halfWidth T)).w).testBit i).toNat := by
  have he : (onStrip a p j (i+1)).w = (onStrip a p j (halfWidth T)).w := by
    apply eq_on_interval (f:=fun k => (onStrip a p j k).w) (by omega)
    intro k hk hb
    have hr := h.strip_rule p hj (i:=k) (by omega)
    rw [if_neg (by omega),if_pos hb] at hr
    obtain ⟨u,_,_,hw,he,_⟩ := mem_converter.mp hr
    exact (by simpa [show k≠0 by omega,he] using hw :
      (onStrip a p j k).w = (onStrip a p j k).e).trans (h.strip_adj p hj (by omega))
  have hr := h.strip_rule p hj (i:=i) (by omega)
  rw [if_neg (by omega),if_pos hi] at hr
  obtain ⟨u,_,hs,_,hu,_⟩ := mem_converter.mp hr
  rw [hs,← show (onStrip a p j i).e=u from hu, h.strip_adj p hj (by omega),he]

private theorem Blocks.rightBit {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j i : ℕ} (hj : j<4*colorWidth T) (hi : i<halfWidth T) :
    (onStrip a p j (halfWidth T+1+i)).s =
      (((onStrip a p j (halfWidth T)).e).testBit i).toNat := by
  let q := halfWidth T
  have he : (onStrip a p j (q+1)).w = (onStrip a p j (q+1+i)).w := by
    apply eq_on_interval (f:=fun k => (onStrip a p j k).w) (by omega)
    intro k hk hb
    have hr := h.strip_rule p hj (i:=k) (by omega)
    rw [if_neg (by omega),if_neg (by omega)] at hr
    obtain ⟨u,_,_,hw,he,_⟩ := mem_converter.mp hr
    exact (by simpa [show k≠2*halfWidth T by omega,hw] using he.symm :
      (onStrip a p j k).w = (onStrip a p j k).e).trans (h.strip_adj p hj (by omega))
  have hr := h.strip_rule p hj (i:=q+1+i) (by omega)
  rw [if_neg (by omega),if_neg (by omega)] at hr
  obtain ⟨u,_,hs,hw,_,_⟩ := mem_converter.mp hr
  rw [show q+1+i-halfWidth T-1=i by omega,← show (onStrip a p j (q+1+i)).w=u from hw,
    ← he,← h.strip_adj p hj (by have := half_pos T; omega)] at hs
  exact hs

private theorem eq_of_bounded_bits {u v k : ℕ} (hu : u<2^k) (hv : v<2^k)
    (h : ∀ i<k, (u.testBit i).toNat=(v.testBit i).toNat) : u=v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<k
  · have he := h i hi
    cases hu' : u.testBit i <;> cases hv' : v.testBit i <;> simp_all
  · have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (le_of_not_gt hi)
    rw [Nat.testBit_eq_false_of_lt (hu.trans_le hh),Nat.testBit_eq_false_of_lt (hv.trans_le hh)]

private theorem Blocks.same_lookup_id {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j k : ℕ} (hj : j<4*colorWidth T) (hk : k<4*colorWidth T) :
    (onStrip a p j (halfWidth T)).w=(onStrip a p k (halfWidth T)).w ∧
    (onStrip a p j (halfWidth T)).e=(onStrip a p k (halfWidth T)).e := by
  let b := halfWidth T
  have hq : 0<2^b := Nat.two_pow_pos _
  obtain ⟨i,hi,hi',_,_⟩ := h.lookup_index p hj
  obtain ⟨l,hl,hl',_,_⟩ := h.lookup_index p hk
  have hdiv (t : Fin T.length) : t.val/2^b < 2^b :=
    (Nat.div_lt_iff_lt_mul hq).mpr (t.isLt.trans_le (halfWidth_capacity T))
  constructor
  · apply eq_of_bounded_bits (k:=b) (hi.symm ▸ hdiv i) (hl.symm ▸ hdiv l)
    intro r hr
    rw [← h.leftBit p hj hr,← h.leftBit p hk hr]
    exact (h.tap p hj (by omega) (by omega)).symm.trans (h.tap p hk (by omega) (by omega))
  · apply eq_of_bounded_bits (k:=b) (hi'.symm ▸ Nat.mod_lt i.val hq)
      (hl'.symm ▸ Nat.mod_lt l.val hq)
    intro r hr
    rw [← h.rightBit p hj hr,← h.rightBit p hk hr]
    exact (h.tap p hj (by omega) (by omega)).symm.trans (h.tap p hk (by omega) (by omega))

private theorem Blocks.output_rise {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {j : ℕ} (hj : j<4*colorWidth T)
    (hy : lookupRow T<turn T j) (hy' : turn T j<sideLength T) :
    (onStrip a p j (halfWidth T)).n = (localTile a p (center T j) (turn T j)).s := by
  have hx := center_lt T hj
  have hv := h.wire_v p (x:=center T j) (y:=lookupRow T) (y':=turn T j-1)
    (k:=colorNet T j) (by omega) (by omega)
    (fun z hz hz' => h.wire p (by omega) (by omega) (Or.inl (by omega)))
    (fun z hz hz' => vertical_center T hj hz (by omega))
  have hn := h.adjN p (center T j) (turn T j-1) (by omega)
  rw [show turn T j-1+1=turn T j by omega] at hn
  exact hv.trans hn

private theorem Blocks.output_left {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {x j : ℕ} (hj : j<4*colorWidth T) (hx : x<center T j)
    (hy : lookupRow T<turn T j) (hy' : turn T j<sideLength T)
    (hp : ∀ z, x<z → z≤center T j → horizontal T z (turn T j)=some (colorNet T j)) :
    (onStrip a p j (halfWidth T)).n = (localTile a p x (turn T j)).e := by
  have hc := center_lt T hj
  have hv := h.wire_h p (x:=x) (x':=center T j-1) (y:=turn T j) (k:=colorNet T j)
    (by omega) (by omega)
    (fun z hz hz' => h.wire p (by omega) hy' (Or.inl (by omega)))
    (fun z hz hz' => hp z hz (by omega))
  have he := h.adjE p (center T j-1) (turn T j) (by omega)
  rw [show center T j-1+1=center T j by omega] at he
  have hh := wired_eq (h.wire p (by omega : center T j<sideLength T) hy' (Or.inl (by omega)))
    (i:=1) (j:=0) (vertical_center T hj hy le_rfl) (hp _ hx le_rfl)
  exact (h.output_rise p hj hy hy').trans (hh.trans (hv.trans he).symm)

private theorem Blocks.output_west {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {i : ℕ} (hi : i<colorWidth T) :
    (onStrip a p i (halfWidth T)).n = (localTile a p 0 (turn T i)).w := by
  have hj := side_index T 0 hi
  simp at hj
  have hy := turn_bounds T 0 hi
  simp at hy
  have hc := center_gt_margin T i
  have hh := wired_eq (h.wire p (by unfold sideLength; omega : 0<sideLength T)
    (by omega : turn T i<sideLength T) (Or.inl (by omega)))
    (i:=2) (j:=0) (horizontal_west T hi (x:=1) (by omega))
    (horizontal_west T hi (x:=0) (by omega))
  exact (h.output_left p hj (by omega) hy.1 (by omega)
    (fun z _ hz => horizontal_west T hi hz)).trans hh

private theorem Blocks.output_east {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {i : ℕ} (hi : i<colorWidth T) :
    (onStrip a p (2*colorWidth T+i) (halfWidth T)).n =
      (localTile a p (sideLength T-1) (turn T (2*colorWidth T+i))).e := by
  have hj : (2*colorWidth T+i)<4*colorWidth T := side_index T 2 hi
  have hy : lookupRow T < turn T (2*colorWidth T+i) ∧ turn T (2*colorWidth T+i) < sideLength T-1 := turn_bounds T 2 hi
  have hc := center_lt T hj
  have hh := wired_eq (h.wire p (by omega : center T (2*colorWidth T+i)<sideLength T)
    (by omega : turn T (2*colorWidth T+i)<sideLength T) (Or.inl (by omega)))
    (i:=1) (j:=2) (vertical_center T hj hy.1 le_rfl)
    (horizontal_east T hi (x:=center T (2*colorWidth T+i)+1) (by omega))
  have hv := h.wire_h p (x:=center T (2*colorWidth T+i)) (x':=sideLength T-1) (y:=turn T (2*colorWidth T+i))
    (k:=colorNet T (2*colorWidth T+i)) (by omega) (by omega)
    (fun z hz hz' => h.wire p (by omega) (by omega) (Or.inl (by omega)))
    (fun z hz _ => horizontal_east T hi hz)
  exact (h.output_rise p hj hy.1 (by omega)).trans (hh.trans hv)

private theorem Blocks.output_south {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {i : ℕ} (hi : i<colorWidth T) :
    (onStrip a p (colorWidth T+i) (halfWidth T)).n = (localTile a p (i+1) 0).s := by
  have hj : (colorWidth T+i)<4*colorWidth T := by simpa using side_index T 1 hi
  have hy : lookupRow T < turn T (colorWidth T+i) ∧ turn T (colorWidth T+i) < sideLength T-1 := by
    simpa using turn_bounds T 1 hi
  have hc := center_gt_margin T (colorWidth T+i)
  have hr := height_room T
  have hh := wired_eq (h.wire p (by omega : i+1<sideLength T)
    (by omega : turn T (colorWidth T+i)<sideLength T) (Or.inr (by omega)))
    (i:=2) (j:=1) (horizontal_south T hi (x:=i+2) (by omega) (by omega))
    (vertical_south T hi (y:=turn T (colorWidth T+i)) le_rfl)
  have hv := h.wire_v p (x:=i+1) (y:=0) (y':=turn T (colorWidth T+i)-1) (k:=colorNet T (colorWidth T+i))
    (by omega) (by omega) (fun z _ hz => h.wire p (by omega) (by omega) (Or.inr (by omega)))
    (fun z _ hz => vertical_south T hi (by omega))
  have hn := h.adjN p (i+1) (turn T (colorWidth T+i)-1) (by omega)
  rw [show turn T (colorWidth T+i)-1+1=turn T (colorWidth T+i) by omega] at hn
  have hb := wired_eq (h.wire p (by omega : i+1<sideLength T) (by omega : 0<sideLength T)
    (Or.inr (by omega))) (i:=3) (j:=1)
    (vertical_south T hi (y:=1) (by omega)) (vertical_south T hi (y:=0) (by omega))
  exact (h.output_left p hj (by omega) hy.1 (by omega)
    (fun z hz hz' => horizontal_south T hi hz hz')).trans (hh.trans ((hv.trans hn).symm.trans hb))

private theorem Blocks.output_north {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) {i : ℕ} (hi : i<colorWidth T) :
    (onStrip a p (3*colorWidth T+i) (halfWidth T)).n =
      (localTile a p (i+1) (sideLength T-1)).n := by
  have hj : (3*colorWidth T+i)<4*colorWidth T := side_index T 3 hi
  have hy : lookupRow T < turn T (3*colorWidth T+i) ∧ turn T (3*colorWidth T+i) < sideLength T-1 := turn_bounds T 3 hi
  have hc := center_gt_margin T (3*colorWidth T+i)
  have hr := height_room T
  have hh := wired_eq (h.wire p (by omega : i+1<sideLength T)
    (by omega : turn T (3*colorWidth T+i)<sideLength T) (Or.inr (by omega)))
    (i:=2) (j:=3) (horizontal_north T hi (x:=i+2) (by omega) (by omega))
    (vertical_north T hi (y:=turn T (3*colorWidth T+i)+1) (by omega))
  have hv := h.wire_v p (x:=i+1) (y:=turn T (3*colorWidth T+i)) (y':=sideLength T-1) (k:=colorNet T (3*colorWidth T+i))
    (by omega) (by omega) (fun z _ hz => h.wire p (by omega) (by omega) (Or.inr (by omega)))
    (fun z hz _ => vertical_north T hi hz)
  exact (h.output_left p hj (by omega) hy.1 (by omega)
    (fun z hz hz' => horizontal_north T hi hz hz')).trans (hh.trans hv)

private theorem stepEast_boundary (T : TileSet) (p : Plane) (y : ℕ) :
    stepEast (p,coord T (sideLength T-1) y) = ((p.1+1,p.2),coord T 0 y) := by
  have hl : 0<sideLength T := by unfold sideLength; omega
  have hi : sideLength T-1+1=sideLength T := by omega
  have hz : ((sideLength T-1 : ℕ) : ZMod (sideLength T))+1=0 := by
    rw [← Nat.cast_one (R:=ZMod (sideLength T)),← Nat.cast_add,hi,ZMod.natCast_self]
  simp [stepEast,coord,ZMod.val_cast_of_lt (show sideLength T-1<sideLength T by omega),hi,hz]

private theorem stepNorth_boundary (T : TileSet) (p : Plane) (x : ℕ) :
    stepNorth (p,coord T x (sideLength T-1)) = ((p.1,p.2+1),coord T x 0) := by
  have hl : 0<sideLength T := by unfold sideLength; omega
  have hi : sideLength T-1+1=sideLength T := by omega
  have hz : ((sideLength T-1 : ℕ) : ZMod (sideLength T))+1=0 := by
    rw [← Nat.cast_one (R:=ZMod (sideLength T)),← Nat.cast_add,hi,ZMod.natCast_self]
  simp [stepNorth,coord,ZMod.val_cast_of_lt (show sideLength T-1<sideLength T by omega),hi,hz]

private theorem Blocks.lookup_color {T : TileSet} {a : BlockArray T} (h : Blocks T a)
    (p : Plane) (k : Fin T.length)
    (hw : (onStrip a p 0 (halfWidth T)).w=k.val/2^halfWidth T)
    (he : (onStrip a p 0 (halfWidth T)).e=k.val%2^halfWidth T)
    (s : Fin 4) {i : ℕ} (hi : i<colorWidth T) :
    (onStrip a p (s.val*colorWidth T+i) (halfWidth T)).n =
      ((colorCode T s T[k]).testBit i).toNat := by
  have hj := side_index T s hi
  obtain ⟨l,hle,hlw,hn,_⟩ := h.lookup_index p hj
  obtain ⟨hew,hee⟩ := h.same_lookup_id p hj (by have := color_pos T; omega : 0<4*colorWidth T)
  have hq : l.val/2^halfWidth T=k.val/2^halfWidth T := hle.symm.trans (hew.trans hw)
  have hr : l.val%2^halfWidth T=k.val%2^halfWidth T := hlw.symm.trans (hee.trans he)
  have hkl : l=k := Fin.ext (by
    calc
      l.val = l.val%2^halfWidth T + 2^halfWidth T*(l.val/2^halfWidth T) :=
        (Nat.mod_add_div _ _).symm
      _ = k.val := by rw [hq,hr,Nat.mod_add_div])
  subst l
  obtain ⟨hs,ht⟩ := side_div_mod T s.val i hi
  have hf : (⟨(s.val*colorWidth T+i)/colorWidth T,
      (Nat.div_lt_iff_lt_mul (color_pos T)).mpr hj⟩ : Fin 4) = s := Fin.ext hs
  simpa only [hf,ht] using hn

private theorem bool_toNat_injective : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem tilesPlane_of_recode (T : TileSet) : TilesPlane (recode T) → TilesPlane T := by
  intro ht
  obtain ⟨a,hm,he,hn⟩ := (tilesPlane_iff_blocks (rules T)).mp ht
  let h : Blocks T a := ⟨hm,he,hn⟩
  have hz : 0<4*colorWidth T := by have := color_pos T; omega
  choose k hw hE _ _ using fun p => h.lookup_index p hz
  have hcolor := fun p s i hi => h.lookup_color p (k p) (hw p) (hE p) s (i:=i) hi
  have hm' (p : Plane) : T[k p] ∈ T := List.getElem_mem (k p).isLt
  refine ⟨fun p => ⟨T[k p],hm' p⟩,?_,?_⟩
  · intro p
    change sourceColor 2 T[k p] = sourceColor 0 T[k (p.1+1,p.2)]
    apply (colors_match_iff T (hm' _) (hm' _) (s:=2) (t:=0) rfl).mp
    intro i hi
    have hm := h.east (p,coord T (sideLength T-1) (turn T i))
    rw [stepEast_boundary] at hm
    change (localTile a p (sideLength T-1) (turn T i)).e =
      (localTile a (p.1+1,p.2) 0 (turn T i)).w at hm
    have hy : turn T (2*colorWidth T+i)=turn T i := by
      simpa using (turn_at T 2 hi).trans (by simpa using (turn_at T 0 hi).symm)
    rw [← hy,← h.output_east p hi,hy,← h.output_west (p.1+1,p.2) hi] at hm
    have hh := hcolor (p.1+1,p.2) 0 i hi
    simp at hh
    rw [hh] at hm
    exact bool_toNat_injective (by simpa using (hcolor p 2 i hi).symm.trans hm)
  · intro p
    change sourceColor 3 T[k p] = sourceColor 1 T[k (p.1,p.2+1)]
    apply (colors_match_iff T (hm' _) (hm' _) (s:=3) (t:=1) rfl).mp
    intro i hi
    have hm := h.north (p,coord T (i+1) (sideLength T-1))
    rw [stepNorth_boundary] at hm
    change (localTile a p (i+1) (sideLength T-1)).n =
      (localTile a (p.1,p.2+1) (i+1) 0).s at hm
    rw [← h.output_north p hi,← h.output_south (p.1,p.2+1) hi] at hm
    exact bool_toNat_injective (by
      simpa using (hcolor p 3 i hi).symm.trans (hm.trans (by simpa using hcolor (p.1,p.2+1) 1 i hi)))

private theorem strip_decompose (T : TileSet) {x : ℕ} (hx : colorWidth T+2≤x) :
    x=stripStart T (stripIndex T x)+stripOffset T x := by
  unfold stripOffset
  have hl : stripStart T (stripIndex T x) ≤ x := by
    unfold stripStart stripIndex
    have h := Nat.div_mul_le_self (x-(colorWidth T+2)) (2*halfWidth T+2)
    omega
  omega

private def netBit (T : TileSet) (k : Fin T.length) (n : ℕ) : ℕ :=
  let b := halfWidth T
  if n<b then ((k.val/2^b).testBit n).toNat
  else if n<2*b then ((k.val%2^b).testBit (n-b)).toNat
  else
    let j := n-2*b
    let d := colorWidth T
    if h : j<4*d then
      ((colorCode T ⟨j/d,(Nat.div_lt_iff_lt_mul (color_pos T)).mpr h⟩ T[k]).testBit (j%d)).toNat
    else 0

private theorem netBit_lt (T : TileSet) (k : Fin T.length) (n : ℕ) :
    netBit T k n < 2 := by
  have hb (b : Bool) : b.toNat < 2 := by cases b <;> decide
  unfold netBit
  dsimp only
  split_ifs <;> first | exact hb _ | decide

private theorem netBit_color (T : TileSet) (k : Fin T.length) (s : Fin 4) {i : ℕ}
    (hi : i<colorWidth T) :
    netBit T k (colorNet T (s.val*colorWidth T+i)) =
      ((colorCode T s T[k]).testBit i).toNat := by
  have h := side_index T s hi
  obtain ⟨hs,ht⟩ := side_div_mod T s.val i hi
  have h₁ : ¬(2*halfWidth T+(s.val*colorWidth T+i)<halfWidth T) := by omega
  have h₂ : ¬(2*halfWidth T+(s.val*colorWidth T+i)<2*halfWidth T) := by omega
  simp [netBit,colorNet,h,hs,ht,h₁,h₂]

private def bitValue {T : TileSet} (k : Fin T.length) (n : Option ℕ) : ℕ :=
  (n.map (netBit T k)).getD 0

private def internalWord (T : TileSet) (x y : ℕ) : Prop :=
  y=lookupRow T ∧ colorWidth T+2≤x ∧ stripIndex T x<4*colorWidth T ∧
    0<stripOffset T x ∧ stripOffset T x≤2*halfWidth T

private instance (T : TileSet) (x y : ℕ) : Decidable (internalWord T x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private def fillH {T : TileSet} (k : Fin T.length) (x y : ℕ) : ℕ :=
  if internalWord T x y then
    if stripOffset T x≤halfWidth T then k.val/2^halfWidth T else k.val%2^halfWidth T
  else bitValue k (horizontal T x y)

private def fillV {T : TileSet} (k : Fin T.length) (x y : ℕ) : ℕ :=
  bitValue k (vertical T x y)

private def fillTile {T : TileSet} (k : Fin T.length) (x y : ℕ) : WangTile :=
  ⟨fillV k x (y+1),fillV k x y,fillH k (x+1) y,fillH k x y⟩

private theorem horizontal_lookup_row (T : TileSet) (x : ℕ) :
    horizontal T x (lookupRow T)=none := by
  have h := color_pos T
  have he : ¬(lookupRow T≤2*halfWidth T) := by unfold lookupRow; omega
  simp [horizontal,he,show ¬(colorWidth T≤0) by omega,show ¬(2*colorWidth T≤0) by omega]

private theorem fillH_strip {T : TileSet} (k : Fin T.length) {j i : ℕ}
    (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T+1) :
    fillH k (stripStart T j+i) (lookupRow T) =
      if i=0 ∨ i=2*halfWidth T+1 then 0
      else if i≤halfWidth T then k.val/2^halfWidth T else k.val%2^halfWidth T := by
  obtain ⟨hIdx,hOff⟩ := strip_index_offset T j i (by omega)
  have hl : colorWidth T+2≤stripStart T j+i := by unfold stripStart; omega
  have he : (0 < i ∧ i ≤ 2*halfWidth T) ↔ ¬(i=0 ∨ i=2*halfWidth T+1) := by omega
  simp only [fillH,internalWord,hIdx,hOff,hl,hj,true_and,he,horizontal_lookup_row,bitValue,
    Option.map_none,Option.getD_none]
  split_ifs <;> simp_all

private theorem vertical_strip (T : TileSet) {j i y : ℕ}
    (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T) :
    vertical T (stripStart T j+i) y =
      if i=halfWidth T then
        if lookupRow T<y ∧ y≤turn T j then some (colorNet T j) else none
      else if bus T i+1<y ∧ y≤lookupRow T then some (bus T i) else none := by
  obtain ⟨hIdx,hOff⟩ := strip_index_offset T j i (by omega)
  have hl : colorWidth T+2≤stripStart T j+i := by unfold stripStart; omega
  simp [vertical,hIdx,hOff,hl,hj,hi,show ¬(stripStart T j+i≤colorWidth T) by omega]

private theorem turn_lt_and_gt (T : TileSet) {j : ℕ} (hj : j<4*colorWidth T) :
    lookupRow T < turn T j ∧ turn T j < sideLength T-1 := by
  let s : Fin 4 := ⟨j/colorWidth T,(Nat.div_lt_iff_lt_mul (color_pos T)).mpr hj⟩
  have hi : j%colorWidth T<colorWidth T := Nat.mod_lt _ (color_pos T)
  have he : s.val*colorWidth T+j%colorWidth T=j := by
    simpa [s,mul_comm,add_comm] using Nat.mod_add_div j (colorWidth T)
  simpa only [he] using turn_bounds T s hi

private theorem fill_mem_strip {T : TileSet} (k : Fin T.length) {j i : ℕ}
    (hj : j<4*colorWidth T) (hi : i≤2*halfWidth T) :
    fillTile k (stripStart T j+i) (lookupRow T) ∈
      rules T (coord T (stripStart T j+i) (lookupRow T)) := by
  have hb := half_pos T
  have hroom := height_room T
  have hx : stripStart T j+i<sideLength T := by have := strip_room T hj hi; omega
  have hy : lookupRow T<sideLength T := by omega
  rw [rules_at_strip T _ hj (by omega) (ZMod.val_cast_of_lt hx) (ZMod.val_cast_of_lt hy)]
  have hw := fillH_strip k hj (i:=i) (by omega)
  have he := fillH_strip k hj (i:=i+1) (by omega)
  have hq := halfWidth_capacity T
  have hd : k.val/2^halfWidth T<2^halfWidth T :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (k.isLt.trans_le hq)
  have hm := Nat.mod_lt k.val (Nat.two_pow_pos (halfWidth T))
  by_cases hc : i=halfWidth T
  · rw [if_pos hc]
    subst i
    apply mem_lookup.mpr
    refine ⟨k,?_,?_,?_,?_⟩
    · simpa [fillTile,show ¬(halfWidth T=0) by omega,
        show ¬(halfWidth T=2*halfWidth T+1) by omega] using hw
    · simpa [fillTile,add_assoc,show halfWidth T≠2*halfWidth T by omega] using he
    · have ht := turn_lt_and_gt T hj
      have h₁ : ¬(2*halfWidth T+j<halfWidth T) := by omega
      have h₂ : ¬(2*halfWidth T+j<2*halfWidth T) := by omega
      simp [fillTile,fillV,vertical_strip T hj hi,bitValue,netBit,colorNet,h₁,h₂,hj,
        show lookupRow T+1≤turn T j by omega]
    · simp [fillTile,fillV,vertical_strip T hj hi,bitValue]
  · rw [if_neg hc]
    have ht := bus_row_lt T hi hc
    have hz : ¬(lookupRow T+1≤lookupRow T) := by omega
    by_cases hl : i<halfWidth T
    · rw [if_pos hl]
      apply mem_converter.mpr
      refine ⟨k.val/2^halfWidth T,hd,?_,?_,?_,?_⟩
      · simp [fillTile,fillV,vertical_strip T hj hi,hc,ht,bitValue,netBit,bus,hl,
          show i+1<lookupRow T by simpa [bus,hl] using ht]
      · simpa [fillTile,show ¬(i=2*halfWidth T+1) by omega,show i≤halfWidth T by omega] using hw
      · simpa [fillTile,add_assoc,show i≠2*halfWidth T by omega,
          show i+1≤halfWidth T by omega] using he
      · simp [fillTile,fillV,vertical_strip T hj hi,hc,hz,bitValue]
    · rw [if_neg hl]
      apply mem_converter.mpr
      refine ⟨k.val%2^halfWidth T,hm,?_,?_,?_,?_⟩
      · have h₁ : ¬(i-1<halfWidth T) := by omega
        have h₂ : i-1<2*halfWidth T := by omega
        simp [fillTile,fillV,vertical_strip T hj hi,hc,bitValue,netBit,bus,hl,h₁,h₂,
          show i-1+1<lookupRow T by simpa [bus,hl] using ht,
          show i-1-halfWidth T=i-halfWidth T-1 by omega]
      · simpa [fillTile,show i≠0 by omega,show i≠2*halfWidth T+1 by omega,
          show ¬(i≤halfWidth T) by omega] using hw
      · simpa [fillTile,add_assoc,show ¬(i+1≤halfWidth T) by omega,
          show (i+1=2*halfWidth T+1) ↔ i=2*halfWidth T by omega] using he
      · simp [fillTile,fillV,vertical_strip T hj hi,hc,hz,bitValue]

private def stripCell (T : TileSet) (x y : ℕ) : Prop :=
  y=lookupRow T ∧ colorWidth T+2≤x ∧ stripIndex T x<4*colorWidth T ∧
    stripOffset T x≤2*halfWidth T

private theorem stripCell_prev (T : TileSet) {x y : ℕ} (h : internalWord T (x+1) y) :
    stripCell T x y := by
  obtain ⟨hy,hx,hj,h₁,h₂⟩ := h
  let j := stripIndex T (x+1)
  let i := stripOffset T (x+1)
  have he := strip_decompose T hx
  change x+1=stripStart T j+i at he
  have hs : x=stripStart T j+(i-1) := by omega
  obtain ⟨ha,hb⟩ := strip_index_offset T j (i-1) (by omega)
  have hstart : colorWidth T+2≤stripStart T j := by unfold stripStart; omega
  refine ⟨hy,by omega,?_,?_⟩
  · rw [hs,ha]
    exact hj
  · rw [hs,hb]
    omega

private theorem fill_mem {T : TileSet} (k : Fin T.length) (r : Role (sideLength T)) :
    fillTile k r.1.val r.2.val ∈ rules T r := by
  let x := r.1.val
  let y := r.2.val
  change fillTile k x y ∈ rules T r
  have hr : coord T x y=r := by simp [coord,x,y]
  by_cases hs : stripCell T x y
  · obtain ⟨hy,hx,hj,hi⟩ := hs
    have he := strip_decompose T hx
    rw [← hr]
    rw [hy,he]
    exact fill_mem_strip k hj hi
  · have hx : ¬ internalWord T x y := fun h => hs ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩
    have hx' : ¬ internalWord T (x+1) y := fun h => hs (stripCell_prev T h)
    unfold rules
    change fillTile k x y ∈ dite
      (y=lookupRow T ∧ colorWidth T+2≤x ∧ stripIndex T x<4*colorWidth T ∧
        stripOffset T x<2*halfWidth T+1) _ (fun _ => wires (ports T x y))
    rw [dif_neg (fun h => hs ⟨h.1,h.2.1,h.2.2.1,by omega⟩)]
    have he (i : Fin 4) : edgeValue (fillTile k x y) i=bitValue k (ports T x y i) := by
      fin_cases i <;> simp [edgeValue,fillTile,fillH,fillV,ports,hx,hx']
    apply (mem_wires _ _).mpr
    constructor
    · intro i
      rw [he]
      cases ports T x y i with
      | none => exact (by decide : (0 : ℕ)<2)
      | some n => exact netBit_lt T k n
    · intro i j
      rw [he,he]
      split_ifs <;> simp_all [bitValue]

private theorem horizontal_borders (T : TileSet) (y : ℕ) :
    let k := y-(lookupRow T+1)
    horizontal T 0 y =
        (if lookupRow T<y ∧ k<colorWidth T then some (colorNet T k) else none) ∧
    horizontal T (sideLength T) y =
        (if lookupRow T<y ∧ k<colorWidth T then some (colorNet T (2*colorWidth T+k)) else none) := by
  dsimp only
  have hl : lookupRow T=2*halfWidth T+1 := rfl
  have hh := height_room T
  constructor <;> unfold horizontal <;> dsimp only
  all_goals
    split_ifs with hbus hpin hwest heast hs hsi hn hni <;> try rfl
  all_goals
    first
    | solve | have hc := center_lt T (j:=y-(lookupRow T+1)) (by omega); omega
    | solve | have hc := center_lt T (j:=2*colorWidth T+(y-(lookupRow T+1))) (by omega); omega
    | solve | have hc := center_lt T (j:=y-(lookupRow T+1)+colorWidth T) (by omega); omega

private theorem vertical_borders (T : TileSet) (x : ℕ) :
    vertical T x 0 =
      (if 0<x ∧ x≤colorWidth T then some (colorNet T (colorWidth T+(x-1))) else none) ∧
    vertical T x (sideLength T) =
      (if 0<x ∧ x≤colorWidth T then some (colorNet T (3*colorWidth T+(x-1))) else none) := by
  have hh := height_room T
  by_cases hx : 0<x ∧ x≤colorWidth T
  · have hi : x-1<colorWidth T := by omega
    have hw := turn_bounds T 3 hi
    have hz : x-1+1=x := by omega
    have hlt : turn T (3*colorWidth T+(x-1)) < sideLength T := hw.2.trans (by omega)
    simpa only [hz,if_pos hx] using And.intro
      (vertical_south T hi (y:=0) (Nat.zero_le _))
      (vertical_north T hi (y:=sideLength T) hlt)
  · simp only [vertical,hx,ite_false]
    constructor
    · simp
    · by_cases hs : colorWidth T+2≤x ∧ stripIndex T x<4*colorWidth T ∧
          stripOffset T x≤2*halfWidth T
      · have ht := turn_lt_and_gt T hs.2.1
        simp [hs,show ¬(sideLength T≤turn T (stripIndex T x)) by omega,
          show ¬(sideLength T≤lookupRow T) by omega]
      · simp [hs]

private theorem fillH_border_match {T : TileSet} {k l : Fin T.length}
    (h : T[k].HMatches T[l]) (y : ℕ) :
    fillH k (sideLength T) y=fillH l 0 y := by
  have h₁ : ¬internalWord T (sideLength T) y := by
    rintro ⟨_,hx,hj,_,hi⟩
    have hr := strip_room T hj hi
    have he := strip_decompose T hx
    omega
  have h₂ : ¬internalWord T 0 y := by rintro ⟨_,hx,_,_,_⟩; omega
  obtain ⟨hw,he⟩ := horizontal_borders T y
  rw [fillH,fillH,if_neg h₁,if_neg h₂,hw,he]
  split_ifs with hb
  · have hb' := (colors_match_iff T (List.getElem_mem k.isLt) (List.getElem_mem l.isLt)
      (s:=2) (t:=0) rfl).mpr h _ hb.2
    have hl := netBit_color T k 2 hb.2
    have hr := netBit_color T l 0 hb.2
    change netBit T k (colorNet T (2*colorWidth T+(y-(lookupRow T+1)))) = _ at hl
    simp only [Fin.val_zero,zero_mul,zero_add] at hr
    exact hl.trans ((congrArg Bool.toNat hb').trans hr.symm)
  · rfl

private theorem fillV_border_match {T : TileSet} {k l : Fin T.length}
    (h : T[k].VMatches T[l]) (x : ℕ) :
    fillV k x (sideLength T)=fillV l x 0 := by
  obtain ⟨hs,hn⟩ := vertical_borders T x
  rw [fillV,fillV,hn,hs]
  split_ifs with hb
  · have hi : x-1<colorWidth T := by omega
    have hb' := (colors_match_iff T (List.getElem_mem k.isLt) (List.getElem_mem l.isLt)
      (s:=3) (t:=1) rfl).mpr h _ hi
    have h₁ := netBit_color T k 3 hi
    have h₂ := netBit_color T l 1 hi
    change netBit T k (colorNet T (3*colorWidth T+(x-1))) = _ at h₁
    simp only [Fin.val_one,one_mul] at h₂
    exact h₁.trans ((congrArg Bool.toNat hb').trans h₂.symm)
  · rfl

private theorem val_add_one {L : ℕ} [NeZero L] (z : ZMod L) (h : z.val+1<L) :
    (z+1).val=z.val+1 := by
  have hz : z+1=(((z.val+1 : ℕ)) : ZMod L) := by simp
  rw [hz,ZMod.val_cast_of_lt h]

theorem recode_tilesPlane_iff (T : TileSet) : TilesPlane (recode T) ↔ TilesPlane T := by
  refine ⟨tilesPlane_of_recode T,?_⟩
  rintro ⟨a,he,hn⟩
  have ha (p : Plane) : ∃ i : Fin T.length, T[i]=(a p).1 := by
    obtain ⟨i,hi,heq⟩ := List.getElem_of_mem (a p).2
    exact ⟨⟨i,hi⟩,heq⟩
  choose k hk using ha
  have hkle (p : Plane) : T[k p] = (a p).1 := hk p
  apply (tilesPlane_iff_blocks (rules T)).mpr
  refine ⟨fun pr => fillTile (k pr.1) pr.2.1.val pr.2.2.val,fun pr => fill_mem (k pr.1) pr.2,
    ?_,?_⟩
  · rintro ⟨p,x,y⟩
    by_cases h : x.val+1<sideLength T
    · simp [stepEast,h,val_add_one x h,WangTile.HMatches,fillTile]
    · have hx : x.val=sideLength T-1 := by have := ZMod.val_lt x; omega
      have hcoord : x=(coord T (sideLength T-1) y.val).1 := by simp [coord,← hx]
      rw [hcoord]
      have hc : ((coord T (sideLength T-1) y.val).1,y) = coord T (sideLength T-1) y.val := by
        simp [coord]
      rw [hc,stepEast_boundary]
      have hb : T[k p].HMatches T[k (p.1+1,p.2)] := by simpa only [hkle] using he p
      have hlen : 0<sideLength T := by unfold sideLength; omega
      simpa [WangTile.HMatches,fillTile,coord,ZMod.val_cast_of_lt (show sideLength T-1<sideLength T by omega),
        ZMod.val_cast_of_lt (ZMod.val_lt y),show sideLength T-1+1=sideLength T by omega] using
        fillH_border_match hb y.val
  · rintro ⟨p,x,y⟩
    by_cases h : y.val+1<sideLength T
    · simp [stepNorth,h,val_add_one y h,WangTile.VMatches,fillTile]
    · have hy : y.val=sideLength T-1 := by have := ZMod.val_lt y; omega
      have hcoord : y=(coord T x.val (sideLength T-1)).2 := by simp [coord,← hy]
      rw [hcoord]
      have hc : (x,(coord T x.val (sideLength T-1)).2) = coord T x.val (sideLength T-1) := by
        simp [coord]
      rw [hc,stepNorth_boundary]
      have hb : T[k p].VMatches T[k (p.1,p.2+1)] := by simpa only [hkle] using hn p
      have hlen : 0<sideLength T := by unfold sideLength; omega
      simpa [WangTile.VMatches,fillTile,coord,ZMod.val_cast_of_lt (show sideLength T-1<sideLength T by omega),
        ZMod.val_cast_of_lt (ZMod.val_lt x),show sideLength T-1+1=sideLength T by omega] using
        fillV_border_match hb x.val

theorem recode_length_pos (T : TileSet) : 0<(recode T).length := by
  have hpos : 0<sideLength T := by unfold sideLength; omega
  have ht : (⟨0,0,0,0⟩ : WangTile) ∈ rules T (coord T 0 0) := by
    have hrow : 0≠lookupRow T := by unfold lookupRow; omega
    simp only [rules,coord,Nat.cast_zero,ZMod.val_zero,hrow,false_and,dite_false]
    apply (mem_wires _ _).mpr
    constructor
    · intro i
      fin_cases i <;> decide
    · intro i j
      split_ifs <;> fin_cases i <;> fin_cases j <;> rfl
  unfold recode PeriodicWangLayout.tiles
  have hsub (x : ℕ) (h : x>0) : 0 ∈ List.range x := List.mem_range.mpr h
  apply List.length_pos_of_mem
  exact List.mem_flatMap.mpr ⟨0,hsub _ hpos,
    List.mem_flatMap.mpr ⟨0,hsub _ hpos,List.mem_map.mpr ⟨_,ht,rfl⟩⟩⟩

section
open Compiler.Effective FiniteCompiler.Effective FiniteCompiler.Packed
attribute [local irreducible] Primrec PrimrecPred

@[fun_prop] theorem halfWidth_primrec : Primrec halfWidth := by
  unfold halfWidth
  have h := clog_primrec.comp (show Primrec (fun T : TileSet => ((2:ℕ),T.length)) by fun_prop)
  fun_prop

@[fun_prop] private theorem colorWidth_primrec : Primrec colorWidth := by
  unfold colorWidth
  have h := clog_primrec.comp (show Primrec (fun T : TileSet => ((2:ℕ),2*T.length)) by fun_prop)
  fun_prop

@[fun_prop] theorem sideLength_primrec : Primrec sideLength := by
  unfold sideLength
  fun_prop

private theorem palette_primrec :
    Primrec (fun z : TileSet × Fin 2 => palette z.1 z.2) := by
  unfold palette
  apply flatMapList Primrec.fst
  have h₁ : Primrec (fun z : (TileSet × Fin 2) × WangTile =>
      (⟨z.1.2.val,by omega⟩ : Fin 4)) := Primrec.fin_val_iff.mp (by fun_prop)
  have h₂ : Primrec (fun z : (TileSet × Fin 2) × WangTile =>
      (⟨z.1.2.val+2,by omega⟩ : Fin 4)) := Primrec.fin_val_iff.mp (by fun_prop)
  have h₁' := edgeValue_primrec.comp (Primrec.snd.pair h₁)
  have h₂' := edgeValue_primrec.comp (Primrec.snd.pair h₂)
  show Primrec (fun z : (TileSet × Fin 2) × WangTile =>
    [edgeValue z.2 ⟨z.1.2.val,by omega⟩,edgeValue z.2 ⟨z.1.2.val+2,by omega⟩])
  fun_prop

private theorem colorCode_primrec :
    Primrec (fun z : TileSet × Fin 4 × WangTile => colorCode z.1 z.2.1 z.2.2) := by
  have hp : Primrec (fun z : TileSet × Fin 4 × WangTile => polarity z.2.1) := by
    apply Primrec.fin_val_iff.mp
    unfold polarity
    fun_prop
  have hs := edgeValue_primrec.comp
    (show Primrec (fun z : TileSet × Fin 4 × WangTile => (z.2.2,z.2.1)) by fun_prop)
  exact Primrec.list_idxOf.comp hs (palette_primrec.comp (Primrec.fst.pair hp))

private abbrev Position := TileSet × ℕ × ℕ

@[fun_prop] private theorem stripIndex_primrec : Primrec (fun z : TileSet × ℕ => stripIndex z.1 z.2) := by
  unfold stripIndex
  fun_prop

@[fun_prop] private theorem stripOffset_primrec : Primrec (fun z : TileSet × ℕ => stripOffset z.1 z.2) := by
  unfold stripOffset stripStart
  fun_prop

@[fun_prop] private theorem center_primrec : Primrec (fun z : TileSet × ℕ => center z.1 z.2) := by
  unfold center stripStart
  fun_prop

@[fun_prop] private theorem turn_primrec : Primrec (fun z : TileSet × ℕ => turn z.1 z.2) := by
  unfold turn lookupRow
  dsimp only
  fun_prop

private theorem horizontal_primrec : Primrec (fun z : Position => horizontal z.1 z.2.1 z.2.2) := by
  unfold horizontal lookupRow colorNet
  dsimp only
  fun_prop

private theorem vertical_primrec : Primrec (fun z : Position => vertical z.1 z.2.1 z.2.2) := by
  unfold vertical lookupRow colorNet bus
  dsimp only
  fun_prop

private theorem ports_primrec : Primrec (fun z : Position => ports z.1 z.2.1 z.2.2) := by
  apply piValue
  intro i
  fin_cases i <;> simp [ports]
  · exact horizontal_primrec
  · exact vertical_primrec
  · exact horizontal_primrec.comp (show Primrec (fun z : Position => (z.1,z.2.1+1,z.2.2)) by fun_prop)
  · exact vertical_primrec.comp (show Primrec (fun z : Position => (z.1,z.2.1,z.2.2+1)) by fun_prop)

private theorem rules_primrec :
    Primrec (fun z : Position => rules z.1 (z.2.1,z.2.2)) := by
  let x (z : Position) := z.2.1%sideLength z.1
  let y (z : Position) := z.2.2%sideLength z.1
  let j (z : Position) := stripIndex z.1 (x z)
  let i (z : Position) := stripOffset z.1 (x z)
  let b (z : Position) := halfWidth z.1
  let d (z : Position) := colorWidth z.1
  let s (z : Position) : Fin 4 := ⟨(j z/d z)%4,by omega⟩
  let active (z : Position) :=
    y z=lookupRow z.1 ∧ d z+2≤x z ∧ j z<4*d z ∧ i z<2*b z+1
  have hx : Primrec x := by unfold x; fun_prop
  have hy : Primrec y := by unfold y; fun_prop
  have hj : Primrec j := stripIndex_primrec.comp (Primrec.fst.pair hx)
  have hi : Primrec i := stripOffset_primrec.comp (Primrec.fst.pair hx)
  have hb : Primrec b := halfWidth_primrec.comp Primrec.fst
  have hd : Primrec d := colorWidth_primrec.comp Primrec.fst
  have hs : Primrec s := by
    apply Primrec.fin_val_iff.mp
    unfold s
    fun_prop
  have ha : PrimrecPred active := by unfold active lookupRow; fun_prop
  have hp := ports_primrec.comp (Primrec.fst.pair (hx.pair hy))
  have hc : Primrec (fun z : Position × WangTile => colorCode z.1.1 (s z.1) z.2) :=
    colorCode_primrec.comp ((Primrec.fst.comp Primrec.fst).pair ((hs.comp Primrec.fst).pair Primrec.snd))
  have hl := lookup_primrec (color:=fun z t => colorCode z.1 (s z) t)
    Primrec.fst (show Primrec (fun z => 2^b z) by fun_prop)
    (Primrec.nat_mod.comp hj hd) hc
  have hleft := converter_primrec.comp (show Primrec (fun z : Position =>
    (2^b z,i z,decide (i z=0),false)) by fun_prop)
  have hright := converter_primrec.comp (show Primrec (fun z : Position =>
    (2^b z,i z-b z-1,false,decide (i z=2*b z))) by fun_prop)
  refine (Primrec.ite ha (Primrec.ite (equalValues hi hb) hl
    (Primrec.ite (natLT hi hb) hleft hright)) (wires_primrec.comp hp)).of_eq ?_
  intro z
  by_cases hz : active z
  · have hf : (j z/d z)%4=j z/d z := Nat.mod_eq_of_lt
      ((Nat.div_lt_iff_lt_mul (color_pos z.1)).mpr hz.2.2.1)
    simp [rules,x,y,j,i,b,d,s,active,ZMod.val_natCast] at hz hf ⊢
    simp [hz,Nat.mod_eq_of_lt hf]
  · simp [rules,x,y,j,i,b,d,active,ZMod.val_natCast] at hz ⊢
    split_ifs with he <;> first | rfl | exact
      (not_le_of_gt (hz he.1 he.2.1 he.2.2.1) he.2.2.2).elim

theorem recode_primrec : Primrec recode :=
  PeriodicWangLayout.tiles_primrec sideLength rules sideLength_primrec rules_primrec

end

end TranslationTiling.Compiler.SplitIdLookup
