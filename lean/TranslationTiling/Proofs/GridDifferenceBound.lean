import TranslationTiling.Proofs.PathDifferenceBound

namespace TranslationTiling.Stacking
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

private def gridColor (p : ℕ) (x y : ℤ) : ZMod p :=
  if x < (p : ℤ) then x else (y : ZMod p) - (x : ZMod p)^2

private theorem residue_in_interval {p : ℕ} [NeZero p] (u : ℤ) (r : ZMod p) :
    ∃ v : ℤ, u ≤ v ∧ v < u + p ∧ (v : ZMod p) = r := by
  refine ⟨u + (r - (u : ZMod p)).val, ?_, ?_, ?_⟩
  · omega
  · have h := ZMod.val_lt (r - (u : ZMod p))
    omega
  · push_cast
    rw [ZMod.natCast_zmod_val]
    abel

private theorem grid_rows {p : ℕ} [NeZero p] {B L : ℤ}
    (hL : B.natAbs + p ≤ L) (u v : ℤ) (c : ZMod p)
    (hu : u < p → (u : ZMod p) = c) (hv : v < p → (v : ZMod p) = c)
    (huv : (p : ℤ) ≤ u → (p : ℤ) ≤ v →
      ((v : ZMod p)^2 - (u : ZMod p)^2) = (B : ZMod p)) :
    ∃ y : ℤ, 0 ≤ y ∧ y < L ∧ 0 ≤ y+B ∧ y+B < L ∧
      gridColor p u y = c ∧ gridColor p v (y+B) = c := by
  let r : ZMod p := if u < (p : ℤ) then c + (v : ZMod p)^2 - (B : ZMod p)
    else c + (u : ZMod p)^2
  obtain ⟨y,hy,hy',hb⟩ := residue_in_interval (max 0 (-B)) r
  refine ⟨y,by omega,by omega,by omega,by omega,?_,?_⟩
  · unfold gridColor
    split_ifs with h
    · exact hu h
    · rw [hb]
      simp [r,h]
  · unfold gridColor
    split_ifs with h
    · exact hv h
    · push_cast
      rw [hb]
      by_cases h' : u < (p : ℤ)
      · simp [r,h']
      · dsimp only [r]
        rw [if_neg h',←huv (by omega) (by omega)]
        abel

/-- A narrow rectangle with constant-color columns followed by parabolic
columns realizes every required difference in each color. -/
private theorem rectangle_difference {p : ℕ} [Fact p.Prime] {W L A B : ℤ}
    (hp : 3 ≤ p) (hwidth : 5*(p : ℤ) ≤ 2*W ∧ 2*W < 6*(p : ℤ))
    (hA : 0 ≤ A ∧ 2*A ≤ W) (hL : (B.natAbs : ℤ) + p + 1 ≤ L)
    (c : ZMod p) :
    ∃ x y x' y' : ℤ,
      0 ≤ x ∧ x < W ∧ 0 ≤ x' ∧ x' < W ∧
      0 ≤ y ∧ y < L ∧ 0 ≤ y' ∧ y' < L ∧
      gridColor p x y = c ∧ gridColor p x' y' = c ∧
      (W*y'+x')-(W*y+x) = W*B+A := by
  let target : Prop :=
    ∃ x y x' y' : ℤ,
      0 ≤ x ∧ x < W ∧ 0 ≤ x' ∧ x' < W ∧
      0 ≤ y ∧ y < L ∧ 0 ≤ y' ∧ y' < L ∧
      gridColor p x y = c ∧ gridColor p x' y' = c ∧
      (W*y'+x')-(W*y+x) = W*B+A
  change target
  have hc : (c.val : ℤ) < p := by exact_mod_cast ZMod.val_lt c
  have hc' : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
  have rows (u v D : ℤ) (hu : 0 ≤ u ∧ u < W) (hv : 0 ≤ v ∧ v < W)
      (hD : (D.natAbs : ℤ) + p ≤ L)
      (hc₁ : u < p → (u : ZMod p) = c) (hc₂ : v < p → (v : ZMod p) = c)
      (he : (p : ℤ) ≤ u → (p : ℤ) ≤ v →
        (v : ZMod p)^2 - (u : ZMod p)^2 = (D : ZMod p))
      (hd : W*D+v-u = W*B+A ∨ W*D+v-u = -(W*B+A)) : target := by
    obtain ⟨y,hy,hy',ht,ht',hcy,hct⟩ := grid_rows hD u v c hc₁ hc₂ he
    rcases hd with hd|hd
    · exact ⟨u,y,v,y+D,hu.1,hu.2,hv.1,hv.2,hy,hy',ht,ht',hcy,hct,by linear_combination hd⟩
    · exact ⟨v,y+D,u,y,hv.1,hv.2,hu.1,hu.2,ht,ht',hy,hy',hct,hcy,by linear_combination -hd⟩
  by_cases h0 : A = 0
  · exact rows c.val c.val B (by omega) (by omega) (by omega)
      (fun _ => by exact_mod_cast hc') (fun _ => by exact_mod_cast hc')
      (by omega) (Or.inl (by omega))
  by_cases hsmall : A ≤ W-2*p
  · have hAp : A < (p : ℤ) := by omega
    have hAn : (A : ZMod p) ≠ 0 := by
      intro h
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h
      obtain ⟨n,hn⟩ := hh
      rcases lt_trichotomy n 0 with hl|he|hg
      · nlinarith
      · simp [he] at hn
        exact h0 hn
      · nlinarith
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hc : ((2 : ℕ) : ZMod p) = 0 := h
      have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).mp hc)
      omega
    let a : ZMod p := A
    let r : ZMod p := ((B : ZMod p)-a^2)/(2*a)
    obtain ⟨x,hx,hxp,hxr⟩ := residue_in_interval (p : ℤ) r
    have eq : ((x+A : ℤ) : ZMod p)^2 - (x : ZMod p)^2 = (B : ZMod p) := by
      push_cast
      rw [hxr]
      change (r + a)^2 - r^2 = (B : ZMod p)
      have hr : r*(2*a)=(B : ZMod p)-a^2 :=
        div_mul_cancel₀ _ (mul_ne_zero htwo hAn)
      linear_combination hr
    exact rows x (x+A) B (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ _ => eq) (Or.inl (by omega))
  by_cases hcross : (p : ℤ) ≤ (c.val : ℤ)+A
  · exact rows c.val ((c.val : ℤ)+A) B (by omega) (by omega) (by omega)
      (fun _ => by exact_mod_cast hc') (by omega) (by omega) (Or.inl (by omega))
  · have hAp : A < (p : ℤ) := by omega
    have hcA : (c.val : ℤ) < A := by omega
    have hD : ((-B-1).natAbs : ℤ) + p ≤ L := by omega
    exact rows c.val ((c.val : ℤ)+(W-A)) (-B-1) (by omega) (by omega) hD
      (fun _ => by exact_mod_cast hc') (by omega) (by omega) (Or.inr (by ring))

def gridWidth (p : ℕ) := (5*p+1)/2

def reserveCount (q : ℕ) := (q+3)/4

/-- The rectangle lies after the reserved interval in cyclic order. The
margin is measured in complete rows, including one row for the alternative
signed column displacement. -/
def GridFits (p q : ℕ) : Prop :=
  (q - reserveCount q) / gridWidth p ≥
    ( (q-1)/2 + gridWidth p/2) / gridWidth p + p + 1

private theorem linear_grid_difference {p q : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hfit : GridFits p q) (d : ℕ) (hd : d≤(q-1)/2) (c : ZMod p) :
    ∃ z z' : ℕ, z < q-reserveCount q ∧ z' < q-reserveCount q ∧
      gridColor p (z % gridWidth p : ℕ) (z / gridWidth p : ℕ) = c ∧
      gridColor p (z' % gridWidth p : ℕ) (z' / gridWidth p : ℕ) = c ∧
      (z' : ℤ)-z=d := by
  let W := gridWidth p
  let L := (q-reserveCount q)/W
  let B := (d+W/2)/W
  let A : ℤ := (d:ℤ)-(W:ℤ)*B
  have hW : 0 < W := by dsimp [W,gridWidth]; omega
  have hwidth : 5*(p:ℤ)≤2*(W:ℤ) ∧ 2*(W:ℤ)<6*(p:ℤ) := by
    dsimp [W,gridWidth]
    omega
  have hB : B ≤ ((q-1)/2+W/2)/W := Nat.div_le_div_right (Nat.add_le_add_right hd _)
  have hL : B+p+1≤L := by
    unfold GridFits at hfit
    dsimp only [L,W] at *
    omega
  have hA : -(W:ℤ) ≤ 2*A ∧ 2*A ≤ W := by
    let r := (d+W/2)%W
    have hdv : r+W*B=d+W/2 := Nat.mod_add_div (d+W/2) W
    have hmd : r<W := Nat.mod_lt (d+W/2) hW
    have he : (r:ℤ)+((W:ℤ)*B)=(d:ℤ)+(W/2:ℕ) := by
      exact_mod_cast hdv
    have hdv' : (d:ℤ)-(W:ℤ)*B=(r:ℤ)-(W/2:ℕ) := by
      linarith only [he]
    have htwo := Nat.mod_add_div W 2
    have hmod := Nat.mod_lt W (by decide : 0<2)
    dsimp only [A]
    rw [hdv']
    omega
  have he : ∃ x y x' y' : ℤ,
      0 ≤ x ∧ x < (W:ℤ) ∧ 0 ≤ x' ∧ x' < (W:ℤ) ∧
      0 ≤ y ∧ y < (L:ℤ) ∧ 0 ≤ y' ∧ y' < (L:ℤ) ∧
      gridColor p x y = c ∧ gridColor p x' y' = c ∧
      ((W:ℤ)*y'+x')-((W:ℤ)*y+x) = (d:ℤ) := by
    by_cases ha : 0 ≤ A
    · obtain ⟨x,y,x',y',hx,hx',hxx,hxx',hy,hy',hyy,hyy',hc,hc',he⟩ :=
        rectangle_difference (L := (L:ℤ)) hp hwidth (A := A) (B := (B:ℤ))
          (by omega) (by simpa using (show (B:ℤ)+p+1≤L by exact_mod_cast hL)) c
      exact ⟨x,y,x',y',hx,hx',hxx,hxx',hy,hy',hyy,hyy',hc,hc',by dsimp [A] at he; linarith⟩
    · obtain ⟨x,y,x',y',hx,hx',hxx,hxx',hy,hy',hyy,hyy',hc,hc',he⟩ :=
        rectangle_difference (L := (L:ℤ)) hp hwidth (A := -A) (B := -(B:ℤ))
          (by omega) (by simpa using (show (B:ℤ)+p+1≤L by exact_mod_cast hL)) c
      refine ⟨x',y',x,y,hxx,hxx',hx,hx',hyy,hyy',hy,hy',hc',hc,?_⟩
      dsimp [A] at he
      rw [mul_neg] at he
      linarith
  obtain ⟨x,y,x',y',hx,hx',hxx,hxx',hy,hy',hyy,hyy',hc,hc',he⟩ := he
  have encode (u v : ℤ) (hu : 0≤u) (hu' : u<W) (hv : 0≤v) (hv' : v<L) :
      ∃ z : ℕ, z<q-reserveCount q ∧ (z:ℤ)=(W:ℤ)*v+u ∧
        ((z%W:ℕ):ℤ)=u ∧ ((z/W:ℕ):ℤ)=v := by
    let z := v.toNat*W+u.toNat
    have huN : u.toNat<W := by omega
    have hcast : (z:ℤ)=(W:ℤ)*v+u := by
      simp [z,Int.toNat_of_nonneg hu,Int.toNat_of_nonneg hv,mul_comm]
    refine ⟨z,?_,hcast,?_,?_⟩
    · have hvN : v.toNat+1≤L := by omega
      apply lt_of_lt_of_le (b := (v.toNat+1)*W)
      · dsimp [z]
        rw [Nat.succ_mul]
        omega
      exact (Nat.mul_le_mul_right _ hvN).trans (Nat.div_mul_le_self ..)
    · simp [z,Nat.add_mod, Nat.mod_eq_of_lt huN,Int.toNat_of_nonneg hu]
    · have he : (v.toNat*W+u.toNat)/W=v.toNat := Nat.div_eq_of_lt_le
        (by omega) (by rw [Nat.succ_mul]; omega)
      simp [z,he,Int.toNat_of_nonneg hv]
  obtain ⟨z,hz,hz',hzm,hzd⟩ := encode x y hx hx' hy hy'
  obtain ⟨z',hz₁,hz₂,hzm',hzd'⟩ := encode x' y' hxx hxx' hyy hyy'
  change ∃ u v : ℕ, u < _ ∧ v < _ ∧ gridColor p (u%W:ℕ) (u/W:ℕ) = c ∧ gridColor p (v%W:ℕ) (v/W:ℕ) = c ∧ (v:ℤ)-u=d
  exact ⟨z,z',hz,hz₁,by simpa only [hzm,hzd] using hc,by simpa only [hzm',hzd'] using hc',
    by rw [hz',hz₂,he]⟩


private theorem grid_difference {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 3≤p) (hq : 3≤q) (hfit : GridFits p q) (c : ZMod p) (d : ZMod q) :
    ∃ u v : ℕ, u < q-reserveCount q ∧ v < q-reserveCount q ∧
      gridColor p (u%gridWidth p:ℕ) (u/gridWidth p:ℕ)=c ∧
      gridColor p (v%gridWidth p:ℕ) (v/gridWidth p:ℕ)=c ∧
      (v:ZMod q)-(u:ZMod q)=d := by
  have qprime := (Fact.out : q.Prime)
  have half (e : ZMod q) (he : e.val≤(q-1)/2) := linear_grid_difference hp hfit e.val he c
  by_cases hd : d.val≤(q-1)/2
  · obtain ⟨u,v,hu,hv,hcu,hcv,he⟩ := half d hd
    refine ⟨u,v,hu,hv,hcu,hcv,?_⟩
    have ht := congrArg (fun z : ℤ => (z : ZMod q)) he
    push_cast at ht
    simpa only [ZMod.natCast_zmod_val] using ht
  · have hdn : d≠0 := by intro h; simp [h] at hd
    letI : NeZero d := ⟨hdn⟩
    obtain ⟨i,hi⟩ := qprime.odd_of_ne_two (by omega)
    obtain ⟨u,v,hu,hv,hcu,hcv,he⟩ := half (-d) (by rw [ZMod.val_neg_of_ne_zero]; omega)
    refine ⟨v,u,hv,hu,hcv,hcu,?_⟩
    have ht := congrArg (fun z : ℤ => (z : ZMod q)) he
    push_cast at ht
    rw [ZMod.natCast_zmod_val] at ht
    rw [←neg_sub,ht,neg_neg]

theorem partition_reserved_grid (s p q : ℕ) (hs : s≤p) (hp : 3≤p) (hq : 3≤q)
    (hprime : p.Prime) (hqprime : q.Prime) (hfit : GridFits p q)
    (step : ZMod q) (hstep : step≠0) (seed : Fin s) :
    ∃ E : Fin s → Finset (ZMod q), IsColorPartition E ∧ HasFullDifferences E ∧
      ∀ j<reserveCount q, step*(j:ZMod q) ∈ E seed := by
  letI : Fact p.Prime := ⟨hprime⟩
  letI : Fact q.Prime := ⟨hqprime⟩
  let decode (u : ZMod q) := (step⁻¹*u).val
  let label (c : ZMod p) : Fin s := if h : c.val<s then ⟨c.val,h⟩ else seed
  let f (u : ZMod q) : Fin s :=
    if decode u < reserveCount q then seed else
      let z := decode u-reserveCount q
      label (gridColor p (z%gridWidth p:ℕ) (z/gridWidth p:ℕ))
  let E (i : Fin s) : Finset (ZMod q) := Finset.univ.filter fun u => f u=i
  have hdecode (z : ℕ) (hz : z<q) : decode (step*(z:ZMod q))=z := by
    unfold decode
    rw [←mul_assoc,inv_mul_cancel₀ hstep,one_mul,ZMod.val_natCast_of_lt hz]
  refine ⟨E,?_,?_,?_⟩
  · intro u
    exact ⟨f u,by simp [E],fun i hi => by simpa [E] using (Finset.mem_filter.mp hi).2.symm⟩
  · intro i d
    have hi := i.isLt
    let c : ZMod p := (i.val:ZMod p)
    have hc : label c=i := by
      have hv : c.val=i.val := ZMod.val_natCast_of_lt (hi.trans_le hs)
      simp [label,hv,hi]
    obtain ⟨u,v,hu,hv,hcu,hcv,hd⟩ := grid_difference hp hq hfit c (step⁻¹*d)
    let U := step*((u+reserveCount q:ℕ):ZMod q)
    let V := step*((v+reserveCount q:ℕ):ZMod q)
    have reserve_le : reserveCount q≤q := by unfold reserveCount; omega
    have hU : decode U=u+reserveCount q := hdecode _ (by omega)
    have hV : decode V=v+reserveCount q := hdecode _ (by omega)
    have hu' : f U=i := by
      have hle : reserveCount q ≤ u+reserveCount q := Nat.le_add_left _ _
      simp only [f,hU,if_neg (not_lt.mpr hle),Nat.add_sub_cancel,hcu,hc]
    have hv' : f V=i := by
      have hle : reserveCount q ≤ v+reserveCount q := Nat.le_add_left _ _
      simp only [f,hV,if_neg (not_lt.mpr hle),Nat.add_sub_cancel,hcv,hc]
    refine ⟨V,by simp [E,hv'],U,by simp [E,hu'],?_⟩
    dsimp [V,U]
    push_cast
    rw [←mul_sub,add_sub_add_right_eq_sub,hd,←mul_assoc,mul_inv_cancel₀ hstep,one_mul]
  · intro j hj
    have hq' : reserveCount q≤q := by unfold reserveCount; omega
    simp [E,f,hdecode _ (hj.trans_le hq'),hj]

end
end TranslationTiling.Stacking
