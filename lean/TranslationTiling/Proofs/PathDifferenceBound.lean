import TranslationTiling.Proofs.BlockDifferenceBound

namespace TranslationTiling.Stacking
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

private def avoidsPath {s : ℕ} (G : Finset ℕ) (ν : Fin s) (m : ℕ) (f : Fin (m+1) → Fin s) :=
  ∀ j : Fin m, j.val ∈ G → ¬ (f j.castSucc = ν ∧ f j.succ = ν)

private def pathTotal {s : ℕ} (G : Finset ℕ) (ν : Fin s) (m : ℕ) : ℕ :=
  Fintype.card {f // avoidsPath G ν m f}

private def pathLast {s : ℕ} (G : Finset ℕ) (ν : Fin s) (m : ℕ) : ℕ :=
  Fintype.card {f // avoidsPath G ν m f ∧ f (Fin.last m) = ν}

private theorem pathBase {s : ℕ} (G : Finset ℕ) (ν : Fin s) :
    pathTotal G ν 0 = s ∧ pathLast G ν 0 = 1 := by
  have hg (f : Fin 1 → Fin s) : avoidsPath G ν 0 f := fun j => j.elim0
  have h₁ : pathTotal G ν 0 = s := by
    unfold pathTotal
    have he : {f // avoidsPath G ν 0 f} ≃ (Fin 1 → Fin s) :=
      ⟨Subtype.val,fun f => ⟨f,hg f⟩,by intro f; rfl,by intro f; rfl⟩
    simp [Fintype.card_congr he]
  have h₂ : pathLast G ν 0 = 1 := by
    unfold pathLast
    have he : Unique {f // avoidsPath G ν 0 f ∧ f (Fin.last 0) = ν} :=
      ⟨⟨⟨fun _ => ν,hg _,rfl⟩⟩,fun f => Subtype.ext (funext (fun j => by
        have hj : j=Fin.last 0 := by apply Fin.ext; have := j.isLt; omega
        rw [hj]; exact f.property.2))⟩
    letI := he
    exact Fintype.card_unique
  exact ⟨h₁,h₂⟩

private theorem avoidsPath_snoc {s m : ℕ} (G : Finset ℕ) (ν : Fin s)
    (f : Fin (m+1) → Fin s) (a : Fin s) :
    avoidsPath G ν (m+1) (Fin.snoc f a) ↔
      avoidsPath G ν m f ∧ (m ∈ G → ¬ (f (Fin.last m) = ν ∧ a = ν)) := by
  have h₂ (j : Fin m) : j.castSucc.succ = j.succ.castSucc := rfl
  have h₃ : (Fin.last m).succ = Fin.last (m+1) := rfl
  constructor
  · intro h
    refine ⟨fun j hj => ?_,fun hm => ?_⟩
    · simpa only [h₂,Fin.snoc_castSucc] using h j.castSucc hj
    · simpa only [h₃,Fin.snoc_castSucc,Fin.snoc_last] using h (Fin.last m) hm
  · rintro ⟨h,hl⟩ j hj
    induction j using Fin.lastCases with
    | last => simpa only [h₃,Fin.snoc_castSucc,Fin.snoc_last] using hl hj
    | cast j => simpa only [h₂,Fin.snoc_castSucc] using h j hj

private theorem pathRecurrence {s : ℕ} (G : Finset ℕ) (ν : Fin s) (m : ℕ) :
    pathTotal G ν (m+1) = (s-1)*pathTotal G ν m + pathLast G ν (m+1) ∧
    pathLast G ν (m+1) + (if m ∈ G then pathLast G ν m else 0) = pathTotal G ν m := by
  let A := {f // avoidsPath G ν m f}
  let B := {f : A // f.val (Fin.last m) = ν}
  let C := {f : A // ¬ (m ∈ G ∧ f.val (Fin.last m) = ν)}
  let E := {a : Fin s // a ≠ ν}
  have hE : Fintype.card E = s-1 := by
    unfold E
    rw [Fintype.card_subtype_compl]
    simp
  have hB : Fintype.card B = pathLast G ν m := by
    unfold pathLast
    exact Fintype.card_congr ⟨fun f => ⟨f.val.val,f.val.property,f.property⟩,
      fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,by intro f; rfl,by intro f; rfl⟩
  have hC : Fintype.card C = pathLast G ν (m+1) := by
    unfold pathLast
    let e : C ≃ {f // avoidsPath G ν (m+1) f ∧ f (Fin.last (m+1)) = ν} :=
      { toFun := fun f => ⟨Fin.snoc f.val.val ν,(avoidsPath_snoc G ν _ _).mpr
          ⟨f.val.property,fun hm h => f.property ⟨hm,h.1⟩⟩,Fin.snoc_last ..⟩
        invFun := fun f =>
          let h := (avoidsPath_snoc G ν (Fin.init f.val) ν).mp
            (by
              have he := congrArg (Fin.snoc (Fin.init f.val)) f.property.2
              rw [←he,Fin.snoc_init_self]; exact f.property.1)
          ⟨⟨Fin.init f.val,h.1⟩,fun hbad => h.2 hbad.1 ⟨hbad.2,rfl⟩⟩
        left_inv := by
          intro f
          apply Subtype.ext
          apply Subtype.ext
          simp
        right_inv := by
          intro f
          apply Subtype.ext
          change Fin.snoc (Fin.init f.val) ν = f.val
          exact ((congrArg (Fin.snoc (Fin.init f.val)) f.property.2).symm).trans (Fin.snoc_init_self ..) }
    exact Fintype.card_congr e
  have hAE : Fintype.card (A × E) =
      Fintype.card {f // avoidsPath G ν (m+1) f ∧ f (Fin.last (m+1)) ≠ ν} := by
    let e : A × E ≃ {f // avoidsPath G ν (m+1) f ∧ f (Fin.last (m+1)) ≠ ν} :=
      { toFun := fun (f,a) => ⟨Fin.snoc f.val a.val,(avoidsPath_snoc G ν _ _).mpr
          ⟨f.property,fun _ h => a.property h.2⟩,by simpa using a.property⟩
        invFun := fun f =>
          let h := (avoidsPath_snoc G ν (Fin.init f.val) (f.val (Fin.last (m+1)))).mp
            (by rw [Fin.snoc_init_self]; exact f.property.1)
          (⟨Fin.init f.val,h.1⟩,⟨_,f.property.2⟩)
        left_inv := by
          rintro ⟨f,a⟩
          apply Prod.ext <;> apply Subtype.ext
          · change Fin.init (Fin.snoc (α := fun _ : Fin (m+2) => Fin s) f.val a.val) = f.val
            exact Fin.init_snoc ..
          · change Fin.snoc (α := fun _ : Fin (m+2) => Fin s) f.val a.val (Fin.last (m+1)) = a.val
            exact Fin.snoc_last ..
        right_inv := by intro f; apply Subtype.ext; exact Fin.snoc_init_self .. }
    exact Fintype.card_congr e
  have hsplit := Fintype.card_subtype_compl (fun f : {f // avoidsPath G ν (m+1) f} =>
    f.val (Fin.last (m+1)) = ν)
  have hsplit' : Fintype.card A*(s-1)=pathTotal G ν (m+1)-pathLast G ν (m+1) := by
    rw [←hE,←Fintype.card_prod]
    refine hAE.trans ?_
    refine (Fintype.card_congr ?_).trans (hsplit.trans ?_)
    · exact ⟨fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,
        fun f => ⟨f.val.val,f.val.property,f.property⟩,by intro f; rfl,by intro f; rfl⟩
    · apply congrArg (fun n => pathTotal G ν (m+1)-n)
      exact Fintype.card_congr ⟨fun f => ⟨f.val.val,f.val.property,f.property⟩,
        fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,by intro f; rfl,by intro f; rfl⟩
  have hLastLe : pathLast G ν (m+1) ≤ pathTotal G ν (m+1) := by
    unfold pathLast pathTotal
    exact Fintype.card_le_of_injective (fun f => ⟨f.val,f.property.1⟩)
      (fun _ _ h => Subtype.ext (congrArg (fun f : {f // avoidsPath G ν (m+1) f} => f.val) h))
  constructor
  · change pathTotal G ν (m+1) = (s-1)*Fintype.card A + pathLast G ν (m+1)
    rw [mul_comm (s-1)]
    omega
  · change _ = Fintype.card A
    rw [←hC]
    by_cases hm : m ∈ G
    · rw [if_pos hm,←hB]
      have hn := Fintype.card_subtype_compl (fun f : A => f.val (Fin.last m) = ν)
      change Fintype.card {f : A // ¬ f.val (Fin.last m) = ν} = _ at hn
      have hc : Fintype.card C = Fintype.card {f : A // ¬ f.val (Fin.last m) = ν} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (by intro f; simp [hm])
      rw [hc,hn]
      exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
    · rw [if_neg hm,add_zero]
      exact Fintype.card_congr ⟨Subtype.val,fun f => ⟨f,by simp [hm]⟩,
        by intro f; rfl,by intro f; rfl⟩


/-- Among valid prefixes, the fraction ending in the designated color is
between \((s-1)/s^2\) and \(1/s\). -/
private theorem pathLastBounds {s : ℕ} (hs : 2≤s) (G : Finset ℕ) (ν : Fin s) (m : ℕ) :
    s*pathLast G ν m ≤ pathTotal G ν m ∧
      (s-1)*pathTotal G ν m ≤ s^2*pathLast G ν m := by
  induction m with
  | zero =>
    rw [(pathBase G ν).1,(pathBase G ν).2]
    exact ⟨by simp,by rw [pow_two,mul_one]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)⟩
  | succ m ih =>
    obtain ⟨hA,hL⟩ := pathRecurrence G ν m
    let A := pathTotal G ν m
    let A' := pathTotal G ν (m+1)
    let L' := pathLast G ν (m+1)
    change A'=(s-1)*A+L' at hA
    have hL' : L'≤A := by dsimp [A,L']; omega
    have hs' : s-1+1=s := by omega
    have hx : (s-1)*L'≤(s-1)*A := Nat.mul_le_mul_left _ hL'
    have hu : A'≤s*A := by
      rw [←hs',Nat.add_mul,one_mul,hA]
      exact Nat.add_le_add_left hL' _
    refine ⟨?_,?_⟩
    · change s*L'≤A'
      rw [←hs',Nat.add_mul,one_mul,hA]
      exact Nat.add_le_add_right hx _
    · have hl : (s-1)*A≤s*L' := by
        rw [Nat.mul_sub_right_distrib,one_mul]
        have hsum : A≤L'+pathLast G ν m := by split_ifs at hL <;> dsimp [A,L'] <;> omega
        have hh := Nat.mul_le_mul_left s hsum
        rw [Nat.mul_add] at hh
        have hh2 : s*pathLast G ν m ≤ A := ih.1
        omega
      rw [pow_two,mul_assoc]
      exact (Nat.mul_le_mul_left _ hu).trans
        (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hl)

private def activeEdges (G : Finset ℕ) (m : ℕ) := (G.filter (· < m)).card

private theorem activeEdges_succ (G : Finset ℕ) (m : ℕ) :
    activeEdges G (m+1) = activeEdges G m + if m∈G then 1 else 0 := by
  unfold activeEdges
  by_cases h : m∈G
  · rw [if_pos h,show G.filter (· < m+1) = insert m (G.filter (· < m)) by
      ext j; simp only [Finset.mem_insert,Finset.mem_filter]
      by_cases hj : j=m
      · subst j; simp [h]
      · have hh : j<m+1 ↔ j<m := by omega
        simp [hj,hh]]
    rw [Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h,add_zero]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    by_cases hj : j=m
    · simp [hj,h]
    · have hh : j<m+1 ↔ j<m := by omega
      simp [hh]

private theorem pathTotal_le {s : ℕ} (hs : 2≤s) (G : Finset ℕ) (ν : Fin s) (m : ℕ) :
    (pathTotal G ν m:ℝ) ≤ (s:ℝ)^(m+1) *
      Real.exp (-(activeEdges G m:ℝ)*(((s:ℝ)-1)/(s:ℝ)^3)) := by
  have hs₀ : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have hs₁ : (1:ℝ)≤s := by exact_mod_cast (by omega : 1≤s)
  let u : ℝ := ((s:ℝ)-1)/(s:ℝ)^3
  induction m with
  | zero => simp [pathBase,activeEdges]
  | succ m ih =>
    obtain ⟨hA,hL⟩ := pathRecurrence G ν m
    rw [activeEdges_succ,pow_succ]
    have hrec : pathTotal G ν (m+1) + (if m∈G then pathLast G ν m else 0) =
        s*pathTotal G ν m := by
      rw [hA,add_assoc,hL]
      calc
        _ = (s-1+1)*pathTotal G ν m := by rw [Nat.add_mul,one_mul]
        _ = _ := congrArg (fun z => z*pathTotal G ν m) (by omega)
    by_cases hm : m∈G
    · rw [if_pos hm] at hrec ⊢
      push_cast
      have hrec' : (pathTotal G ν (m+1):ℝ) + pathLast G ν m = s*pathTotal G ν m := by exact_mod_cast hrec
      have hb := (pathLastBounds hs G ν m).2
      have hc : ((s:ℝ)-1)*pathTotal G ν m ≤ (s:ℝ)^2*pathLast G ν m := by
        have he : ((s-1:ℕ):ℝ) = (s:ℝ)-1 := by push_cast [Nat.cast_sub (by omega : 1≤s)]; rfl
        rw [←he]
        exact_mod_cast hb
      have hd : (s:ℝ)*pathTotal G ν m*u ≤ pathLast G ν m := by
        dsimp [u]
        field_simp
        nlinarith only [hc]
      have he : (pathTotal G ν (m+1):ℝ) ≤ (s:ℝ)*pathTotal G ν m*(1-u) := by
        rw [mul_sub,mul_one]; linarith
      have hf := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg u)
        (show 0≤(s:ℝ)*pathTotal G ν m by positivity)
      refine he.trans (hf.trans ?_)
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hs₀.le)
        (Real.exp_pos (-u)).le
      have hexp : -((activeEdges G m:ℝ)+1)*u = -(activeEdges G m:ℝ)*u + -u := by ring
      rw [hexp,Real.exp_add]
      exact hh.trans_eq (by ring)
    · rw [if_neg hm,add_zero] at hrec ⊢
      rw [show (pathTotal G ν (m+1):ℝ)=(s:ℝ)*pathTotal G ν m by exact_mod_cast hrec]
      exact (mul_le_mul_of_nonneg_left ih hs₀.le).trans_eq (by ring)


private theorem bad_reserved_path_le {q s : ℕ} [Fact q.Prime] (hs : 2≤s)
    (D : Finset (ZMod q)) (hD : D.card≤(q+2)/3) (seed ν : Fin s)
    (d : ZMod q) (hd : d≠0) (hq : 7≤q) :
    ((Finset.univ.filter (fun f : Coloring q s =>
      BadDifference (fun x => if x∈D then seed else f x) ν d)).card:ℝ) ≤
      (s:ℝ)^q*Real.exp (-((q:ℝ)-7)/3*(((s:ℝ)-1)/(s:ℝ)^3)) := by
  let v (i : ℕ) : ZMod q := i*d
  have hv {i j : ℕ} (hi : i<q) (hj : j<q) (h : v i=v j) : i=j := by
    have he : (i : ZMod q) = j := mul_right_cancel₀ hd h
    simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using congrArg ZMod.val he
  let R := Finset.range (q-1)
  let bad₀ := R.filter (fun i => v i ∈ D)
  let bad₁ := R.filter (fun i => v (i+1) ∈ D)
  let G := R \ (bad₀ ∪ bad₁)
  have hbad₀ : bad₀.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn v
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj he
      have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact hv (by omega) (by omega) he
  have hbad₁ : bad₁.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn (fun i => v (i+1))
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj he
      have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have := hv (by omega : i+1<q) (by omega : j+1<q) he
      omega
  have hG : q-1 ≤ G.card+2*D.card := by
    have hs : bad₀ ∪ bad₁ ⊆ R := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
    have h₁ := Finset.card_sdiff_add_card_eq_card hs
    have h₂ := Finset.card_union_le bad₀ bad₁
    rw [Finset.card_range] at h₁
    change G.card + _ = _ at h₁
    omega
  have hcount : q ≤ 3*G.card+7 := by omega
  have hq' : q-1+1=q := by omega
  have hcard : activeEdges G (q-1)=G.card := by
    unfold activeEdges
    rw [Finset.filter_eq_self.mpr]
    intro i hi
    exact Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1
  let bad := Finset.univ.filter (fun f : Coloring q s =>
    BadDifference (fun x => if x∈D then seed else f x) ν d)
  let restrict (f : ↥bad) : {f // avoidsPath G ν (q-1) f} :=
    ⟨fun j => f.val (v j.val),by
      intro j hj h
      obtain ⟨hr,hno⟩ := Finset.mem_sdiff.mp hj
      have he₀ : v j.val∉D := fun he => hno (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,he⟩))
      have he₁ : v (j.val+1)∉D := fun he => hno (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,he⟩))
      exact (Finset.mem_filter.mp f.property).2 ⟨v (j.val+1),v j.val,
        by simpa [he₁] using h.2,by simpa [he₀] using h.1,by
          simp only [v,Nat.cast_add,Nat.cast_one]; ring⟩⟩
  have hinj : Function.Injective restrict := by
    intro f g he
    apply Subtype.ext
    funext x
    let i := (x/d).val
    have hi : i<q-1+1 := by rw [hq']; exact ZMod.val_lt _
    have hx : v i=x := by
      change ((x/d).val:ZMod q)*d=x
      rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hd]
    simpa only [restrict,hx] using congrFun (congrArg Subtype.val he) (⟨i,hi⟩ : Fin (q-1+1))
  have hc := Fintype.card_le_of_injective restrict hinj
  rw [Fintype.card_coe] at hc
  have hnat : bad.card≤pathTotal G ν (q-1) := hc
  have hs' : (1:ℝ)≤s := by exact_mod_cast (by omega : 1≤s)
  have hr : (q:ℝ) ≤ 3*G.card+7 := by exact_mod_cast hcount
  refine (show (bad.card:ℝ) ≤ pathTotal G ν (q-1) by exact_mod_cast hnat).trans
    ((pathTotal_le hs G ν _).trans ?_)
  rw [hq',hcard]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hu : 0≤((s:ℝ)-1)/(s:ℝ)^3 := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hu

def pathLabelBits (X q : ℕ) : ℕ := Nat.log 2 (X*((q-1)/2))+1

/-- Arithmetic test for a prime that suffices for the path estimate. -/
def PathPrimeSize (X q : ℕ) : Prop :=
  7<q ∧ 2082*X^3*pathLabelBits X q < 1000*(q-7)*(X-1)

theorem diffRatio_cross {s X : ℕ} (hs : 2≤s) (hX : s≤X) :
    (X-1)*s^3 ≤ (s-1)*X^3 := by
  have hs' : (2:ℝ)≤s := by exact_mod_cast hs
  have hX' : (s:ℝ)≤X := by exact_mod_cast hX
  have hpos : 0≤((s:ℝ)-1)*(X:ℝ)^2+((s:ℝ)-1)*s*X-(s:ℝ)^2 := by
    have h := mul_nonneg (show 0≤(s:ℝ) by positivity) (show 0≤(X:ℝ)-s by linarith)
    have h₁ := mul_nonneg (show 0≤(s:ℝ)-2 by linarith) (show 0≤(s:ℝ)*X by positivity)
    have h₂ := mul_nonneg (show 0≤(s:ℝ)-1 by linarith) (show 0≤(X:ℝ)^2 by positivity)
    nlinarith only [h,h₁,h₂]
  have hh := mul_nonneg (show 0≤(X:ℝ)-s by linarith) hpos
  have hreal : ((X:ℝ)-1)*(s:ℝ)^3≤((s:ℝ)-1)*(X:ℝ)^3 := by nlinarith only [hh]
  have hx : ((X-1:ℕ):ℝ)=(X:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hs₁ : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [←hx,←hs₁] at hreal
  exact_mod_cast hreal

theorem PathPrimeSize.of_le {X Y q : ℕ} (hX : 2≤X) (hXY : X≤Y)
    (hY : PathPrimeSize Y q) : PathPrimeSize X q := by
  refine ⟨hY.1,?_⟩
  have hl : pathLabelBits X q ≤ pathLabelBits Y q :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul_right _ hXY))
  refine Nat.lt_of_mul_lt_mul_right (show (2082*X^3*pathLabelBits X q)*Y^3 <
    (1000*(q-7)*(X-1))*Y^3 from ?_)
  calc
    (2082*X^3*pathLabelBits X q)*Y^3 ≤ X^3*(2082*Y^3*pathLabelBits Y q) := by
      rw [show X^3*(2082*Y^3*pathLabelBits Y q)=2082*X^3*pathLabelBits Y q*Y^3 by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
    _ < X^3*(1000*(q-7)*(Y-1)) :=
      Nat.mul_lt_mul_of_pos_left hY.2 (by positivity)
    _ ≤ 1000*(q-7)*(X-1)*Y^3 := by
      have hc := Nat.mul_le_mul_left (1000*(q-7)) (diffRatio_cross hX hXY)
      convert hc using 1 <;> ring

private theorem pathDecay {s X q : ℕ} (hs : 2≤s) (hX : s≤X) (hq : PathPrimeSize X q) :
    (694:ℝ)/1000 * pathLabelBits X q <
      ((q:ℝ)-7)/3*(((s:ℝ)-1)/(s:ℝ)^3) := by
  have hs₀ : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have hX₀ : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  have hq₀ : (7:ℝ)<q := by exact_mod_cast hq.1
  have hm := diffRatio_cross hs hX
  have hcross : ((X:ℝ)-1)*(s:ℝ)^3 ≤ ((s:ℝ)-1)*(X:ℝ)^3 := by
    have hx : ((X-1:ℕ):ℝ)=(X:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    have hs₁ : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [←hx,←hs₁]
    exact_mod_cast hm
  have hbase : (2082:ℝ)*X^3*pathLabelBits X q < 1000*((q:ℝ)-7)*((X:ℝ)-1) := by
    have hq₁ : ((q-7:ℕ):ℝ)=(q:ℝ)-7 := by rw [Nat.cast_sub (le_of_lt hq.1)]; norm_num
    have hx : ((X-1:ℕ):ℝ)=(X:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [←hq₁,←hx]
    exact_mod_cast hq.2
  calc
    _ < ((q:ℝ)-7)/3*(((X:ℝ)-1)/(X:ℝ)^3) := by
      field_simp
      linarith only [hbase]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr hcross

private def halfLabels (q s : ℕ) [NeZero q] : Finset (Fin s × ZMod q) :=
  Finset.univ.product (Finset.univ.filter fun d : ZMod q => 0<d.val ∧ d.val≤(q-1)/2)

private theorem halfLabels_card_le (q s : ℕ) [NeZero q] :
    (halfLabels q s).card≤s*((q-1)/2) := by
  unfold halfLabels
  simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  refine (Finset.card_le_card_of_injOn (fun d : ZMod q => d.val-1)
    (t := Finset.range ((q-1)/2)) ?_ ?_).trans_eq (Finset.card_range _)
  · intro d hd
    have hh := (Finset.mem_filter.mp hd).2
    change d.val-1 ∈ Finset.range _
    exact Finset.mem_range.mpr (by omega)
  · intro d hd e he h
    have h₁ := (Finset.mem_filter.mp hd).2
    have h₂ := (Finset.mem_filter.mp he).2
    change d.val-1=e.val-1 at h
    exact ZMod.val_injective _ (by omega)

private theorem halfLabels_lt_exp {q s X : ℕ} [NeZero q] (hsX : s≤X) :
    ((halfLabels q s).card:ℝ) < Real.exp ((694:ℝ)/1000 * pathLabelBits X q) := by
  let N := X*((q-1)/2)
  let k := pathLabelBits X q
  have hN : N<2^k := Nat.lt_pow_succ_log_self (by decide) N
  have hk : (0:ℝ)<k := by exact_mod_cast (show 0<k by unfold k pathLabelBits; omega)
  have hlog : Real.log 2 < (694:ℝ)/1000 := Real.log_two_lt_d9.trans (by norm_num)
  have h₁ : ((halfLabels q s).card:ℝ) < (2:ℝ)^k := by
    exact_mod_cast (halfLabels_card_le q s |>.trans (Nat.mul_le_mul_right _ hsX) |>.trans_lt hN)
  refine h₁.trans ?_
  rw [show (2:ℝ)^k = Real.exp ((k:ℝ)*Real.log 2) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]]
  exact Real.exp_lt_exp.mpr (by nlinarith only [mul_lt_mul_of_pos_right hlog hk])

theorem partition_reserved_paths (s X q : ℕ) (hs : 0<s) (hsX : s≤X)
    (hq : q.Prime) (hsize : PathPrimeSize X q)
    (D : Finset (ZMod q)) (hD : D.card≤(q+2)/3) (seed : Fin s) :
    ∃ E : Fin s → Finset (ZMod q), IsColorPartition E ∧ HasFullDifferences E ∧ D⊆E seed := by
  let _ : Fact q.Prime := ⟨hq⟩
  let extend (f : ZMod q → Fin s) (x : ZMod q) : Fin s := if x∈D then seed else f x
  suffices h : ∃ f, ∀ ν d, d≠0 → ∃ x y, extend f x=ν ∧ extend f y=ν ∧ x-y=d by
    obtain ⟨f,hf⟩ := h
    let E (ν : Fin s) := (Finset.univ : Finset (ZMod q)).filter (fun x => extend f x=ν)
    refine ⟨E,?_,?_,fun x hx => by simp [E,extend,hx]⟩
    · intro x
      exact ⟨extend f x,by simp [E],fun ν hν => by simpa [E] using (Finset.mem_filter.mp hν).2.symm⟩
    · intro ν d
      by_cases hd : d=0
      · obtain ⟨x,y,hx,hy,_⟩ := hf ν 1 one_ne_zero
        exact ⟨x,by simp [E,hx],x,by simp [E,hx],by simp [hd]⟩
      · obtain ⟨x,y,hx,hy,he⟩ := hf ν d hd
        exact ⟨x,by simp [E,hx],y,by simp [E,hy],he⟩
  by_cases hs1 : s=1
  · subst s
    refine ⟨fun _ => seed,fun ν d _ => ⟨d,0,?_,?_,sub_zero _⟩⟩ <;>
      exact Subsingleton.elim (α:=Fin 1) _ _
  let bad (p : Fin s × ZMod q) : Finset (ZMod q → Fin s) :=
    Finset.univ.filter fun f => BadDifference (extend f) p.1 p.2
  let all := (halfLabels q s).biUnion bad
  let u := (694:ℝ)/1000 * pathLabelBits X q
  have hbound (p : Fin s × ZMod q) (hp : p ∈ halfLabels q s) :
      ((bad p).card:ℝ) ≤ (s:ℝ)^q * Real.exp (-u) := by
    have hdv := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2.1
    have hd : p.2≠0 := by intro h; simp [h] at hdv
    exact (bad_reserved_path_le (by omega) D hD seed p.1 p.2 hd hsize.1.le).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          have he := pathDecay (by omega : 2≤s) hsX hsize
          dsimp [u]; linarith)) (by positivity))
  have hlabel : (((halfLabels q s).card:ℕ):ℝ) < Real.exp u := halfLabels_lt_exp hsX
  have hall : all.card<(Finset.univ : Finset (ZMod q → Fin s)).card := by
    have hc : (all.card:ℝ) ≤ ∑ p ∈ halfLabels q s, ((bad p).card:ℝ) := by
      exact_mod_cast (show all.card ≤ ∑ p ∈ halfLabels q s, (bad p).card from Finset.card_biUnion_le)
    have hm : (all.card:ℝ) ≤ ((halfLabels q s).card:ℝ)*((s:ℝ)^q*Real.exp (-u)) := by
      exact hc.trans (by simpa [nsmul_eq_mul] using Finset.sum_le_sum hbound)
    have hh := mul_lt_mul_of_pos_right hlabel (show 0<(s:ℝ)^q*Real.exp (-u) by positivity)
    have cancel : Real.exp u * ((s:ℝ)^q * Real.exp (-u)) = (s:ℝ)^q := by
      rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    rw [cancel] at hh
    have hlt : (all.card:ℝ)<(s:ℝ)^q := hm.trans_lt hh
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact_mod_cast hlt
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hall
  have hgood (ν : Fin s) (d : ZMod q) (h₁ : 0<d.val) (h₂ : d.val≤(q-1)/2) :
      ∃ x y, extend f x=ν ∧ extend f y=ν ∧ x-y=d := by
    by_contra h
    exact hf (Finset.mem_biUnion.mpr
      ⟨(ν,d),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h₁,h₂⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  refine ⟨f,fun ν d hd => ?_⟩
  have hdv : 0<d.val := by
    by_contra! h
    apply hd
    exact ZMod.val_injective _ (by simp [Nat.eq_zero_of_le_zero h])
  by_cases h : d.val≤(q-1)/2
  · exact hgood ν d hdv h
  · obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by have := hsize.1; omega)
    letI : NeZero d := ⟨hd⟩
    have hval := ZMod.val_neg_of_ne_zero d
    have hv := ZMod.val_lt d
    obtain ⟨x,y,hx,hy,he⟩ := hgood ν (-d) (by rw [hval]; omega) (by rw [hval]; omega)
    exact ⟨y,x,hy,hx,by rw [←neg_sub,he,neg_neg]⟩

end
end TranslationTiling.Stacking
