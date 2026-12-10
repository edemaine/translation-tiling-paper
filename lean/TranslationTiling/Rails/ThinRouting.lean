import TranslationTiling.FourLayer.EffectiveMatching

/-! Adjacent exchanges give a bounded routing schedule for the narrow rail. -/

namespace TranslationTiling.Rails.Thin
open Compiler.Effective
open FourLayer (TableValid tablePermutation)
open scoped Classical
noncomputable section

abbrev Move := Bool × ℕ

def exchange (k i : ℕ) : ℕ :=
  if i = k then k+1 else if i = k+1 then k else i

theorem exchange_twice (k i : ℕ) : exchange k (exchange k i) = i := by
  unfold exchange
  split_ifs <;> omega

theorem exchange_lt {a k i : ℕ} (hk : k+1 < a) (hi : i < a) :
    exchange k i < a := by
  unfold exchange
  split_ifs <;> omega

def tabulate (a : ℕ) (f : ℕ → ℕ) : List ℕ := (List.range a).map f

@[simp] theorem length_tabulate (a : ℕ) (f : ℕ → ℕ) : (tabulate a f).length = a := by
  simp [tabulate]

@[simp] theorem get_tabulate {a i : ℕ} (hi : i < a) (f : ℕ → ℕ) :
    (tabulate a f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [tabulate]

private theorem tabulate_valid {a : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < a, f i < a) (hinj : ∀ i < a, ∀ j < a, f i = f j → i = j) :
    TableValid a (tabulate a f) := by
  refine ⟨length_tabulate _ _, fun i hi => ?_, fun i hi j hj => ?_⟩
  · rw [List.mem_range] at hi
    rw [get_tabulate hi]
    exact hf i hi
  · rw [List.mem_range] at hi hj
    rw [get_tabulate hi,get_tabulate hj]
    exact or_iff_not_imp_right.mpr (fun h => hinj i hi j hj (not_not.mp h))

def firstRows (a : ℕ) : List ℕ :=
  tabulate a (fun i => if i+1<a then i+1 else 0)

def lastRows (a : ℕ) (p : List ℕ) : List ℕ :=
  tabulate a (fun i => p.getD ((firstRows a).getD i 0) 0)

theorem first_valid (a : ℕ) : TableValid a (firstRows a) := by
  unfold firstRows
  apply tabulate_valid
  · intro i hi; split_ifs <;> omega
  · intro i hi j hj he
    split_ifs at he <;> omega

theorem last_valid {a : ℕ} {p : List ℕ} (hp : TableValid a p) :
    TableValid a (lastRows a p) := by
  unfold lastRows
  have h := first_valid a
  apply tabulate_valid
  · intro i hi
    exact hp.2.1 _ (List.mem_range.mpr (h.2.1 i (List.mem_range.mpr hi)))
  · intro i hi j hj he
    have hr := hp.2.2 _ (List.mem_range.mpr (h.2.1 i (List.mem_range.mpr hi)))
      _ (List.mem_range.mpr (h.2.1 j (List.mem_range.mpr hj)))
    exact (h.2.2 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)).resolve_right
      (not_not.mpr (hr.resolve_right (not_not.mpr he)))

def advance (a : ℕ) (s : List ℕ) (m : Move) : List ℕ :=
  if m.1 then s else tabulate a (fun i => s.getD (exchange m.2 i) 0)

def Allowed (a : ℕ) (q s : List ℕ) (m : Move) : Prop :=
  if m.1 then m.2 < a ∧ s.getD (a-1) 0 = q.getD m.2 0 else m.2+1 < a

theorem valid_advance {a : ℕ} {q s : List ℕ} {m : Move}
    (hs : TableValid a s) (hm : Allowed a q s m) : TableValid a (advance a s m) := by
  by_cases hb : m.1 = true
  · simpa only [advance,hb,if_pos] using hs
  · rw [advance,if_neg hb]
    rw [Allowed,if_neg hb] at hm
    apply tabulate_valid
    · intro i hi
      exact hs.2.1 _ (List.mem_range.mpr (exchange_lt hm hi))
    · intro i hi j hj he
      have hn := hs.2.2 _ (List.mem_range.mpr (exchange_lt hm hi))
        _ (List.mem_range.mpr (exchange_lt hm hj))
      have he' := congrArg (exchange m.2) (hn.resolve_right (not_not.mpr he))
      simpa only [exchange_twice] using he'

inductive Walk (a : ℕ) (q : List ℕ) : List ℕ → List ℕ → List Move → Prop
  | nil (s : List ℕ) : Walk a q s s []
  | cons {s t : List ℕ} {l : List Move} (m : Move) :
      Allowed a q s m → Walk a q (advance a s m) t l → Walk a q s t (m::l)

theorem Walk.append {a : ℕ} {q s t u : List ℕ} {l m : List Move}
    (h₁ : Walk a q s t l) (h₂ : Walk a q t u m) : Walk a q s u (l++m) := by
  induction h₁ with
  | nil => exact h₂
  | cons b hb _ ih => exact .cons b hb (ih h₂)

theorem Walk.valid {a : ℕ} {q s t : List ℕ} {l : List Move}
    (hw : Walk a q s t l) (hs : TableValid a s) : TableValid a t := by
  induction hw with
  | nil => exact hs
  | cons _ h _ ih => exact ih (valid_advance hs h)

private theorem move_right {a : ℕ} (q : List ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j<a)
    (s : List ℕ) :
    ∃ t l, Walk a q s t l ∧ l.length = j-i ∧ t.getD j 0 = s.getD i 0 ∧
      ∀ k, j<k → k<a → t.getD k 0 = s.getD k 0 := by
  induction he : j-i using Nat.strong_induction_on generalizing i s with
  | h d ih =>
    by_cases hi : i=j
    · subst i
      exact ⟨s,[],.nil _,by simp; omega,rfl,fun _ _ _ => rfl⟩
    let m : Move := (false,i)
    have hm : Allowed a q s m := by simp [Allowed,m]; omega
    have hn : j-(i+1)<d := by omega
    obtain ⟨t,l,hw,hlen,hend,habove⟩ :=
      ih _ hn (by omega) (advance a s m) rfl
    refine ⟨t,m::l,.cons m hm hw,by simp [hlen]; omega,?_,?_⟩
    · rw [hend]
      simp only [advance,m,Bool.false_eq_true,if_false]
      rw [get_tabulate (show i+1<a by omega)]
      simp [exchange,show i+1≠i by omega]
    · intro k hkj hka
      rw [habove k hkj hka]
      simp only [advance,m,Bool.false_eq_true,if_false]
      rw [get_tabulate hka]
      simp [exchange,show k≠i by omega,show k≠i+1 by omega]

private theorem find_row {a : ℕ} {s : List ℕ} (hs : TableValid a s) {j : ℕ} (hj : j<a) :
    ∃ i<a, s.getD i 0=j := by
  let e := tablePermutation a s hs
  let i := e.symm ⟨j,hj⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val (e.apply_symm_apply ⟨j,hj⟩)⟩

private theorem sort_rows {a : ℕ} (q target : List ℕ) (ht : TableValid a target)
    (n : ℕ) (hn : n ≤ a) (s : List ℕ) (hs : TableValid a s)
    (hfixed : ∀ j, n≤j → j<a → s.getD j 0 = target.getD j 0) :
    ∃ l, Walk a q s target l ∧ l.length ≤ n*a := by
  induction n generalizing s with
  | zero =>
    have he : s = target := by
      apply List.ext_getElem (hs.1.trans ht.1.symm)
      intro j hjs hjt
      have hja : j<a := hs.1 ▸ hjs
      simpa only [List.getD_eq_getElem _ _ hjs, List.getD_eq_getElem _ _ hjt] using
        hfixed j (by omega) hja
    exact ⟨[],he ▸ .nil s,by simp⟩
  | succ n ih =>
    have hna : n < a := by omega
    obtain ⟨i,hi,he⟩ := find_row hs (ht.2.1 n (List.mem_range.mpr hna))
    have hin : i ≤ n := by
      by_contra! hni
      rw [hfixed i (by omega) hi] at he
      have := (ht.2.2 i (List.mem_range.mpr hi) n (List.mem_range.mpr hna)).resolve_right
        (not_not.mpr he)
      omega
    obtain ⟨t,l,hw,hl,he',habove⟩ := move_right q hin hna s
    have ht' := hw.valid hs
    obtain ⟨l',hw',hl'⟩ := ih (by omega) t ht' (by
      intro j hj hja
      rcases eq_or_lt_of_le hj with rfl | hnj
      · exact he'.trans he
      · rw [habove j hnj hja,hfixed j (by omega) hja])
    refine ⟨l++l',hw.append hw',?_⟩
    rw [List.length_append, Nat.succ_mul]
    omega

private theorem add_ports {a : ℕ} (ha : 0<a) {q : List ℕ} (hq : TableValid a q)
    (js : List ℕ) (hjs : ∀ j∈js, j<a) (s : List ℕ) (hs : TableValid a s) :
    ∃ t l, Walk a q s t l ∧ l.length ≤ js.length*a ∧ ∀ j∈js, (true,j)∈l := by
  induction js generalizing s with
  | nil => exact ⟨s,[],.nil _,by simp,by simp⟩
  | cons j js ih =>
    have hj := hjs j (by simp)
    obtain ⟨i,hi,he⟩ := find_row hs (hq.2.1 j (List.mem_range.mpr hj))
    obtain ⟨u,l,hw,hl,he',_⟩ := move_right q (show i≤a-1 by omega) (show a-1<a by omega) s
    have hp : Allowed a q u (true,j) := ⟨hj,he'.trans he⟩
    obtain ⟨t,m,hm,hml,hmp⟩ := ih (fun k hk => hjs k (by simp [hk])) u (hw.valid hs)
    refine ⟨t,l++(true,j)::m,hw.append (.cons (true,j) hp (by simpa [advance] using hm)),?_,?_⟩
    · rw [List.length_append,List.length_cons,List.length_cons,Nat.succ_mul]
      omega
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hmp k hk))

theorem walk_exists {a : ℕ} (ha : 0<a) {p q : List ℕ}
    (hp : TableValid a p) (hq : TableValid a q) :
    ∃ l, Walk a q (firstRows a) (lastRows a p) l ∧
      l.length ≤ 2*a*a ∧ ∀ j∈List.range a, (true,j)∈l := by
  obtain ⟨t,l,hw,hl,hports⟩ :=
    add_ports ha hq (List.range a) (fun _ => List.mem_range.mp) (firstRows a) (first_valid a)
  obtain ⟨m,hm,hml⟩ := sort_rows q (lastRows a p) (last_valid hp) a le_rfl t (hw.valid (first_valid a))
    (by omega)
  refine ⟨l++m,hw.append hm,?_,fun j hj => List.mem_append_left _ (hports j hj)⟩
  rw [List.length_append,List.length_range] at *
  nlinarith

def stateAt (a : ℕ) (s : List ℕ) (l : List Move) (i : ℕ) : List ℕ :=
  (l.take i).foldl (advance a) s

@[simp] theorem stateAt_zero (a : ℕ) (s : List ℕ) (l : List Move) : stateAt a s l 0 = s := by
  simp [stateAt]

@[simp] theorem stateAt_cons (a : ℕ) (s : List ℕ) (m : Move) (l : List Move) (i : ℕ) :
    stateAt a s (m::l) (i+1) = stateAt a (advance a s m) l i := by
  simp [stateAt]

theorem Walk.state_specs {a : ℕ} {q s t : List ℕ} {l : List Move} (hw : Walk a q s t l)
    (hs : TableValid a s) :
    stateAt a s l l.length = t ∧
    (∀ i≤l.length, TableValid a (stateAt a s l i)) ∧
    ∀ i<l.length, Allowed a q (stateAt a s l i) (l.getD i (false,0)) ∧
      stateAt a s l (i+1) = advance a (stateAt a s l i) (l.getD i (false,0)) := by
  induction hw with
  | nil => simpa [stateAt]
  | @cons s t l m h _ ih =>
    obtain ⟨hf,hstate,hstep⟩ := ih (valid_advance hs h)
    refine ⟨by simpa using hf,?_ ,?_⟩
    · intro i hi
      cases i with
      | zero => simpa
      | succ i => simpa using hstate i (by simpa using hi)
    · intro i hi
      cases i with
      | zero => simpa
      | succ i => simpa using hstep i (by simpa using hi)

abbrev RoutingInput := ℕ × List ℕ × List ℕ

private def ready (z : RoutingInput) : Prop :=
  0 < z.1 ∧ TableValid z.1 z.2.1 ∧ TableValid z.1 z.2.2

private def validSchedule (z : RoutingInput) (l : List Move) : Prop :=
  if ready z then
    l.length ≤ 2*z.1*z.1 ∧
      stateAt z.1 (firstRows z.1) l l.length = lastRows z.1 z.2.1 ∧
      (∀ i∈List.range l.length, Allowed z.1 z.2.2
        (stateAt z.1 (firstRows z.1) l i) (l.getD i (false,0))) ∧
      ∀ j∈List.range z.1, (true,j)∈l
  else l = []

private def decodeSchedule (n : ℕ) : List Move := (Encodable.decode n).getD []

private theorem exists_scheduleCode (z : RoutingInput) : ∃ n, validSchedule z (decodeSchedule n) := by
  by_cases hz : ready z
  · obtain ⟨l,hw,hlen,hp⟩ := walk_exists hz.1 hz.2.1 hz.2.2
    have hs := hw.state_specs (first_valid z.1)
    refine ⟨Encodable.encode l,?_⟩
    simp only [decodeSchedule,Encodable.encodek,Option.getD_some,validSchedule,if_pos hz]
    exact ⟨hlen,hs.1,fun i hi => (hs.2.2 i (List.mem_range.mp hi)).1,hp⟩
  · exact ⟨Encodable.encode ([] : List Move),by simp [decodeSchedule,validSchedule,hz]⟩

def schedule (z : RoutingInput) : List Move :=
  decodeSchedule (leastWitness (fun z n => validSchedule z (decodeSchedule n)) exists_scheduleCode z)

@[fun_prop] private theorem exchange_primrec :
    Primrec (fun z : ℕ×ℕ => exchange z.1 z.2) := by unfold exchange; fun_prop

@[fun_prop] theorem firstRows_primrec : Primrec firstRows := by
  unfold firstRows tabulate
  exact mapList (by fun_prop) (by fun_prop)

@[fun_prop] theorem lastRows_primrec :
    Primrec (fun z : ℕ×List ℕ => lastRows z.1 z.2) := by
  unfold lastRows tabulate
  exact mapList (by fun_prop) (by fun_prop)

@[fun_prop] private theorem advance_primrec :
    Primrec (fun z : ℕ × List ℕ × Move => advance z.1 z.2.1 z.2.2) := by
  unfold advance tabulate
  exact iteValue (by fun_prop) (by fun_prop) (mapList (by fun_prop) (by fun_prop))

private abbrev StateArgs := ℕ×List ℕ×List Move×ℕ

@[fun_prop] theorem stateAt_primrec :
    Primrec (fun z : StateArgs => stateAt z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold stateAt
  exact Primrec.list_foldl
    (Primrec.list_take.comp (by fun_prop) (by fun_prop)) (by fun_prop)
    (h := fun (z : StateArgs) f => advance z.1 f.1 f.2)
    ((advance_primrec.comp
      (show Primrec (fun z : (ℕ×List ℕ×List Move×ℕ)×(List ℕ×Move) =>
        (z.1.1,z.2.1,z.2.2)) by fun_prop)).to₂)

private abbrev AllowedArgs := (ℕ×List ℕ×List ℕ)×Move

@[fun_prop] private theorem allowed_primrec :
    PrimrecPred (fun z : AllowedArgs => Allowed z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  have h₁ : PrimrecPred (fun z : AllowedArgs => z.2.1 = true) := by fun_prop
  have h₂ : PrimrecPred (fun z : AllowedArgs => z.2.2 < z.1.1 ∧
      z.1.2.2.getD (z.1.1-1) 0 = z.1.2.1.getD z.2.2 0) := by fun_prop
  have h₃ : PrimrecPred (fun z : AllowedArgs => z.2.2+1 < z.1.1) := by fun_prop
  apply ((h₁.and h₂).or (h₁.not.and h₃)).of_eq
  intro z
  by_cases hz : z.2.1 = true <;> simp [Allowed,hz]

@[fun_prop] private theorem validSchedule_primrec :
    PrimrecPred (fun z : RoutingInput×List Move => validSchedule z.1 z.2) := by
  have h₁ : PrimrecPred (fun z : RoutingInput×List Move => ready z.1) := by
    unfold ready
    exact (show PrimrecPred (fun z : RoutingInput×List Move => 0 < z.1.1) by fun_prop).and
      ((FourLayer.tableValid_primrec.comp
          (show Primrec (fun z : RoutingInput×List Move => (z.1.1,z.1.2.1)) by fun_prop)).and
        (FourLayer.tableValid_primrec.comp
          (show Primrec (fun z : RoutingInput×List Move => (z.1.1,z.1.2.2)) by fun_prop)))
  have ha : PrimrecPred (fun z : (RoutingInput×List Move)×ℕ =>
      Allowed z.1.1.1 z.1.1.2.2 (stateAt z.1.1.1 (firstRows z.1.1.1) z.1.2 z.2)
        (z.1.2.getD z.2 (false,0))) :=
    allowed_primrec.comp (show Primrec (fun z : (RoutingInput×List Move)×ℕ =>
      ((z.1.1.1,z.1.1.2.2,stateAt z.1.1.1 (firstRows z.1.1.1) z.1.2 z.2),
        z.1.2.getD z.2 (false,0))) by fun_prop)
  have h₂ : PrimrecPred (fun z : RoutingInput×List Move =>
      z.2.length ≤ 2*z.1.1*z.1.1 ∧
      stateAt z.1.1 (firstRows z.1.1) z.2 z.2.length = lastRows z.1.1 z.1.2.1 ∧
      (∀ i∈List.range z.2.length, Allowed z.1.1 z.1.2.2
        (stateAt z.1.1 (firstRows z.1.1) z.2 i) (z.2.getD i (false,0))) ∧
      ∀ j∈List.range z.1.1, (true,j)∈z.2) := by fun_prop
  have h₃ : PrimrecPred (fun z : RoutingInput×List Move => z.2 = []) := by fun_prop
  apply ((h₁.and h₂).or (h₁.not.and h₃)).of_eq
  intro z
  by_cases hz : ready z.1 <;> simp [validSchedule,hz]

theorem schedule_computable : Computable schedule := by
  have hd : Primrec decodeSchedule := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  exact hd.to_comp.comp (leastWitness_computable _
    (validSchedule_primrec.comp (Primrec.fst.pair (hd.comp Primrec.snd))).computablePred _)

theorem schedule_specs {a : ℕ} (ha : 0<a) {p q : List ℕ}
    (hp : TableValid a p) (hq : TableValid a q) :
    let l := schedule (a,p,q)
    l.length ≤ 2*a*a ∧
    stateAt a (firstRows a) l l.length = lastRows a p ∧
    (∀ i≤l.length, TableValid a (stateAt a (firstRows a) l i)) ∧
    (∀ i<l.length, Allowed a q (stateAt a (firstRows a) l i) (l.getD i (false,0)) ∧
      stateAt a (firstRows a) l (i+1) =
        advance a (stateAt a (firstRows a) l i) (l.getD i (false,0))) ∧
    ∀ j<a, ∃ i<l.length, l.getD i (false,0) = (true,j) := by
  let l := schedule (a,p,q)
  have h : validSchedule (a,p,q) l := by
    unfold l schedule leastWitness
    exact @Nat.find_spec _ (Classical.decPred _) (exists_scheduleCode (a,p,q))
  have hs : ready (a,p,q) := ⟨ha,hp,hq⟩
  obtain ⟨hlen,hfinal,hm,hports⟩ :
      l.length ≤ 2*a*a ∧ stateAt a (firstRows a) l l.length = lastRows a p ∧
      (∀ i∈List.range l.length, Allowed a q (stateAt a (firstRows a) l i) (l.getD i (false,0))) ∧
      ∀ j∈List.range a, (true,j)∈l := by simpa only [validSchedule,if_pos hs] using h
  have hstep (i : ℕ) (hi : i<l.length) :
      stateAt a (firstRows a) l (i+1) =
        advance a (stateAt a (firstRows a) l i) (l.getD i (false,0)) := by
    unfold stateAt
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.getD_eq_getElem _ _ hi]
  refine ⟨hlen,hfinal,?_,fun i hi => ⟨hm i (List.mem_range.mpr hi),hstep i hi⟩,?_⟩
  · intro i hi
    change i ≤ l.length at hi
    change TableValid a (stateAt a (firstRows a) l i)
    induction i with
    | zero => simpa using first_valid a
    | succ i ih =>
      rw [hstep i (by omega)]
      exact valid_advance (ih (by omega)) (hm i (List.mem_range.mpr (by omega)))
  · intro j hj
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hports j (List.mem_range.mpr hj))
    exact ⟨i,hi,(List.getD_eq_getElem _ _ hi).trans he⟩

end
end TranslationTiling.Rails.Thin
