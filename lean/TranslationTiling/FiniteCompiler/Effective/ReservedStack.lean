import TranslationTiling.FiniteCompiler.Effective.FreshStack
import TranslationTiling.Proofs.GridDifferenceBound

namespace TranslationTiling.FiniteCompiler.Effective
open Compiler Compiler.Effective
open scoped Classical
noncomputable section

def reservedThreshold (X P : ℕ) : ℕ := 20*X^2*Stacking.differenceLog X+P+3

def reservedCap (X P : ℕ) : ℕ := 2*reservedThreshold X P

def reservedPrimeThreshold (X P : ℕ) : ℕ :=
  (if 2313≤X then 10 else 20)*X^2*Stacking.differenceLog X+P+3

theorem reservedPrimeThreshold_le (X P : ℕ) :
    reservedPrimeThreshold X P ≤ reservedThreshold X P := by
  unfold reservedPrimeThreshold reservedThreshold
  split <;> gcongr <;> decide

/-- Grid primes for the short certified stack sizes. -/
def stackGridPrime (q : ℕ) : ℕ :=
  if q=54503563 then 2333 else
  if q=108939599 then 3299 else
  if q=958950149 then 9791 else
  if q=30413680819 then 55147 else
  if q=2259372779773 then 475327 else 2879

@[fun_prop] private theorem stackGridPrime_primrec : Primrec stackGridPrime := by
  unfold stackGridPrime
  fun_prop

private theorem stackGridPrime_spec (q : ℕ) : 3≤stackGridPrime q ∧ (stackGridPrime q).Prime := by
  unfold stackGridPrime
  split
  · exact ⟨by decide,Nat.prime_def_minFac.mpr (by decide +kernel)⟩
  split
  · exact ⟨by decide,Nat.prime_def_minFac.mpr (by decide +kernel)⟩
  split
  · exact ⟨by decide,Nat.prime_def_minFac.mpr (by decide +kernel)⟩
  split
  · exact ⟨by decide,Nat.prime_def_minFac.mpr (by decide +kernel)⟩
  split <;> exact ⟨by decide,Nat.prime_def_minFac.mpr (by decide +kernel)⟩

private def GridStackSize (X q : ℕ) : Prop :=
  X≤stackGridPrime q ∧ 3≤q ∧ Stacking.GridFits (stackGridPrime q) q

private def stackPrimeSize (four : Bool) (X P q : ℕ) : Prop :=
  reservedPrimeThreshold X P < q ∨
    (P < q ∧ (Stacking.PathPrimeSize X q ∨ four = true ∧ GridStackSize X q))

private theorem exists_stackPrime (four : Bool) (z : ℕ × ℕ) :
    ∃ q, q.Prime ∧ stackPrimeSize four z.1 z.2 q := by
  obtain ⟨q,hq,hlo,_⟩ := Nat.bertrand (reservedPrimeThreshold z.1 z.2)
    (by unfold reservedPrimeThreshold; omega)
  exact ⟨q,hq,Or.inl hlo⟩

def reservedPrimeCapWith (four : Bool) (X P : ℕ) : ℕ :=
  leastWitness (fun z q => q.Prime ∧ stackPrimeSize four z.1 z.2 q) (exists_stackPrime four) (X,P)

abbrev reservedPrimeCap := reservedPrimeCapWith false

private theorem reservedPrimeCap_min {four : Bool} {X P q : ℕ}
    (hq : q.Prime) (h : stackPrimeSize four X P q) : reservedPrimeCapWith four X P ≤ q := by
  unfold reservedPrimeCapWith leastWitness
  exact @Nat.find_min' (fun q => q.Prime ∧ stackPrimeSize four X P q)
    (Classical.decPred _) (exists_stackPrime four (X,P)) q ⟨hq,h⟩

theorem reservedPrimeCap_le_of_prime {X P q : ℕ}
    (hq : q.Prime) (h : reservedPrimeThreshold X P < q) : reservedPrimeCap X P ≤ q :=
  reservedPrimeCap_min hq (Or.inl h)

theorem reservedPrimeCap_le_of_pathPrime {X P q : ℕ} (hq : q.Prime) (hP : P < q)
    (hsize : Stacking.PathPrimeSize X q) : reservedPrimeCap X P ≤ q :=
  reservedPrimeCap_min hq (Or.inr ⟨hP,Or.inl hsize⟩)

theorem reservedPrimeCap_four_grid {X P q : ℕ} (hq : q.Prime) (hP : P<q)
    (hX : X≤stackGridPrime q) (h3 : 3≤q) (hfit : Stacking.GridFits (stackGridPrime q) q) :
    reservedPrimeCapWith true X P ≤ q :=
  reservedPrimeCap_min hq (Or.inr ⟨hP,Or.inr ⟨rfl,hX,h3,hfit⟩⟩)

theorem reservedPrimeCap_four_small {X P : ℕ} (hX : X≤2879) (hP : P<82920961) :
    reservedPrimeCapWith true X P ≤ 82920961 := by
  have hq : Nat.Prime 82920961 := by rw [Nat.prime_def_minFac]; decide +kernel
  have hf : Stacking.GridFits 2879 82920961 := by
    unfold Stacking.GridFits Stacking.reserveCount Stacking.gridWidth
    decide
  exact reservedPrimeCap_four_grid hq hP hX (by decide) hf

private theorem reservedPrimeCapWith_le_twice_threshold (four : Bool) (X P : ℕ) :
    reservedPrimeCapWith four X P ≤ 2*reservedPrimeThreshold X P := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.bertrand (reservedPrimeThreshold X P)
    (by unfold reservedPrimeThreshold; omega)
  exact (reservedPrimeCap_min hq (Or.inl hlo)).trans hhi

theorem reservedPrimeCap_le_twice_threshold (X P : ℕ) :
    reservedPrimeCap X P ≤ 2*reservedPrimeThreshold X P :=
  reservedPrimeCapWith_le_twice_threshold false X P

theorem reservedPrimeCap_le_reservedCap (X P : ℕ) : reservedPrimeCap X P ≤ reservedCap X P :=
  (reservedPrimeCap_le_twice_threshold X P).trans (Nat.mul_le_mul_left 2 (reservedPrimeThreshold_le X P))

private theorem reservedPrimeCap_size (four : Bool) (X P : ℕ) :
    (reservedPrimeCapWith four X P).Prime ∧ stackPrimeSize four X P (reservedPrimeCapWith four X P) := by
  unfold reservedPrimeCapWith leastWitness
  exact @Nat.find_spec (fun q => q.Prime ∧ stackPrimeSize four X P q)
    (Classical.decPred _) (exists_stackPrime four (X,P))

theorem reservedPrimeCap_prime (X P : ℕ) : (reservedPrimeCap X P).Prime :=
  (reservedPrimeCap_size false X P).1

theorem reservedPrimeCap_four_le (X P : ℕ) :
    reservedPrimeCapWith true X P ≤ reservedPrimeCap X P := by
  obtain ⟨hp,hs⟩ := reservedPrimeCap_size false X P
  apply reservedPrimeCap_min hp
  rcases hs with h|⟨h,k|⟨hfalse,_⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,Or.inl k⟩
  · contradiction

abbrev ReserveData := FreshPartitionData × ℕ × ℕ

def ReserveReady (d : ReserveData) : Prop :=
  FreshReady d.1 ∧ d.2.1<d.1.1+1 ∧ 5≤Stacking.differenceLog d.1.2.2.2 ∧
    d.1.2.2.1+3≤2*d.1.2.2.2^2

def reserveStride (four : Bool) : ℕ := if four then 4 else 3

def ReservesWith (four : Bool) (c : PartitionCertificate) (i R : ℕ) : Prop :=
  let t := reserveStride four
  ∀ j ∈ List.range ((c.1+t-1)/t), c.2.getD ((R*(t*j))%c.1) 0=i

abbrev Reserves := ReservesWith false

private def ReserveReadyAt (four : Bool) (d : ReserveData) (q : ℕ) : Prop :=
  ReserveReady d ∧ q.Prime ∧ stackPrimeSize four d.1.2.2.2 d.1.2.2.1 q ∧
    q ≤ 2*reservedPrimeThreshold d.1.2.2.2 d.1.2.2.1

private def ReservedValid (four : Bool) (d : ReserveData × ℕ) (c : PartitionCertificate) : Prop :=
  if ReserveReadyAt four d.1 d.2 then PartitionValid d.1.1.1 d.1.1.2.2.1 c ∧
    c.1 = d.2 ∧ ReservesWith four c d.1.2.1 d.1.2.2
  else c=(0,[])

@[fun_prop] theorem reserveReady_primrec : PrimrecPred ReserveReady := by
  unfold ReserveReady Stacking.differenceLog
  have h := freshReady_primrec.comp (Primrec.fst : Primrec (Prod.fst : ReserveData → FreshPartitionData))
  have hl := natLog_primrec 2 (by decide)
  fun_prop

@[fun_prop] theorem reservesWith_primrec (four : Bool) :
    PrimrecPred (fun z : PartitionCertificate × ℕ × ℕ => ReservesWith four z.1 z.2.1 z.2.2) := by
  unfold ReservesWith
  fun_prop

theorem reserves_primrec :
    PrimrecPred (fun z : PartitionCertificate × ℕ × ℕ => Reserves z.1 z.2.1 z.2.2) :=
  reservesWith_primrec false

@[fun_prop] private theorem reservedPrimeThreshold_primrec :
    Primrec (fun d : ℕ × ℕ => reservedPrimeThreshold d.1 d.2) := by
  unfold reservedPrimeThreshold Stacking.differenceLog
  have hl := natLog_primrec 2 (by decide)
  fun_prop

private theorem stackPrimeSize_primrec (four : Bool) :
    PrimrecPred (fun z : (ℕ × ℕ) × ℕ => stackPrimeSize four z.1.1 z.1.2 z.2) := by
  unfold stackPrimeSize Stacking.PathPrimeSize Stacking.pathLabelBits GridStackSize
    Stacking.GridFits Stacking.gridWidth Stacking.reserveCount
  have hl := natLog_primrec 2 (by decide)
  have hc : PrimrecPred (fun _ : (ℕ × ℕ) × ℕ => four=true) := by
    exact ⟨fun _ => inferInstance,Primrec.const (decide (four=true))⟩
  exact (Primrec.nat_lt.comp (reservedPrimeThreshold_primrec.comp Primrec.fst) Primrec.snd).or
    ((Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).and (by fun_prop))

private theorem reservedPrimeCap_computable (four : Bool) :
    Computable (fun z : ℕ × ℕ => reservedPrimeCapWith four z.1 z.2) :=
  leastWitness_computable _ ((nat_prime_primrec.comp Primrec.snd).and
    (stackPrimeSize_primrec four)).computablePred _

private theorem reserveReadyAt_primrec (four : Bool) :
    PrimrecPred (fun z : ReserveData × ℕ => ReserveReadyAt four z.1 z.2) := by
  have hr := reserveReady_primrec.comp (Primrec.fst : Primrec (Prod.fst : ReserveData × ℕ → ReserveData))
  have hp := nat_prime_primrec.comp (Primrec.snd : Primrec (Prod.snd : ReserveData × ℕ → ℕ))
  have hM : Primrec (fun d : ReserveData × ℕ => reservedPrimeThreshold d.1.1.2.2.2 d.1.1.2.2.1) := by
    exact reservedPrimeThreshold_primrec.comp (show Primrec (fun d : ReserveData × ℕ => (d.1.1.2.2.2,d.1.1.2.2.1)) by fun_prop)
  unfold ReserveReadyAt
  have hh := (stackPrimeSize_primrec four).comp (show Primrec (fun d : ReserveData × ℕ =>
    ((d.1.1.2.2.2,d.1.1.2.2.1),d.2)) by fun_prop)
  exact hr.and (hp.and (hh.and
    (Primrec.nat_le.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hM))))

private theorem reservedValid_primrec (four : Bool) :
    PrimrecPred (fun z : (ReserveData × ℕ) × PartitionCertificate => ReservedValid four z.1 z.2) := by
  have hr := (reserveReadyAt_primrec four).comp
    (Primrec.fst : Primrec (Prod.fst : (ReserveData × ℕ) × PartitionCertificate → ReserveData × ℕ))
  have hp := partitionValid_primrec.comp (show
    Primrec (fun z : (ReserveData × ℕ) × PartitionCertificate => ((z.1.1.1.1,z.1.1.1.2.2.1),z.2))
    by fun_prop)
  have hb : PrimrecPred (fun z : (ReserveData × ℕ) × PartitionCertificate => z.2.1=z.1.2) := by
    fun_prop
  have hs := (reservesWith_primrec four).comp (show Primrec (fun z : (ReserveData × ℕ) × PartitionCertificate =>
    (z.2,z.1.1.2.1,z.1.1.2.2)) by fun_prop)
  have hd : PrimrecPred (fun z : (ReserveData × ℕ) × PartitionCertificate => z.2=(0,[])) := by fun_prop
  apply ((hr.and (hp.and (hb.and hs))).or (hr.not.and hd)).of_eq
  intro z
  unfold ReservedValid
  by_cases h : ReserveReadyAt four z.1.1 z.1.2 <;> simp [h]

private theorem exists_reserved_partition_at (four : Bool) (s P X i R q : ℕ) (hs : s+1≤X) (hi : i<s+1)
    (hL : 5≤Stacking.differenceLog X) (hP : P+3≤2*X^2)
    (hq : q.Prime) (hsize : stackPrimeSize four X P q) (hhi : q ≤ 2*reservedPrimeThreshold X P) :
    ∃ c : PartitionCertificate, PartitionValid s P c ∧ c.1=q ∧ ReservesWith four c i R := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hlarge : P<q := by
    rcases hsize with h|⟨h,_⟩
    · unfold reservedPrimeThreshold at h; omega
    · exact h
  let t := reserveStride four
  let f (j : ℕ) : ZMod q := (R*(t*j):ℕ)
  let D := (Finset.range ((q+t-1)/t)).image f
  have hcq : (q+t-1)/t≤(q+2)/3 := by cases four <;> simp [t,reserveStride] <;> omega
  have hD : D.card≤(q+2)/3 := (Finset.card_image_le.trans (by simp)).trans hcq
  have hpart : ∃ E : Fin (s+1) → Finset (ZMod q),
      Stacking.IsColorPartition E ∧ Stacking.HasFullDifferences E ∧ D⊆E ⟨i,hi⟩ := by
    rcases hsize with hlo|⟨_,hpath|⟨hf,hX,hq',hfit⟩⟩
    rotate_right 2
    · exact Stacking.partition_reserved_paths (s+1) X q (by omega) hs hq hpath D hD ⟨i,hi⟩
    · subst four
      obtain ⟨hp₀,hp⟩ := stackGridPrime_spec q
      let step := ((4*R:ℕ):ZMod q)

      let nzStep := if step=0 then (1:ZMod q) else step
      letI : Fact q.Prime := ⟨hq⟩
      have hnz : nzStep ≠ 0 := by unfold nzStep; split <;> simp_all
      obtain ⟨E,he,hd,hr⟩ := Stacking.partition_reserved_grid (s+1) (stackGridPrime q) q (hs.trans hX)
        hp₀ hq' hp hq hfit nzStep hnz ⟨i,hi⟩
      refine ⟨E,he,hd,?_⟩
      intro z hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      have hJ : j<Stacking.reserveCount q := by
        have hh := Finset.mem_range.mp hj
        simp [t,reserveStride,Stacking.reserveCount] at *; omega
      have hEq : f j = step*(j:ZMod q) := by
        simp [f,t,reserveStride,step,Nat.cast_mul]; ring
      rw [hEq]
      by_cases hz : step=0
      · have h0 : 0<Stacking.reserveCount q := by unfold Stacking.reserveCount; omega
        simpa [hz] using hr 0 h0
      · simpa [nzStep,hz] using hr j hJ
    by_cases hX : 2313≤X
    · simp only [reservedPrimeThreshold,if_pos hX] at hlo hhi
      exact Stacking.partition_reserved_blocks (s+1) X P q (by omega) hs hX hP hq hlo hhi D hD ⟨i,hi⟩
    · simp only [reservedPrimeThreshold,if_neg hX] at hlo hhi
      exact Stacking.partition_reserved (s+1) X P q (by omega) hs hP hL hq hlo hhi D hD ⟨i,hi⟩
  obtain ⟨E,hE,hfull,hreserve⟩ := hpart
  obtain ⟨cs,hcs,hmem⟩ := partition_certificate_of_membership s P q hq hlarge E hE hfull
  refine ⟨(q,cs),hcs,rfl,?_⟩
  intro j hj
  have hm := hreserve (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (List.mem_range.mp hj),rfl⟩)
  simpa only [f,ZMod.val_natCast] using hmem (f j) ⟨i,hi⟩ hm

theorem exists_reserved_partition (s P X i R : ℕ) (hs : s+1≤X) (hi : i<s+1)
    (hL : 5≤Stacking.differenceLog X) (hP : P+3≤2*X^2) :
    ∃ c : PartitionCertificate, PartitionValid s P c ∧ c.1≤reservedCap X P ∧ Reserves c i R := by
  obtain ⟨c,hc,hq,hres⟩ := exists_reserved_partition_at false s P X i R (reservedPrimeCap X P)
    hs hi hL hP (reservedPrimeCap_prime X P) (reservedPrimeCap_size false X P).2
    (reservedPrimeCap_le_twice_threshold X P)
  exact ⟨c,hc,hq.le.trans (reservedPrimeCap_le_reservedCap X P),hres⟩

private theorem exists_reservedPartitionCode (four : Bool) (d : ReserveData × ℕ) :
    ∃ n, ReservedValid four d (decodePartitionCertificate n) := by
  by_cases h : ReserveReadyAt four d.1 d.2
  · obtain ⟨hr,hq,hlo,hhi⟩ := h
    obtain ⟨c,hc⟩ := exists_reserved_partition_at four d.1.1.1 d.1.1.2.2.1 d.1.1.2.2.2
      d.1.2.1 d.1.2.2 d.2 hr.1.2.1 hr.2.1 hr.2.2.1 hr.2.2.2 hq hlo hhi
    refine ⟨Encodable.encode c,?_⟩
    simpa only [ReservedValid,if_pos (show ReserveReadyAt four d.1 d.2 from ⟨hr,hq,hlo,hhi⟩),
      decodePartitionCertificate,Encodable.encodek,Option.getD_some] using hc
  · exact ⟨Encodable.encode (0,([]:List ℕ)),by simp [ReservedValid,h,decodePartitionCertificate]⟩

private def reserveWithPrime (four : Bool) (d : ReserveData) : ReserveData × ℕ :=
  (d,reservedPrimeCapWith four d.1.2.2.2 d.1.2.2.1)

def reservedPartitionWith (four : Bool) (d : ReserveData) : PartitionCertificate :=
  decodePartitionCertificate (leastWitness (fun d n => ReservedValid four d (decodePartitionCertificate n))
    (exists_reservedPartitionCode four) (reserveWithPrime four d))

abbrev reservedPartition := reservedPartitionWith false

theorem reservedPartitionWith_computable (four : Bool) : Computable (reservedPartitionWith four) := by
  let data (d : ReserveData) := (d.1.2.2.2,d.1.2.2.1)
  have hdata : Primrec data := by unfold data; fun_prop
  have hd : Computable (reserveWithPrime four) :=
    ((Computable.id : Computable (id : ReserveData → ReserveData)).pair
      ((reservedPrimeCap_computable four).comp hdata.to_comp)).of_eq (fun _ => rfl)
  let pred (d : ReserveData × ℕ) (n : ℕ) := ReservedValid four d (decodePartitionCertificate n)
  have hp : PrimrecPred (fun z : (ReserveData × ℕ) × ℕ => pred z.1 z.2) :=
    (reservedValid_primrec four).comp (Primrec.fst.pair (decodePartitionCertificate_primrec.comp Primrec.snd))
  have hcode : Computable (leastWitness pred (exists_reservedPartitionCode four)) :=
    leastWitness_computable pred hp.computablePred (exists_reservedPartitionCode four)
  have hc := Computable.comp
    (f := decodePartitionCertificate) (g := leastWitness pred (exists_reservedPartitionCode four))
    decodePartitionCertificate_primrec.to_comp hcode
  exact (Computable.comp hc hd).of_eq (fun _ => rfl)

theorem reservedPartition_computable : Computable reservedPartition :=
  reservedPartitionWith_computable false

theorem reservedPartitionWith_prime_spec (four : Bool) (d : ReserveData) (h : ReserveReady d) :
    PartitionValid d.1.1 d.1.2.2.1 (reservedPartitionWith four d) ∧
    d.1.2.1.Coprime (reservedPartitionWith four d).1 ∧
    (reservedPartitionWith four d).1≤reservedPrimeCapWith four d.1.2.2.2 d.1.2.2.1 ∧
    ReservesWith four (reservedPartitionWith four d) d.2.1 d.2.2 := by
  have hv : ReservedValid four (reserveWithPrime four d) (reservedPartitionWith four d) := by
    unfold reservedPartitionWith leastWitness
    exact @Nat.find_spec (fun n => ReservedValid four (reserveWithPrime four d) (decodePartitionCertificate n))
      (Classical.decPred _) (exists_reservedPartitionCode four (reserveWithPrime four d))
  have hr : ReserveReadyAt four (reserveWithPrime four d).1 (reserveWithPrime four d).2 :=
    ⟨h,(reservedPrimeCap_size four ..).1,(reservedPrimeCap_size four ..).2,reservedPrimeCapWith_le_twice_threshold four ..⟩
  simp only [ReservedValid] at hv
  rw [if_pos hr] at hv
  exact ⟨hv.1,coprime_of_primeBound h.1.1 h.1.2.2.2 hv.1.1 hv.1.2.1,hv.2.1.le,hv.2.2⟩

theorem reservedPartition_prime_spec (d : ReserveData) (h : ReserveReady d) :
    PartitionValid d.1.1 d.1.2.2.1 (reservedPartition d) ∧
    d.1.2.1.Coprime (reservedPartition d).1 ∧
    (reservedPartition d).1≤reservedPrimeCap d.1.2.2.2 d.1.2.2.1 ∧
    Reserves (reservedPartition d) d.2.1 d.2.2 := reservedPartitionWith_prime_spec false d h

theorem reservedPartition_spec (d : ReserveData) (h : ReserveReady d) :
    PartitionValid d.1.1 d.1.2.2.1 (reservedPartition d) ∧
    d.1.2.1.Coprime (reservedPartition d).1 ∧
    (reservedPartition d).1≤reservedCap d.1.2.2.2 d.1.2.2.1 ∧
    Reserves (reservedPartition d) d.2.1 d.2.2 := by
  obtain ⟨hv,hcop,hq,hres⟩ := reservedPartition_prime_spec d h
  exact ⟨hv,hcop,hq.trans (reservedPrimeCap_le_reservedCap ..),hres⟩

/-- Every forward interval of the given length meets the column at horizontal zero. -/
def HasForwardColumn (d : CyclicTileData) (U : ℕ) : Prop :=
  ∀ z : ℕ, ∃ v : ℕ, z≤v ∧ v≤z+U ∧
    ((0:Plane),(v:ZMod d.1))∈cyclicTileSet d.1 d.2

theorem stack_hasForwardColumnWith (four : Bool) (N P : ℕ) (Fs : List CyclicTile) (c : PartitionCertificate)
    (hc : PartitionValid (Fs.length-1) P c) (hcop : Nat.Coprime N c.1)
    (hN : 0<N) (i : Fin Fs.length) (R : ℕ) (hR : 0<R)
    (hr : ReservesWith four c i.val R)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N)∈
      cyclicTileSet N (Fs.getD i.val [])) :
    HasForwardColumn (N*c.1,stackCodes (N,c,Fs)) (reserveStride four*R) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI : NeZero c.1 := ⟨hc.1.ne_zero⟩
  intro z
  let q := c.1
  let stride := reserveStride four
  have hs : 0<stride := by cases four <;> decide
  let j := z/R+1
  let r := j%q
  let next := stride*((r+stride-1)/stride)
  have hq : 0<q := hc.1.pos
  have hrq : r<q := Nat.mod_lt _ hq
  have hn : r≤next ∧ next≤r+stride-1 := by cases four <;> simp [next,stride,reserveStride] <;> omega
  let t := if next<q then next else q
  have ht : r≤t ∧ t≤r+stride-1 := by dsimp only [t]; split <;> omega
  let k := q*(j/q)+t
  have hk : j≤k ∧ k≤j+stride-1 := by
    have hh : r+q*(j/q)=j := Nat.mod_add_div _ _
    dsimp only [k]
    omega
  have hkr : ∃ l< (q+stride-1)/stride, (k:ZMod q)=((stride*l:ℕ):ZMod q) := by
    unfold k t
    push_cast
    simp only [ZMod.natCast_self,zero_mul,zero_add]
    split
    · rename_i hh
      refine ⟨(r+stride-1)/stride,?_ ,by simp [next,Nat.cast_mul]⟩
      cases four <;> simp [next,stride,reserveStride] at hh ⊢ <;> omega
    · exact ⟨0,by cases four <;> simp [stride,reserveStride] <;> omega,by simp⟩
  refine ⟨R*k,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_left R hk.1
    have h' := Nat.mod_add_div z R
    have hz := Nat.mod_lt z hR
    dsimp only [j] at h
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  · calc
      R*k ≤ R*(j+stride-1) := Nat.mul_le_mul_left _ hk.2
      _ = R*(z/R)+stride*R := by
        have hj' : j+stride-1=z/R+stride := by
          change z/R+1+stride-1=z/R+stride
          rw [Nat.add_right_comm,Nat.add_sub_cancel]
        rw [hj',Nat.mul_add,Nat.mul_comm R stride]
      _ ≤ z+stride*R := Nat.add_le_add_right (Nat.mul_div_le z R) _
  · obtain ⟨l,hl,he⟩ := hkr
    rw [stackCodes_correct hcop c.2 Fs]
    let e := ZMod.chineseRemainder hcop
    have hval : ((R*k:ℕ):ZMod q)=((R*(stride*l):ℕ):ZMod q) := by simp only [Nat.cast_mul,he]
    refine Finset.mem_image.mpr
      ⟨(((0:Plane),((R*k:ℕ):ZMod N)),((R*k:ℕ):ZMod q)),?_,?_⟩
    · apply Stacking.mem_stack.mpr
      refine ⟨i,?_,?_⟩
      · exact_mod_cast hker k
      · simp only [stackParts,Finset.mem_filter,Finset.mem_univ,true_and,hval,ZMod.val_natCast]
        exact hr l (List.mem_range.mpr hl)
    · have h : e.symm (((R*k:ℕ):ZMod N),((R*k:ℕ):ZMod q)) =
          ((R*k:ℕ):ZMod (N*q)) := by
        apply e.symm_apply_eq.mpr
        rw [map_natCast]
        rfl
      exact Prod.ext (rfl : (0:Plane)=0) h

theorem stack_hasForwardColumn (N P : ℕ) (Fs : List CyclicTile) (c : PartitionCertificate)
    (hc : PartitionValid (Fs.length-1) P c) (hcop : Nat.Coprime N c.1)
    (hN : 0<N) (i : Fin Fs.length) (R : ℕ) (hR : 0<R)
    (hr : Reserves c i.val R)
    (hker : ∀ k : ℤ, (((0:Plane),((R:ℤ)*k:ℤ)) : Plane × ZMod N)∈
      cyclicTileSet N (Fs.getD i.val [])) :
    HasForwardColumn (N*c.1,stackCodes (N,c,Fs)) (3*R) :=
  stack_hasForwardColumnWith false N P Fs c hc hcop hN i R hR hr hker

end
end TranslationTiling.FiniteCompiler.Effective
