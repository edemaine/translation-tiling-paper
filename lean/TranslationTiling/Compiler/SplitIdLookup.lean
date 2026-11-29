import TranslationTiling.Compiler.PeriodicWangLayout
import TranslationTiling.FiniteCompiler.Effective.BitCode
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fin.VecNotation

namespace TranslationTiling.Compiler.SplitIdLookup

open LeanWang PeriodicWangLayout

/-- One lookup role reads the two halves on its horizontal edges and emits
one bit of the selected tile's color on its north edge. -/
def lookup (T : TileSet) (q : ℕ) (color : WangTile → ℕ) (bit : ℕ) : TileSet :=
  (List.finRange T.length).map fun i =>
    ⟨(color T[i]).testBit bit |>.toNat,0,i.val % q,i.val / q⟩

theorem mem_lookup {T : TileSet} {q : ℕ} {color : WangTile → ℕ} {bit : ℕ} {s : WangTile} :
    s ∈ lookup T q color bit ↔
      ∃ i : Fin T.length,
        s.w = i.val / q ∧ s.e = i.val % q ∧
        s.n = ((color T[i]).testBit bit).toNat ∧ s.s = 0 := by
  simp only [lookup,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl,rfl,rfl,rfl⟩
  · rintro ⟨i,hw,he,hn,hs⟩
    refine ⟨i,?_⟩
    cases s
    simp_all

theorem lookup_length (T : TileSet) (q : ℕ) (color : WangTile → ℕ) (bit : ℕ) :
    (lookup T q color bit).length = T.length := by simp [lookup]

/-- A converter row transmits one half of the ID along its horizontal
edges and checks one bit from the south at each position. -/
def converter (q bit : ℕ) (westBlank eastBlank : Bool) : TileSet :=
  (List.range q).map fun u =>
    ⟨0,(u.testBit bit).toNat,if eastBlank then 0 else u,if westBlank then 0 else u⟩

theorem converter_alphabet_le (q bit : ℕ) (westBlank eastBlank outgoing : Bool) :
    (alphabet outgoing (converter q bit westBlank eastBlank)).card ≤ q := by
  calc
    _ ≤ ((converter q bit westBlank eastBlank).map (colorPair outgoing)).length :=
      List.toFinset_card_le _
    _ = q := by simp [converter]

theorem lookup_alphabet_le (T : TileSet) (q : ℕ) (hq : 0 < q)
    (hT : T.length ≤ q*q) (color : WangTile → ℕ) (bit : ℕ) (outgoing : Bool) :
    (alphabet outgoing (lookup T q color bit)).card ≤ 2*q := by
  let A := (Finset.range q) ×ˢ (Finset.range 2)
  have hsub : alphabet outgoing (lookup T q color bit) ⊆ A := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    obtain ⟨i,hw,he,hn,hs⟩ := mem_lookup.mp ht
    have hd : i.val / q < q := (Nat.div_lt_iff_lt_mul hq).mpr (i.isLt.trans_le hT)
    cases outgoing
    · simpa [A,colorPair,hw,hs] using hd
    · have hb : ((color T[i]).testBit bit).toNat < 2 := by
        cases (color T[i]).testBit bit <;> decide
      simpa [A,colorPair,he,hn,Nat.mod_lt _ hq] using hb
  exact (Finset.card_le_card hsub).trans (by simp [A,Nat.mul_comm])


/-- A binary wire role assigns the same bit to all of its ports of one net.
Different nets through a crossing can choose their bits independently. -/
def wires (ports : Fin 4 → Option ℕ) : TileSet :=
  let bits : List ℕ := [0,1]
  (((bits ×ˢ bits) ×ˢ (bits ×ˢ bits)).filter fun z =>
    let value : Fin 4 → ℕ := ![z.1.1,z.1.2,z.2.1,z.2.2]
    (List.finRange 4).all fun i =>
      (List.finRange 4).all fun j =>
        if ports i = none then decide (value i = 0)
        else if ports i = ports j then decide (value i = value j) else true).map fun z =>
    ⟨z.2.2,z.1.2,z.2.1,z.1.1⟩


def edgeValue (t : WangTile) : Fin 4 → ℕ := ![t.w,t.s,t.e,t.n]

theorem mem_wires (ports : Fin 4 → Option ℕ) (t : WangTile) :
    t ∈ wires ports ↔
      (∀ i, edgeValue t i < 2) ∧
      ∀ i j, if ports i = none then edgeValue t i = 0
        else if ports i = ports j then edgeValue t i = edgeValue t j else True := by
  have bit_mem (a : ℕ) : a ∈ ([0,1] : List ℕ) ↔ a < 2 := by
    simp
    omega
  unfold wires
  simp only [List.mem_map,List.mem_filter,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · rintro ⟨⟨⟨w,s⟩,⟨e,n⟩⟩,⟨hb,hr⟩,rfl⟩
    refine ⟨?_,?_⟩
    · simp only [List.mem_product,bit_mem] at hb
      intro i
      fin_cases i <;> simp [edgeValue] <;> omega
    · intro i j
      have hr' := hr i j
      dsimp [edgeValue]
      split_ifs at hr' ⊢ <;> simp_all
  · rintro ⟨hb,hr⟩
    refine ⟨((t.w,t.s),(t.e,t.n)),⟨?_,?_⟩,by cases t; rfl⟩
    · simp only [List.mem_product,bit_mem]
      exact ⟨⟨hb 0,hb 1⟩,⟨hb 2,hb 3⟩⟩
    · intro i j
      have hr' := hr i j
      dsimp [edgeValue] at hr'
      split_ifs at hr' ⊢ <;> simp_all

theorem wires_alphabet_le (ports : Fin 4 → Option ℕ) (outgoing : Bool) :
    (alphabet outgoing (wires ports)).card ≤ 4 := by
  let A := (Finset.range 2) ×ˢ (Finset.range 2)
  have hsub : alphabet outgoing (wires ports) ⊆ A := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    have hb := (mem_wires ports t).mp ht
    cases outgoing
    · simpa [A,colorPair,edgeValue] using And.intro (hb.1 0) (hb.1 1)
    · simpa [A,colorPair,edgeValue] using And.intro (hb.1 2) (hb.1 3)
  exact (Finset.card_le_card hsub).trans (by simp [A])

section
open Compiler.Effective FiniteCompiler.Effective
attribute [local irreducible] Primrec PrimrecPred

private theorem bit_primrec : Primrec (fun z : ℕ × ℕ => (z.1.testBit z.2).toNat) :=
  (Primrec.dom_bool Bool.toNat).comp testBit_primrec

@[fun_prop] theorem edgeValue_primrec : Primrec (fun z : WangTile × Fin 4 => edgeValue z.1 z.2) := by
  change Primrec₂ edgeValue
  apply Primrec₂.swap
  apply Primrec.fin_curry₁.mpr
  intro i
  fin_cases i <;> simp [edgeValue] <;> fun_prop

theorem lookup_primrec {α : Type*} [Primcodable α]
    {t : α → TileSet} {q bit : α → ℕ} {color : α → WangTile → ℕ}
    (ht : Primrec t) (hq : Primrec q) (hb : Primrec bit)
    (hc : Primrec (fun z : α × WangTile => color z.1 z.2)) :
    Primrec (fun a => lookup (t a) (q a) (color a) (bit a)) := by
  let defaultTile : WangTile := ⟨0,0,0,0⟩
  have hget : Primrec (fun z : α × ℕ => (t z.1).getD z.2 defaultTile) :=
    (Primrec.list_getD defaultTile).comp (ht.comp Primrec.fst) Primrec.snd
  have hcolor := hc.comp (Primrec.fst.pair hget)
  have hbit := bit_primrec.comp (hcolor.pair (hb.comp Primrec.fst))
  have hpair : Primrec (fun z : α × ℕ =>
      ((color z.1 ((t z.1).getD z.2 defaultTile)).testBit (bit z.1) |>.toNat,
        (0:ℕ),z.2%q z.1,z.2/q z.1)) :=
    hbit.pair ((Primrec.const 0).pair
      ((Primrec.nat_mod.comp Primrec.snd (hq.comp Primrec.fst)).pair
        (Primrec.nat_div.comp Primrec.snd (hq.comp Primrec.fst))))
  apply (mapList (g:=fun a i => WangTile.ofTuple
      (((color a ((t a).getD i defaultTile)).testBit (bit a)).toNat,0,i%q a,i/q a))
    (Primrec.list_range.comp (Primrec.list_length.comp ht))
    (WangTile.ofTuple_primrec.comp hpair)).of_eq
  intro a
  unfold lookup
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hlt : i<(t a).length := by simpa using hi
    simp [WangTile.ofTuple,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]

theorem converter_primrec :
    Primrec (fun z : ℕ × ℕ × Bool × Bool => converter z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold converter
  refine mapList (by fun_prop) ?_
  have hbit := bit_primrec.comp (show Primrec (fun z : (ℕ × ℕ × Bool × Bool) × ℕ =>
    (z.2,z.1.2.1)) by fun_prop)
  have h : Primrec (fun z : (ℕ × ℕ × Bool × Bool) × ℕ =>
    ((0:ℕ),(z.2.testBit z.1.2.1).toNat,if z.1.2.2.2 then 0 else z.2,
      if z.1.2.2.1 then 0 else z.2)) := by fun_prop
  exact (WangTile.ofTuple_primrec.comp h).of_eq (by intro z; rfl)

private abbrev Nets := Fin 4 → Option ℕ
private abbrev Bits := (ℕ × ℕ) × (ℕ × ℕ)

theorem wires_primrec : Primrec wires := by
  let bitList : List ℕ := [0,1]
  let candidates : List Bits := (bitList ×ˢ bitList) ×ˢ (bitList ×ˢ bitList)
  let value (z : Bits) (i : Fin 4) : ℕ := ![z.1.1,z.1.2,z.2.1,z.2.2] i
  let valid (p : Nets) (z : Bits) (i j : Fin 4) : Bool :=
    if p i = none then decide (value z i=0)
    else if p i = p j then decide (value z i=value z j) else true
  have hvalue : Primrec (fun z : Bits × Fin 4 => value z.1 z.2) := by
    change Primrec₂ value
    apply Primrec₂.swap
    apply Primrec.fin_curry₁.mpr
    intro i
    fin_cases i <;> simp [value] <;> fun_prop
  have hvalid : Primrec (fun z : ((Nets × Bits) × Fin 4) × Fin 4 =>
      valid z.1.1.1 z.1.1.2 z.1.2 z.2) := by
    unfold valid
    have hp₁ := Primrec.fin_app.comp
      (show Primrec (fun z : ((Nets × Bits) × Fin 4) × Fin 4 => z.1.1.1) by fun_prop)
      (show Primrec (fun z : ((Nets × Bits) × Fin 4) × Fin 4 => z.1.2) by fun_prop)
    have hp₂ := Primrec.fin_app.comp
      (show Primrec (fun z : ((Nets × Bits) × Fin 4) × Fin 4 => z.1.1.1) by fun_prop)
      Primrec.snd
    have hv₁ := hvalue.comp (show Primrec (fun z : ((Nets × Bits) × Fin 4) × Fin 4 =>
      (z.1.1.2,z.1.2)) by fun_prop)
    have hv₂ := hvalue.comp (show Primrec (fun z : ((Nets × Bits) × Fin 4) × Fin 4 =>
      (z.1.1.2,z.2)) by fun_prop)
    fun_prop
  have hp : PrimrecPred (fun z : Nets × Bits => ∀ i j, valid z.1 z.2 i j=true) :=
    allFin (allFin (equalValues hvalid (Primrec.const true)))
  have hc : Primrec (fun p : Nets => candidates.filter fun z => decide (∀ i j, valid p z i j=true)) :=
    filterList (p:=fun p z => ∀ i j, valid p z i j=true) (Primrec.const candidates) hp
  apply (mapList (g:=fun _ (z : Bits) => WangTile.ofTuple (z.2.2,z.1.2,z.2.1,z.1.1))
    hc (WangTile.ofTuple_primrec.comp
    (show Primrec (fun z : Nets × Bits => (z.2.2.2,z.2.1.2,z.2.2.1,z.2.1.1)) by fun_prop))).of_eq
  intro p
  have hf (z : Bits) : decide (∀ i j, valid p z i j=true) =
      (List.finRange 4).all (fun i => (List.finRange 4).all (valid p z i)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies]
  simp only [hf]
  rfl

end

end TranslationTiling.Compiler.SplitIdLookup
