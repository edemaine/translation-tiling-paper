import TranslationTiling.Rails.ThinPalette

namespace TranslationTiling.Rails.Thin
open Compiler.Effective
open FourLayer (Rect gridMap)
open scoped Classical
noncomputable section

abbrev LayoutInput := Tile 3 × ℕ × List ℕ × List Move

def boxScales (z : LayoutInput) : Fin 3 → ℕ :=
  scales (width z.2.1 z.2.2.2) (depth z.1.length)

@[fun_prop] theorem boxScales_primrec : Primrec boxScales := by
  apply piValue
  intro i
  fin_cases i
  · change Primrec (fun z : LayoutInput => 2*width z.2.1 z.2.2.2)
    fun_prop
  · change Primrec (fun z : LayoutInput => 2*depth z.1.length)
    fun_prop
  · exact Primrec.const 2

@[fun_prop] private theorem block_primrec : Primrec block := by
  have hd := Rails.intDiv_primrec 2 (by decide)
  unfold block
  fun_prop

private def residues (w h : ℕ) : Tile 3 :=
  (List.range (2*w)).flatMap fun (x : ℕ) => (List.range (2*h)).flatMap fun (y : ℕ) =>
    [point x y 0,point x y 1]

@[fun_prop] private theorem residues_primrec :
    Primrec (fun z : ℕ×ℕ => residues z.1 z.2) := by
  unfold residues
  apply flatMapList (by fun_prop)
  apply flatMapList (by fun_prop)
  fun_prop

private theorem residues_mem (w h : ℕ) (r : Lattice 3) :
    r ∈ residues w h ↔ Rect (scales w h) r := by
  rw [rect_iff]
  constructor
  · simp only [residues,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
    rintro ⟨x,hx,y,hy,rfl | rfl⟩ <;> simp <;> omega
  · rintro ⟨⟨hx₀,hx₁⟩,⟨hy₀,hy₁⟩,⟨hz₀,hz₁⟩⟩
    have e : r=point (r 0).toNat (r 1).toNat (r 2) := by
      rw [coordinates_eq]
      simp [Int.toNat_of_nonneg hx₀,Int.toNat_of_nonneg hy₀]
    have hz : r 2=0 ∨ r 2=1 := by omega
    refine List.mem_flatMap.mpr ⟨(r 0).toNat,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨(r 1).toNat,List.mem_range.mpr (by omega),?_⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases hz with h|h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (h ▸ e)

private theorem residues_length (w h : ℕ) : (residues w h).length=8*w*h := by
  simp only [residues,List.length_flatMap,List.length_cons,List.length_nil,
    List.map_const',List.sum_replicate,List.length_range]
  ring

def shapePoint (z : LayoutInput) (r : Lattice 3) : Lattice 3 :=
  modified (width z.2.1 z.2.2.2) (depth z.1.length) (slotCode z.1)
    (color z.1.length z.2.1 z.2.2.1 z.2.2.2) r

@[fun_prop] private theorem shapePoint_primrec :
    Primrec (fun z : LayoutInput × Lattice 3 => shapePoint z.1 z.2) := by
  have hd (i : Fin 3) : Primrec (fun z : LayoutInput × Lattice 3 =>
      dent (width z.1.2.1 z.1.2.2.2) (depth z.1.1.length) i) := by
    fin_cases i
    · change Primrec (fun z : LayoutInput × Lattice 3 =>
        point (2*(width z.1.2.1 z.1.2.2.2:ℤ)-2) 1 0)
      fun_prop
    · change Primrec (fun z : LayoutInput × Lattice 3 => point 1 (2*(depth z.1.1.length:ℤ)-2) 0)
      fun_prop
    · exact Primrec.const (point 1 1 1)
  have he (i : Fin 3) : PrimrecPred (fun z : LayoutInput × Lattice 3 =>
      z.2=dent (width z.1.2.1 z.1.2.2.2) (depth z.1.1.length) i) :=
    equalValues Primrec.snd (hd i)
  have he' (i : Fin 3) : PrimrecPred (fun z : LayoutInput × Lattice 3 =>
      z.2=dent (width z.1.2.1 z.1.2.2.2) (depth z.1.1.length) i + axis i) :=
    equalValues Primrec.snd (Compiler.latticePlus (hd i) (Primrec.const (axis i)))
  have hco := color_primrec.comp (show Primrec (fun z : LayoutInput × Lattice 3 =>
    ((z.1.1.length,z.1.2.1,z.1.2.2.1,z.1.2.2.2),block z.2)) by fun_prop)
  have hs := slotCode_primrec.comp ((show Primrec (fun z : LayoutInput × Lattice 3 =>
    z.1.1) by fun_prop).pair hco)
  have hb := Compiler.latticePlus (FourLayer.gridMap_primrec.comp
    ((boxScales_primrec.comp Primrec.fst).pair hs)) Primrec.snd
  exact iteValue (he 0) (Primrec.const _) (iteValue (he 1) (Primrec.const _)
    (iteValue (he 2) (Primrec.const _) (iteValue (he' 0) (Primrec.const _)
      (iteValue (he' 1) (Primrec.const _) hb))))

def shapeList (z : LayoutInput) : Tile 3 :=
  (residues (width z.2.1 z.2.2.2) (depth z.1.length)).map (shapePoint z)

@[fun_prop] theorem shapeList_primrec : Primrec shapeList := by
  unfold shapeList
  exact mapList (by fun_prop) shapePoint_primrec

theorem shapeList_mem (z : LayoutInput) (v : Lattice 3) :
    v∈shapeList z ↔ v∈Shape (width z.2.1 z.2.2.2) (depth z.1.length) (slotCode z.1)
      (color z.1.length z.2.1 z.2.2.1 z.2.2.2) := by
  rw [shape_mem_iff]
  simp only [shapeList,List.mem_map,residues_mem,shapePoint,eq_comm]

theorem shapeList_length (z : LayoutInput) :
    (shapeList z).length=8*width z.2.1 z.2.2.2*depth z.1.length := by
  simp only [shapeList,List.length_map,residues_length]

end
end TranslationTiling.Rails.Thin
