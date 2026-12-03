import TranslationTiling.Compiler.RectangularLattice

namespace TranslationTiling.Compiler.RectangularLattice

open MSS.Rectangular Effective
open scoped Classical
local notation "point" => MSS.Rectangular.point

noncomputable section

private def fixedPieces (b : Bool) : Tile 3 :=
  (body b).toList ++ (shell 0).toList.map (point 24 0 0 + ·) ++
    (shell 1).toList.map (point 0 4 0 + ·) ++ (shell 2).toList.map (point 0 0 4 + ·)

def componentList (Q : ℕ) (b : Bool) : Tile 3 :=
  fixedPieces b ++ (shell (special b)).toList.map (point 0 0 (4*Q) + ·)

theorem mem_componentList {Q b v} : v ∈ componentList Q b ↔ v ∈ component Q b := by
  rw [mem_component]
  simp only [componentList,fixedPieces,List.mem_append,Finset.mem_toList,List.mem_map]
  constructor
  · rintro ((((h|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨0,Or.inl (by decide),t,ht,rfl⟩
    · exact Or.inr ⟨1,Or.inl (by decide),t,ht,rfl⟩
    · exact Or.inr ⟨2,Or.inl (by decide),t,ht,rfl⟩
    · exact Or.inr ⟨special b,Or.inr rfl,t,ht,by rw [special_step]⟩
  · rintro (h|⟨i,hi,t,ht,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · rcases hi with hi|rfl
      · fin_cases i
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨t,ht,rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨t,ht,rfl⟩))
        · exact Or.inl (Or.inr ⟨t,ht,rfl⟩)
        · exfalso; exact (by decide : ¬ (3 : Fin 5).val < 3) hi
        · exfalso; exact (by decide : ¬ (4 : Fin 5).val < 3) hi
      · exact Or.inr ⟨t,ht,by rw [special_step]⟩

def integerTile (d : CyclicTileData) : Tile 3 :=
  (latticeRepresentatives d.1 d.2).flatMap fun u =>
    (componentList d.1 (decide (u=0))).map fun v => dilation u+v

theorem integer_mem {d v} : v ∈ integerTile d ↔
    ∃ u ∈ latticeRepresentatives d.1 d.2, ∃ w ∈ component d.1 (decide (u=0)), dilation u+w=v := by
  simp [integerTile,mem_componentList]

theorem integerTile_primrec : Primrec integerTile := by
  have hpoint {α : Type} [Primcodable α] {x y z : α → ℤ}
      (hx : Primrec x) (hy : Primrec y) (hz : Primrec z) :
      Primrec (fun a => point (x a) (y a) (z a)) := by
    apply piValue
    intro i
    fin_cases i <;> assumption
  have hscale : Primrec (fun z : (CyclicTileData × Lattice 3) × Lattice 3 => dilation z.1.2) := by
    change Primrec (fun z : (CyclicTileData × Lattice 3) × Lattice 3 =>
      point (24*z.1.2 0) (4*z.1.2 1) (4*z.1.2 2))
    apply hpoint <;> fun_prop
  have hlist (b : Bool) : Primrec (fun z : CyclicTileData × Lattice 3 => componentList z.1.1 b) := by
    unfold componentList
    have hconst : Primrec (fun _ : CyclicTileData × Lattice 3 => (shell (special b)).toList) :=
      Primrec.const _
    apply Primrec.list_append.comp (Primrec.const _) (mapList hconst ?_)
    have hp : Primrec (fun z : (CyclicTileData × Lattice 3) × Lattice 3 => point 0 0 (4*z.1.1.1)) := by
      apply hpoint <;> fun_prop
    fun_prop
  unfold integerTile
  apply flatMapList latticeRepresentatives_primrec
  apply mapList
  · refine (iteValue (p := fun z : CyclicTileData × Lattice 3 => z.2=0) (by fun_prop)
      (hlist true) (hlist false)).of_eq ?_
    intro z
    by_cases hz : z.2=0 <;> simp [hz]
  · fun_prop

theorem integerTile_toFinset (d : CyclicTileData) :
    (integerTile d).toFinset = assembled d.1 (latticeRepresentatives d.1 d.2).toFinset := by
  ext v
  simp [mem_assembled, integer_mem,part]

theorem integerTile_nonempty (d : CyclicTileData) (hF : d.2 ≠ []) : integerTile d ≠ [] := by
  obtain ⟨Q,F⟩ := d
  cases F with
  | nil => exact (hF rfl).elim
  | cons f fs =>
    have hrep : (0 : Lattice 3) ∈ latticeRepresentatives Q (f :: fs) := by
      exact List.mem_map.mpr ⟨f,List.mem_cons_self,by
        apply eq_coords <;> simp [latticeRepresentatives,List.headD]⟩
    have hm := (integer_mem (d := (Q,f::fs)) (v := 0)).mpr
      ⟨0,hrep,0,origin_mem _ _,by simp⟩
    rintro he
    simpa [he] using hm

theorem integerTile_correct (d : CyclicTileData) (hQ : 0 < d.1) (hF : d.2 ≠ []) :
    (∃ A : Set (Plane × ZMod d.1), Tiles (cyclicTileSet d.1 d.2) A) ↔
      TranslationTiling.Tiles (integerTile d) := by
  have hhead : d.2.headD ((0, 0), 0) ∈ d.2 := by
    cases he : d.2 with
    | nil => exact False.elim (hF he)
    | cons f fs => simp
  let F := cyclicTileSet d.1 d.2
  let f₀ := cyclicPoint d.1 (d.2.headD ((0, 0), 0))
  let F₀ := F.image (fun f => f - f₀)
  have h0 : 0 ∈ F₀ := Finset.mem_image.mpr
    ⟨f₀, Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hhead, rfl⟩, sub_self _⟩
  have hshift : (∃ A, Tiles F A) ↔ ∃ A, Tiles F₀ A := by
    simpa only [F₀, sub_eq_add_neg] using exists_covers_shift_iff F (-f₀)
  have he := integerTile_toFinset d
  rw [latticeRepresentatives_toFinset d.1 hQ d.2] at he
  have ht : (∃ B : Set (Lattice 3), Tiles (integerTile d).toFinset B) ↔
      TranslationTiling.Tiles (integerTile d) := by
    simp only [Tiles, Stacking.covers_iff_exactTiling, TranslationTiling.Tiles]
    have hs : ((integerTile d).toFinset : Set (Lattice 3)) =
        {f | f ∈ integerTile d} := by ext f; exact List.mem_toFinset
    rw [hs]
  exact (hshift.trans (assembled_iff_quotient d.1 hQ F₀ h0)).trans (he ▸ ht)

private theorem active_card (b : Bool) : (holes b).card =
    (shell 0).card+(shell 1).card+(shell 2).card+(shell (special b)).card := by
  unfold holes
  rw [Finset.card_biUnion]
  · have he : Finset.univ.filter (active b) = ({0,1,2,special b} : Finset (Fin 5)) := by
      ext i
      cases b <;> fin_cases i <;> decide
    rw [he]
    cases b <;> norm_num [special,Finset.sum_insert] <;> omega
  · intro i hi j hj hn
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have ha := shell_separated (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hn
    have hb := (mem_shell.mp hxi).1.1
    have hc := (mem_shell.mp hxj).1.1
    omega

private theorem componentList_length (Q : ℕ) (b : Bool) : (componentList Q b).length ≤ 384 := by
  have hsub : holes b ⊆ box := fun _ h => by
    obtain ⟨i,_,hi⟩ := mem_holes.mp h
    exact shell_subset_box hi
  have hbox : box.card = 384 := by
    unfold box brick
    rw [Finset.card_image_of_injective]
    · simp [Finset.card_product, Int.card_Icc]
    · intro u v h
      exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
  have hb := Finset.card_le_card hsub
  simp only [componentList,fixedPieces,List.length_append,List.length_map,Finset.length_toList,
    body,Finset.card_sdiff_of_subset hsub]
  rw [active_card] at hb
  rw [← hbox,active_card]
  omega

theorem integerTile_card (d : CyclicTileData) (hQ : 0 < d.1) :
    (integerTile d).dedup.length ≤ 384*(cyclicTileSet d.1 d.2).card := by
  rw [← List.card_toFinset,integerTile_toFinset]
  let U := (latticeRepresentatives d.1 d.2).toFinset
  have hc (u) : (part d.1 u).card ≤ 384 := by
    have he : part d.1 u = (componentList d.1 (decide (u=0))).toFinset := by
      ext v; simp [part,mem_componentList]
    rw [he]
    exact (List.toFinset_card_le _).trans (componentList_length _ _)
  have hcard : U.card ≤ (cyclicTileSet d.1 d.2).card := by
    rw [show U = (latticeRepresentatives d.1 d.2).toFinset from rfl,
      latticeRepresentatives_toFinset d.1 hQ]
    exact Finset.card_image_le.trans Finset.card_image_le
  calc
    _ ≤ ∑ u ∈ U, ((part d.1 u).image (fun v => dilation u+v)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 384 := Finset.sum_le_sum (fun u _ => Finset.card_image_le.trans (hc u))
    _ = 384*U.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

end

end TranslationTiling.Compiler.RectangularLattice
