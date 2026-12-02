import TranslationTiling.Rails.LocalGeometry
import TranslationTiling.Proofs.KimPieceConnectivity

namespace TranslationTiling.Rails
open FourLayer (Rect gridMap dent residue residue_grid_add residue_self representatives_fundamental boxFinset mem_boxFinset LocalData coset_of_forward gridCoset)
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable (a B : ℕ) [NeZero a] [NeZero B]

def MicroFiber (p q : Equiv.Perm (Fin a)) (i : ℕ) (r : Lattice 3) : Prop :=
  Rect (scales a B) r ∧ color a B p q (block r)=i ∧ ∀ j, r≠dent (scales a B) j

def center (b : Lattice 3) : Lattice 3 := 2 • b+(0:Lattice 3)

theorem corner_injective : Function.Injective (corner a B) := by
  have ha := NeZero.pos a
  have hb := NeZero.pos B
  intro i j he
  by_contra hij
  have h := congrFun he i
  fin_cases i <;> fin_cases j <;> simp_all [corner,widths,lengthX,lengthY] <;> omega

theorem micro_box (b c : Lattice 3) (hb : Box a B b) (hc : c∈Kim.cube 2) :
    Rect (scales a B) (2 • b+c) ∧ block (2 • b+c)=b := by
  constructor
  · intro i
    have hi := (Kim.mem_cube_iff 2 _).mp hc i
    have hh : 0≤b i ∧ b i<(widths a B i:ℤ) := by
      fin_cases i <;> simp [Box,widths,lengthX,lengthY] at hb ⊢ <;> omega
    change 0≤2*b i+c i ∧ 2*b i+c i<(scales a B i:ℤ)
    simp only [scales,Nat.cast_mul,Nat.cast_ofNat]
    omega
  · ext i
    have hi := (Kim.mem_cube_iff 2 _).mp hc i
    change (2*b i+c i)/2=b i
    omega

theorem dent_as_block (i : Fin 3) :
    dent (scales a B) i=2 • corner a B i+(![1,1,1] : Lattice 3) := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [dent,gridMap,scales,widths,lengthX,lengthY,corner,Kim.defectOffset,Kim.bumpAt] <;> ring

private theorem lift_micro_path (p q : Equiv.Perm (Fin a)) (i : ℕ) (b : Lattice 3)
    (hb : Fiber a B p q i b) {c d : Lattice 3}
    (h : FacePath (fun z => z∈Kim.cube 2 ∧ ∀ j, 2 • b+z≠dent (scales a B) j) c d) :
    FacePath (MicroFiber a B p q i) (2 • b+c) (2 • b+d) := by
  have mem (z) (hz : z∈Kim.cube 2 ∧ ∀ j, 2 • b+z≠dent (scales a B) j) :
      MicroFiber a B p q i (2 • b+z) := by
    have hh := micro_box a B b z hb.1 hz.1
    exact ⟨hh.1,by rw [hh.2]; exact hb.2,hz.2⟩
  apply Relation.ReflTransGen.lift (fun z => 2 • b+z) _ c d h
  intro x y hxy
  exact ⟨mem x hxy.1,mem y hxy.2.1,Kim.adjacent_add_left _ hxy.2.2⟩

theorem block_path_center (p q : Equiv.Perm (Fin a)) (i : ℕ) (b c : Lattice 3)
    (hb : Fiber a B p q i b) (hc : c∈Kim.cube 2)
    (hn : ∀ j, 2 • b+c≠dent (scales a B) j) :
    FacePath (MicroFiber a B p q i) (2 • b+c) (center b) := by
  apply lift_micro_path a B p q i b hb
  apply FacePath.box3 _ (0 : Lattice 3) c c (0 : Lattice 3)
  · intro j
    have hj := (Kim.mem_cube_iff 2 _).mp hc j
    exact ⟨hj.1,le_rfl⟩
  · intro j
    exact ⟨le_rfl,((Kim.mem_cube_iff 2 _).mp hc j).1⟩
  · intro z hz
    have hzc : z∈Kim.cube 2 := (Kim.mem_cube_iff 2 _).mpr (fun j =>
      ⟨(hz j).1,lt_of_le_of_lt (hz j).2 ((Kim.mem_cube_iff 2 _).mp hc j).2⟩)
    refine ⟨hzc,fun j hj => ?_⟩
    have hh := congrArg block hj
    rw [(micro_box a B b z hb.1 hzc).2,dent_block] at hh
    have he : z=(![1,1,1] : Lattice 3) := by
      rw [dent_as_block,←hh] at hj
      exact add_left_cancel hj
    have hce : c=(![1,1,1] : Lattice 3) := by
      ext l
      have hl := (hz l).2
      rw [he] at hl
      have hi := ((Kim.mem_cube_iff 2 _).mp hc l).2
      fin_cases l <;> simp at hi hl ⊢ <;> omega
    exact hn j (by rw [hce,hh,←dent_as_block])

theorem micro_path_center (p q : Equiv.Perm (Fin a)) (i : ℕ) (r : Lattice 3)
    (hr : MicroFiber a B p q i r) : FacePath (MicroFiber a B p q i) r (center (block r)) := by
  let c : Lattice 3 := fun j => r j%2
  have hc : c∈Kim.cube 2 := (Kim.mem_cube_iff 2 _).mpr (fun j =>
    ⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩)
  have he : 2 • block r+c=r := by
    ext j
    exact Int.mul_ediv_add_emod (r j) 2
  have h := block_path_center a B p q i (block r) c ⟨block_mem a B hr.1,hr.2.1⟩ hc
    (fun j => by simpa only [he] using hr.2.2 j)
  simpa only [he] using h

theorem zero_offset_safe (v : Lattice 3) (k : Fin 3) :
    ∀ j, 2 • v+Pi.single k 1≠dent (scales a B) j := by
  intro j he
  have hh := congrFun he (if k=0 then 1 else 0)
  fin_cases k <;> fin_cases j <;>
    simp [dent,gridMap,scales,widths,Kim.bumpAt] at hh <;> omega

theorem all_zero_safe (v : Lattice 3) :
    ∀ j, 2 • v+(0 : Lattice 3)≠dent (scales a B) j := by
  intro j he
  have hh := congrFun he 0
  fin_cases j <;> simp [dent,gridMap,scales,widths,Kim.bumpAt] at hh <;> omega

theorem center_mem (p q : Equiv.Perm (Fin a)) (i : ℕ) (b : Lattice 3)
    (hb : Fiber a B p q i b) : MicroFiber a B p q i (center b) := by
  have hh := micro_box a B b 0 hb.1 (by decide)
  exact ⟨hh.1,by simpa only [center,hh.2] using hb.2,all_zero_safe a B b⟩

theorem centers_edge (p q : Equiv.Perm (Fin a)) (i : ℕ) {b d : Lattice 3}
    (hb : Fiber a B p q i b) (hd : Fiber a B p q i d) (k : Fin 3) (he : d=b+Pi.single k 1) :
    FacePath (MicroFiber a B p q i) (center b) (center d) := by
  have hc : Pi.single k (1:ℤ)∈Kim.cube 2 := by fin_cases k <;> decide
  have hm := micro_box a B b _ hb.1 hc
  have hmem : MicroFiber a B p q i (2 • b+Pi.single k 1) :=
    ⟨hm.1,by rw [hm.2]; exact hb.2,zero_offset_safe a B b k⟩
  apply (FacePath.reverse (block_path_center a B p q i b _ hb hc
    (zero_offset_safe a B b k))).trans
  apply FacePath.step hmem (center_mem a B p q i d hd)
  refine ⟨k,Or.inl ?_⟩
  rw [he]
  ext j
  by_cases hj : j=k <;> simp [center,Pi.single_apply,hj,Pi.smul_apply,nsmul_eq_mul] <;> ring

theorem centers_path (p q : Equiv.Perm (Fin a)) (i : ℕ) {b d : Lattice 3}
    (h : FacePath (Fiber a B p q i) b d) :
    FacePath (MicroFiber a B p q i) (center b) (center d) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d h hcd ih =>
    obtain ⟨k,hk | hk⟩ := hcd.2.2
    · exact ih.trans (centers_edge a B p q i hcd.1 hcd.2.1 k hk)
    · exact ih.trans (FacePath.reverse (centers_edge a B p q i hcd.2.1 hcd.1 k hk))

theorem micro_connected (p q : Equiv.Perm (Fin a)) (i : ℕ) {r t : Lattice 3}
    (hr : MicroFiber a B p q i r) (ht : MicroFiber a B p q i t) :
    FacePath (MicroFiber a B p q i) r t :=
  ((micro_path_center a B p q i r hr).trans (centers_path a B p q i
    (fiber_connected a B p q i ⟨block_mem a B hr.1,hr.2.1⟩ ⟨block_mem a B ht.1,ht.2.1⟩))).trans
    (FacePath.reverse (micro_path_center a B p q i t ht))

end
end TranslationTiling.Rails
