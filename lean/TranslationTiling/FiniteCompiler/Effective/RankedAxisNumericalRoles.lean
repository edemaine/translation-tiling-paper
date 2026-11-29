import TranslationTiling.FiniteCompiler.Effective.RankedAxisNumericalBlock

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open RankedAxis SharedCoordinates Compiler.Effective
open scoped Classical
noncomputable section

theorem flatMap_eq_of_mem {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  unfold List.flatMap
  rw [List.map_congr_left h]

theorem filterMap_eq_of_mem {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h a (List.mem_cons_self ..),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem filterMap_eq_flatMap_option {α β : Type*} (l : List α) (f : α → Option β) :
    l.filterMap f = l.flatMap (fun a => (f a).toList) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons,List.flatMap_cons,←ih]
    cases f a <;> rfl

variable {k m t : ℕ} [NeZero t] (R : ZMod t → GuardRole k m)

def roleCycleCodes : List ReadCode :=
  List.ofFn fun i : Fin t => roleCode (R (i.val : ZMod t))

private theorem predecessor_val (j : ZMod t) : (j-1).val = (j.val+t-1)%t := by
  have h : 1 ≤ j.val+t := by have := NeZero.pos t; omega
  have hx : j-1 = ((j.val+t-1 : ℕ) : ZMod t) := by
    rw [Nat.cast_sub h,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero,Nat.cast_one]
  rw [hx,ZMod.val_natCast]

private theorem roleCycleCodes_get (j : ZMod t) :
    (roleCycleCodes R).getD j.val ((1,1),(1,1),[],[]) = roleCode (R j) := by
  rw [List.getD_eq_getElem _ _ (by rw [roleCycleCodes,List.length_ofFn]; exact ZMod.val_lt j)]
  simp [roleCycleCodes,ZMod.natCast_zmod_val]

private def moveForRole (j : ZMod t) (head : Bool) (i u : ℕ) : MoveCode :=
  let s := parameters k m
  let p := s.optionalModuli (s.observedBy (s.blocksOfRoles R) j head)
  (i,p.1,p.2,u)

private def numberedRoleMoves (j : ZMod t) : List MoveCode :=
  ((blockMoveList (roleCode (R j)) false).map fun (i,u) => moveForRole R j false i u) ++
    ((blockMoveList (roleCode (R j)) true).map fun (i,u) => moveForRole R j true i u)

private theorem roleMoves_eq :
    guardMoves (roleCycleCodes R) = (List.range t).flatMap
      (fun j : ℕ => numberedRoleMoves R (j : ZMod t)) := by
  unfold guardMoves
  have hlen : (roleCycleCodes R).length = t := List.length_ofFn
  simp only [hlen]
  apply flatMap_eq_of_mem
  intro j hj
  have hjlt := List.mem_range.mp hj
  let z : ZMod t := j
  have hz : z.val = j := by change (j : ZMod t).val = j; rw [ZMod.val_natCast,Nat.mod_eq_of_lt hjlt]
  have hthis := roleCycleCodes_get R z
  have hpred := roleCycleCodes_get R (z-1)
  rw [hz] at hthis
  rw [predecessor_val,hz] at hpred
  rw [hthis,hpred]
  unfold numberedRoleMoves blockMoveList moveForRole observedBy blocksOfRoles
  simp only [Function.comp_apply,Bool.false_eq_true,ite_false,ite_true]
  rw [roleCode_exit,roleCode_head]
  rfl

private theorem move_mem (a : MoveCode) :
    a ∈ guardMoves (roleCycleCodes R) ↔
      ∃ (j : ZMod t) (head : Bool) (i u : ℕ),
        (i,u) ∈ blockMoveList (roleCode (R j)) head ∧ moveForRole R j head i u = a := by
  rw [roleMoves_eq]
  constructor
  · intro h
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp h
    simp only [numberedRoleMoves,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨i,u⟩,hi,rfl⟩ | ⟨⟨i,u⟩,hi,rfl⟩
    · exact ⟨j,false,i,u,hi,rfl⟩
    · exact ⟨j,true,i,u,hi,rfl⟩
  · rintro ⟨j,head,i,u,hi,ha⟩
    apply List.mem_flatMap.mpr
    refine ⟨j.val,List.mem_range.mpr (ZMod.val_lt j),?_⟩
    change a ∈ numberedRoleMoves R (j.val : ZMod t)
    rw [ZMod.natCast_zmod_val]
    simp only [numberedRoleMoves,List.mem_append,List.mem_map]
    cases head
    · exact Or.inl ⟨(i,u),hi,ha⟩
    · exact Or.inr ⟨(i,u),hi,ha⟩

private theorem role_keys (j : ZMod t) :
    (numberedRoleMoves R j).map Prod.fst =
      ((blockMoveList (roleCode (R j)) false).map Prod.fst) ++
        ((blockMoveList (roleCode (R j)) true).map Prod.fst) := by
  simp only [numberedRoleMoves,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem roleKeys_sep (hR : Function.Injective (fun j => (R j).row))
    {i j : ZMod t} (h : i ≠ j)
    {head tail : Bool} {r u v : ℕ}
    (hu : (r,u) ∈ blockMoveList (roleCode (R i)) head)
    (hv : (r,v) ∈ blockMoveList (roleCode (R j)) tail) : False := by
  obtain ⟨a,ha,he⟩ := roleCode_move_support _ _ _ _ hu
  obtain ⟨b,hb,hf⟩ := roleCode_move_support _ _ _ _ hv
  have hab : a = b := (rowEquiv k m).injective
    (Fin.ext (by simpa only [rowEquiv_val] using he.trans hf.symm))
  exact (Set.disjoint_left.mp (roleSupport_disjoint (fun he => h (hR he)))) ha (hab.symm ▸ hb)

private theorem roleKeys_nodup (hR : Function.Injective (fun j => (R j).row)) :
    ((guardMoves (roleCycleCodes R)).map Prod.fst).Nodup := by
  rw [roleMoves_eq]
  simp only [List.map_flatMap,role_keys]
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    exact List.nodup_append'.mpr ⟨roleCode_move_unique _ _,roleCode_move_unique _ _,roleCode_disjoint _⟩
  · apply (List.nodup_range (n := t)).imp_of_mem
    intro a b ha hb hne
    have ha' : a < t := List.mem_range.mp ha
    have hb' : b < t := List.mem_range.mp hb
    have hz : (a : ZMod t) ≠ (b : ZMod t) := by
      intro h
      apply hne
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] using congrArg ZMod.val h
    apply List.disjoint_left.mpr
    intro r ha hb
    simp only [List.mem_append,List.mem_map] at ha hb
    rcases ha with (⟨⟨ra,u⟩,ha,rfl⟩ | ⟨⟨ra,u⟩,ha,rfl⟩) <;>
      rcases hb with (⟨⟨rb,v⟩,hb,hv⟩ | ⟨⟨rb,v⟩,hb,hv⟩) <;>
      change rb = ra at hv <;> subst rb
    · exact roleKeys_sep R hR hz ha hb
    · exact roleKeys_sep R hR hz ha hb
    · exact roleKeys_sep R hR hz ha hb
    · exact roleKeys_sep R hR hz ha hb

theorem roleMoves_match (hR : Function.Injective (fun j => (R j).row)) :
    (parameters k m).GuardMovesMatch ((parameters k m).blocksOfRoles R) (roleCycleCodes R) := by
  let P := parameters k m
  refine ⟨roleKeys_nodup R hR,?_⟩
  intro i
  by_cases hm : rowNumber i ∈ ((guardMoves (roleCycleCodes R)).map Prod.fst)
  · obtain ⟨a,ha,har⟩ := List.mem_map.mp hm
    obtain ⟨j,head,l,u,hl,he⟩ := (move_mem R a).mp ha
    have hi : l = rowNumber i := (congrArg Prod.fst he).trans har
    subst l
    have hm' : moveForRole R j head (rowNumber i) u ∈ guardMoves (roleCycleCodes R) := by
      rw [he]
      exact ha
    refine Or.inr ⟨j,head,u,hm',roleCode_cast _ _ _ _ hl,?_⟩
    intro j' head' hne
    apply roleCode_no_move
    intro v hv
    by_cases h : j = j'
    · subst j'
      have hdiff : head ≠ head' := fun e => hne (by cases e; rfl)
      have h₁ : rowNumber i ∈ (blockMoveList (roleCode (R j)) head).map Prod.fst :=
        List.mem_map.mpr ⟨(rowNumber i,u),hl,rfl⟩
      have h₂ : rowNumber i ∈ (blockMoveList (roleCode (R j)) head').map Prod.fst :=
        List.mem_map.mpr ⟨(rowNumber i,v),hv,rfl⟩
      cases head <;> cases head' <;> try exact hdiff rfl
      · exact List.disjoint_left.mp (roleCode_disjoint (R j)) h₁ h₂
      · exact List.disjoint_left.mp (roleCode_disjoint (R j)) h₂ h₁
    · exact roleKeys_sep R hR h hl hv
  · refine Or.inl ⟨hm,?_⟩
    intro j head
    apply roleCode_no_move
    intro u hu
    exact hm (List.mem_map.mpr ⟨_,(move_mem R _).mpr ⟨j,head,_,u,hu,rfl⟩,rfl⟩)

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
