import TranslationTiling.Compiler.PeriodicWangLayout

namespace TranslationTiling.Compiler.PeriodicWangLayout

open LeanWang

variable {L : ℕ} [NeZero L]

/-- Split the plane into squares of side length (L). -/
def place (p : Plane) (r : Role L) : Plane :=
  (p.1*(L : ℤ)+(r.1.val : ℤ),p.2*(L : ℤ)+(r.2.val : ℤ))

@[simp] theorem role_place (p : Plane) (r : Role L) : atRole (place p r) = r := by
  apply Prod.ext <;> simp [place,atRole]

private theorem place_decompose (p : Plane) :
    place (p.1/L,p.2/L) (atRole (L:=L) p) = p := by
  apply Prod.ext
  · simp only [place,atRole]
    rw [ZMod.val_intCast]
    simpa only [mul_comm,add_comm] using Int.emod_add_mul_ediv p.1 L
  · simp only [place,atRole]
    rw [ZMod.val_intCast]
    simpa only [mul_comm,add_comm] using Int.emod_add_mul_ediv p.2 L

private theorem place_bijective : Function.Bijective (fun pr : Plane × Role L => place pr.1 pr.2) := by
  constructor
  · rintro ⟨p,r⟩ ⟨q,s⟩ h
    change place p r = place q s at h
    have hr : r = s := by simpa using congrArg (atRole (L:=L)) h
    subst s
    have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
    have hp : p = q := by
      apply Prod.ext
      · exact mul_right_cancel₀ hL (add_right_cancel (congrArg Prod.fst h))
      · exact mul_right_cancel₀ hL (add_right_cancel (congrArg Prod.snd h))
    exact congrArg (fun a => (a,r)) hp
  · intro p
    exact ⟨((p.1/L,p.2/L),atRole p),place_decompose p⟩

def stepEast (pr : Plane × Role L) : Plane × Role L :=
  (if pr.2.1.val+1 < L then pr.1 else (pr.1.1+1,pr.1.2), (pr.2.1+1,pr.2.2))

def stepNorth (pr : Plane × Role L) : Plane × Role L :=
  (if pr.2.2.val+1 < L then pr.1 else (pr.1.1,pr.1.2+1), (pr.2.1,pr.2.2+1))

private theorem val_succ (z : ZMod L) (h : z.val+1 < L) : (z+1).val = z.val+1 := by
  have he : z+1 = ((z.val+1 : ℕ) : ZMod L) := by simp
  rw [he,ZMod.val_cast_of_lt h]

private theorem succ_wrap (z : ZMod L) (h : ¬ z.val+1 < L) : z+1 = 0 := by
  have hv : z.val+1 = L := le_antisymm (ZMod.val_lt z) (Nat.le_of_not_gt h)
  calc
    z+1 = ((z.val+1 : ℕ) : ZMod L) := by simp
    _ = 0 := by rw [hv,ZMod.natCast_self]

private theorem place_east (pr : Plane × Role L) :
    place (stepEast pr).1 (stepEast pr).2 = ((place pr.1 pr.2).1+1,(place pr.1 pr.2).2) := by
  rcases pr with ⟨p,r⟩
  by_cases h : r.1.val+1 < L
  · simp [stepEast,place,h,val_succ _ h,add_assoc]
  · have hv : r.1.val+1 = L := le_antisymm (ZMod.val_lt _) (Nat.le_of_not_gt h)
    have hz : (r.1.val : ℤ)+1 = L := by exact_mod_cast hv
    simp [stepEast,place,h,succ_wrap _ h,add_mul,add_assoc]
    simpa only [ZMod.cast_eq_val] using hz.symm

private theorem place_north (pr : Plane × Role L) :
    place (stepNorth pr).1 (stepNorth pr).2 = ((place pr.1 pr.2).1,(place pr.1 pr.2).2+1) := by
  rcases pr with ⟨p,r⟩
  by_cases h : r.2.val+1 < L
  · simp [stepNorth,place,h,val_succ _ h,add_assoc]
  · have hv : r.2.val+1 = L := le_antisymm (ZMod.val_lt _) (Nat.le_of_not_gt h)
    have hz : (r.2.val : ℤ)+1 = L := by exact_mod_cast hv
    simp [stepNorth,place,h,succ_wrap _ h,add_mul,add_assoc]
    simpa only [ZMod.cast_eq_val] using hz.symm

/-- Local rules can be checked inside each macrotile and along its shared boundaries. -/
theorem tilesPlane_iff_blocks (rules : Role L → TileSet) :
    TilesPlane (tiles rules) ↔ ∃ a : Plane × Role L → WangTile,
      (∀ p, a p ∈ rules p.2) ∧
      (∀ p, (a p).HMatches (a (stepEast p))) ∧
      (∀ p, (a p).VMatches (a (stepNorth p))) := by
  rw [tilesPlane_iff]
  constructor
  · rintro ⟨a,hm,he,hn⟩
    refine ⟨fun p => a (place p.1 p.2),fun p => by simpa using hm (place p.1 p.2),?_,?_⟩
    · intro p
      simpa only [place_east] using he (place p.1 p.2)
    · intro p
      simpa only [place_north] using hn (place p.1 p.2)
  · rintro ⟨a,hm,he,hn⟩
    let e := Equiv.ofBijective _ (place_bijective (L:=L))
    have hplace (p : Plane × Role L) : e p = place p.1 p.2 := rfl
    refine ⟨a ∘ e.symm,?_,?_,?_⟩
    · intro x
      obtain ⟨p,rfl⟩ := e.surjective x
      rw [Function.comp_apply,Equiv.symm_apply_apply,hplace,role_place]
      exact hm p
    · intro x
      obtain ⟨p,rfl⟩ := e.surjective x
      have hh : ((e p).1+1,(e p).2) = e (stepEast p) := by rw [hplace,hplace,place_east]
      simpa only [Function.comp_apply,hh,Equiv.symm_apply_apply] using he p
    · intro x
      obtain ⟨p,rfl⟩ := e.surjective x
      have hh : ((e p).1,(e p).2+1) = e (stepNorth p) := by rw [hplace,hplace,place_north]
      simpa only [Function.comp_apply,hh,Equiv.symm_apply_apply] using hn p

end TranslationTiling.Compiler.PeriodicWangLayout
