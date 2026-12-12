import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticModel
import TranslationTiling.FiniteCompiler.Effective.GroupedArithmeticCRT

namespace TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped

open SharedCoordinates
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 3000000
set_option allowUnsafeReducibility true
attribute [local reducible] baseFrame Frame.current Frame.anchor ordinaryRow

def boardWithSeed (seed : Board) (pick : Picker) : Board where
  fixed := seed.fixed
  privateOutput x i := if i.val < 18 then
    (baseFrame.groupCode pick i x,baseFrame.groupCode pick i x) else seed.privateOutput x i
  high x i := if h : i.val < 18 then
    let j : Ordinary := ⟨i.val,h⟩
    ZMod.ringEquivCongr (congrArg layout.lowSize (show ordinaryRow j = i from Fin.ext rfl))
      (baseFrame.rowHigh pick j x)
    else seed.high x i

@[simp] theorem boardWithSeed_seed (seed : Board) (pick : Picker) (t : Fin 2) (x : BoardBase) :
    (boardWithSeed seed pick).privateOutput x (seedRow t) = seed.privateOutput x (seedRow t) := by
  have hn : ¬(seedRow t).val < 18 := by change ¬18+t.val < 18; omega
  simp only [boardWithSeed,hn,ite_false]

@[simp] theorem boardWithSeed_seed_high (seed : Board) (pick : Picker) (t : Fin 2) (x : BoardBase) :
    (boardWithSeed seed pick).high x (seedRow t) = seed.high x (seedRow t) := by
  have hn : ¬(seedRow t).val < 18 := by change ¬18+t.val < 18; omega
  simp [boardWithSeed,hn]

theorem boardWithSeed_observe (seed : Board) (pick : Picker) (i : Ordinary) (x : BoardBase) :
    baseFrame.observe i (SharedCoordinates.point layout (boardWithSeed seed pick) x).2 =
      baseFrame.modelValues pick i x := by
  funext j
  change baseFrame.usefulRead i ((boardWithSeed seed pick).privateOutput x (ordinaryRow (owner i))) j = _
  have hi : (ordinaryRow (owner i)).val < 18 := (owner i).isLt
  simp only [boardWithSeed,if_pos hi]
  exact baseFrame.usefulRead_diag i _ j

theorem boardWithSeed_high (seed : Board) (pick : Picker) (i : Ordinary) (x : BoardBase) :
    (boardWithSeed seed pick).high x (ordinaryRow i) = baseFrame.rowHigh pick i x := by
  dsimp only [boardWithSeed]
  rw [dif_pos (show (ordinaryRow i).val < 18 from i.isLt)]
  exact ZMod.ringEquivCongr_refl_apply _

theorem boardWithSeed_activation (seed : Board) (pick : Picker) (i : Ordinary) :
    Tiles (((baseFrame.read i).codes (slope i)).toFinset.image (SharedCoordinates.decodePoint layout))
      (Set.range (SharedCoordinates.point layout (boardWithSeed seed pick))) :=
  baseFrame.model_activation crt pick i _ (boardWithSeed_observe seed pick i) (boardWithSeed_high seed pick i)

theorem boardWithSeed_letters (seed : Board) (pick : Picker) (i : Ordinary) (x : Plane)
    (u : ∀ t, SharedCoordinates.Low layout t) (j : Label i) :
    DigitActive (fun l => baseFrame.markerProjection i j (SharedCoordinates.point layout (boardWithSeed seed pick)
      (x,Function.update u (ordinaryRow i) l)).2) ⊤ ↔ j = pick i (line i x) :=
  baseFrame.model_marker_active pick _ i x u j (boardWithSeed_observe seed pick i)

theorem groupCode_congr (pick : Picker) (i : Ordinary) {x y : BoardBase}
    (hl : line i x.1 = line i y.1)
    (hu : ∀ j : Ordinary, owner j = owner i → x.2 (ordinaryRow j) = y.2 (ordinaryRow j)) :
    baseFrame.groupCode pick (ordinaryRow (owner i)) x =
      baseFrame.groupCode pick (ordinaryRow (owner i)) y := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i he
    have ho : owner j = owner i := Fin.ext (congrArg (fun t : Row => t.val) he)
    have hs := (owner_eq_iff j i).mp ho
    have hc : baseFrame.contribution pick j x = baseFrame.contribution pick j y := by
      apply congrArg₂ (baseFrame.rowContribution j)
      · apply congrArg (pick j)
        simpa only [line,hs] using hl
      · exact hu j ho
    exact congrArg (fun v => ((baseFrame.read j).outputCRT.symm v).val) hc
  · rfl

theorem boardWithSeed_owned_congr (seed : Board) (pick : Picker) (i : Ordinary) {x y : BoardBase}
    (hl : line i x.1 = line i y.1)
    (hu : ∀ j : Ordinary, owner j = owner i → x.2 (ordinaryRow j) = y.2 (ordinaryRow j)) :
    baseFrame.owned (boardWithSeed seed pick) (ordinaryRow i) x = baseFrame.owned (boardWithSeed seed pick) (ordinaryRow i) y := by
  have hp := groupCode_congr pick i hl hu
  apply (baseFrame.owned_eq_at _ _ (storage_ordinary i) _ _).mpr
  change (boardWithSeed seed pick).privateOutput x (ordinaryRow (owner i)) =
    (boardWithSeed seed pick).privateOutput y (ordinaryRow (owner i))
  have hi : (ordinaryRow (owner i)).val < 18 := (owner i).isLt
  simp only [boardWithSeed,if_pos hi,hp]

/-- The ordinary part adds no assumptions on the seed coordinates. -/
theorem boardWithSeed_dependence (seed : Board) (pick : Picker)
    (seedLocal : ∀ t (x y : BoardBase), (x.1.2 : ZMod 35) = (y.1.2 : ZMod 35) →
      x.2 (seedRow t) = y.2 (seedRow t) → seed.privateOutput x (seedRow t) = seed.privateOutput y (seedRow t)) :
    baseFrame.Dependence (boardWithSeed seed pick) := by
  have hseed (t : Fin 2) (x y : BoardBase) :
      baseFrame.owned (boardWithSeed seed pick) (seedRow t) x = baseFrame.owned (boardWithSeed seed pick) (seedRow t) y ↔
        seed.privateOutput x (seedRow t) = seed.privateOutput y (seedRow t) := by
    rw [baseFrame.owned_eq_at _ _ (storage_seed t)]
    change (boardWithSeed seed pick).privateOutput x (seedRow t) = (boardWithSeed seed pick).privateOutput y (seedRow t) ↔ _
    rw [boardWithSeed_seed,boardWithSeed_seed]
  have hindex (j : Row) : j.val < 18 ∨ ∃ t : Fin 2, j = seedRow t :=
    (by decide +kernel : ∀ j : Row, j.val < 18 ∨ ∃ t : Fin 2, j = seedRow t) j
  constructor
  · intro i j hj x
    obtain hi|⟨t,rfl⟩ := hindex i
    · let k : Ordinary := ⟨i.val,hi⟩
      have he : ordinaryRow k = i := Fin.ext rfl
      rw [← he] at hj ⊢
      apply boardWithSeed_owned_congr seed pick k
      · simp [line,lowStep]
      · intro r hr
        have hn : ordinaryRow r ≠ j := fun ej => hj ⟨ordinaryRow r,(storage_ordinary r).trans ((congrArg ordinaryRow hr).trans (storage_ordinary k).symm),ej⟩
        simp [lowStep,Ne.symm hn,hn]
    · rw [hseed]
      apply seedLocal t
      · simp [lowStep]
      · have hn : seedRow t ≠ j := fun he => hj ⟨seedRow t,rfl,he⟩
        simp [lowStep,Ne.symm hn,hn]
  constructor
  · intro i x
    apply boardWithSeed_owned_congr seed pick i
    · simp [line]; ring
    · intro _ _; simp
  constructor
  · intro t x
    rw [hseed]
    apply seedLocal t <;> simp
  · intro t x
    rw [hseed]
    apply seedLocal t
    · change (((x.1.2 - 35 : ℤ) : ℤ) : ZMod 35) = _
      push_cast
      simp [show (35 : ZMod 35) = 0 by decide]
    · simp

end
end TranslationTiling.FiniteCompiler.ArithmeticMarkers.Grouped
