import TranslationTiling.FiniteCompiler.Effective.RankedAxisGuardRoles

namespace TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters

open SharedCoordinates RankedAxis
open scoped Classical
noncomputable section

variable {k m : ℕ} (s : RankedAxisParameters k m)

def roleSource (r : GuardRole k m) (x : SharedCoordinates.Base s.layout) (a b : Bool) :
    SharedCoordinates.Base s.layout :=
  let B := s.roleBlock r
  x - (0,(if a then B.enterShift else 0) + (if b then B.headShift else 0))

def exitResponse (r : GuardRole k m) (o : SharedCoordinates.Outputs s.layout)
    (x : SharedCoordinates.Base s.layout) (a b : Bool) :=
  s.outputAt o (s.observe (s.roleBlock r).exit) (s.roleSource r x a b)

def headResponse (r : GuardRole k m) (o : SharedCoordinates.Outputs s.layout)
    (x : SharedCoordinates.Base s.layout) (a : Bool) :=
  s.outputAt o (s.observeOptional (s.roleBlock r).head) (s.roleSource r x a false)

def RoleBreak (r : GuardRole k m) (o : SharedCoordinates.Outputs s.layout)
    (x : SharedCoordinates.Base s.layout) : Prop :=
  ∀ (b : s.OptionalObserved (s.roleBlock r).head) (a : Bool),
    s.exitResponse r o x a (decide (b - s.headResponse r o x a ≠ 0)) =
      s.exitResponse r o x false (decide (b - s.headResponse r o x false ≠ 0))

theorem roleBreak_of_exit_constant (r : GuardRole k m) (o : SharedCoordinates.Outputs s.layout)
    (x : SharedCoordinates.Base s.layout)
    (h : ∀ a b, s.exitResponse r o x a b = s.exitResponse r o x false false) :
    s.RoleBreak r o x :=
  fun b a => (h a _).trans (h false _).symm

theorem roleBreak_of_two_independent (r : GuardRole k m) (o : SharedCoordinates.Outputs s.layout)
    (x : SharedCoordinates.Base s.layout)
    (h : ∀ a, s.headResponse r o x a = s.headResponse r o x false)
    (h' : ∀ a b, s.exitResponse r o x a b = s.exitResponse r o x false b) :
    s.RoleBreak r o x := by
  intro b a
  rw [h,h']

private theorem flag_if {G Y : Type*} [Zero G] [DecidableEq G] (z : G) (f : Y) (g : Y) :
    (if decide (z ≠ 0) then f else g) = (if z = 0 then g else f) := by
  by_cases h : z = 0 <;> simp [h]

variable {t : ℕ} [NeZero t] (R : ZMod t → GuardRole k m)

theorem role_guard_of_break (hR : Function.Injective (fun i => (R i).row))
    (o : SharedCoordinates.Outputs s.layout) (hd : s.GuardDependencies o)
    (h : ∀ x, ∃ j, s.RoleBreak (R j) o x) :
    Tiles (s.guardMask (s.blocksOfRoles R)) (Set.range (SharedCoordinates.point s.layout o)) := by
  let B := s.blocksOfRoles R
  apply (s.role_guard_iff R hR o hd).mpr
  intro x
  apply block_guard_bijective
  obtain ⟨j,hj⟩ := h x
  refine ⟨j,fun b y => ?_⟩
  have hg (y : s.Observed (B (j-1)).exit) (v : s.OptionalObserved (B j).head) :
      s.guardTail B o x j y v = s.exitResponse (R j) o x (decide (y ≠ 0)) (decide (v ≠ 0)) := by
    unfold guardTail guardLocal exitResponse roleSource
    dsimp only
    rw [flag_if,flag_if]
    rfl
  have hh (y : s.Observed (B (j-1)).exit) :
      s.guardHead B o x j y = s.headResponse (R j) o x (decide (y ≠ 0)) := by
    unfold guardHead guardLocal headResponse roleSource
    dsimp only
    rw [flag_if,ite_eq_left rfl]
    rfl
  rw [hg,hg,hh,hh]
  have hz : decide ((0 : s.Observed (B (j-1)).exit) ≠ 0) = false := decide_eq_false (not_not_intro rfl)
  rw [hz]
  exact hj b (decide (y ≠ 0))

end
end TranslationTiling.FiniteCompiler.Packed.RankedAxisParameters
