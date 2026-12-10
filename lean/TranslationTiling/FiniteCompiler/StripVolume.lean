import TranslationTiling.Rails.RectangularStrips
import TranslationTiling.Rails.ThinAssembly
import TranslationTiling.Rails.CompactStrips
import TranslationTiling.FiniteCompiler.StripSupport
import TranslationTiling.FiniteCompiler.StripStack

namespace TranslationTiling.Compiler.StripLift
open Rails Rails.Strips
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

def shellCap (H U : ℕ) : ℕ :=
  let a := countCap H
  let B := railHeight U
  216*(4*a+7*(B+2)+1)*(4*a+1)

def volumeCap (H R J L : ℕ) : ℕ := Size.mssPieceCap*(J*L)*shellCap H (R*L)

theorem volume (d : CyclicTileData) (hQ : 0<d.1) (H R J q L : ℕ) (hq : q≤L)
    (hm : (cyclicTileSet d.1 d.2).card≤J*q) :
    (assemble (integerTile d) H (R*q)).length≤volumeCap H R J L := by
  have hr := (Size.integerTile_cubeCount_sharp d hQ).trans (Nat.mul_le_mul_left _ hm)
  have hlen := SlotAssembly.length_le _ (valid H) (integerTile d) (railHeight (R*q))
    (countCap H) (length_le H)
  have he : (integerTile d).dedup.length=Size.cubeCount (integerTile d) := by rw [←List.card_toFinset]; rfl
  rw [he] at hlen
  apply hlen.trans
  unfold volumeCap
  refine Nat.mul_le_mul (hr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq))) ?_
  dsimp only [shellCap,railHeight]
  gcongr

def reservedVolumeCap (M : ℕ) (H : ℕ → ℕ) (R J L : ℕ) : ℕ :=
  let a := countCapAt M H
  let B := railHeight (3*R+1)
  Size.mssPieceCap*(J*L)*(216*(4*a+7*(B+2)+1)*(4*a+1))

theorem reservedVolumeCap_mono {M R J L L' : ℕ} {H : ℕ → ℕ} (h : L ≤ L') :
    reservedVolumeCap M H R J L ≤ reservedVolumeCap M H R J L' := by
  unfold reservedVolumeCap
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

def reservedVolumeCapWith (W H : ℕ → ℕ) (R J L : ℕ) : ℕ :=
  let a := countCapWith W H
  let B := railHeight (3*R+1)
  Size.mssPieceCap*(J*L)*(216*(4*a+7*(B+2)+1)*(4*a+1))

theorem reservedVolumeCapWith_mono {R J L L' : ℕ} {W H : ℕ → ℕ} (h : L ≤ L') :
    reservedVolumeCapWith W H R J L ≤ reservedVolumeCapWith W H R J L' := by
  unfold reservedVolumeCapWith
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

def compactVolumeCap (M : ℕ) (H : ℕ → ℕ) (R J L : ℕ) : ℕ :=
  let a := compactCountCap M H
  let B := railHeight (3*R+1)
  Size.mssPieceCap*(J*L)*(162*(4*a+2*(B+2)+1)*(2*a+1))

theorem compactVolumeCap_mono {M : ℕ} {H : ℕ → ℕ} {R J L L' : ℕ} (h : L ≤ L') :
    compactVolumeCap M H R J L ≤ compactVolumeCap M H R J L' :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

def shearVolumeCap (H : ℕ → ℕ) (R J L : ℕ) : ℕ :=
  let a := shearCountCap 35 H
  let B := railHeight (4*R+1)
  Size.mssPieceCap*(J*L)*(48*(4*a+B+3)*(2*a+2))

theorem shearVolumeCap_mono {R J L L' : ℕ} {H : ℕ → ℕ} (h : L ≤ L') :
    shearVolumeCap H R J L ≤ shearVolumeCap H R J L' :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

def rectangularVolumeCap (H : ℕ → ℕ) (R J L : ℕ) : ℕ :=
  let a := Rails.RectangularStrips.tightCountCap H
  let B := 3*(4*R+1)+401
  45*(J*L)*Rails.Thin.bestCap a B

theorem rectangularVolumeCap_mono {H : ℕ → ℕ} {R J L L' : ℕ} (h : L ≤ L') :
    rectangularVolumeCap H R J L ≤ rectangularVolumeCap H R J L' :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

theorem rectangularVolumeCap_le (H : ℕ → ℕ) (R J L : ℕ) :
    rectangularVolumeCap H R J L ≤ shearVolumeCap H R J L := by
  have ha := (Rails.RectangularStrips.tightCountCap_le H).trans (Rails.RectangularStrips.countCap_le H)
  have hp : 0 < Rails.RectangularStrips.tightCountCap H := by
    unfold Rails.RectangularStrips.tightCountCap
    omega
  have hb : 3*(4*R+1)+401 ≤ railHeight (4*R+1) := by
    unfold railHeight
    omega
  have hm : 45 ≤ Size.mssPieceCap := by decide
  unfold rectangularVolumeCap shearVolumeCap
  dsimp only
  apply (Nat.mul_le_mul_left _ (min_le_left ..)).trans
  unfold Rails.Thin.twoBandCap
  apply (Nat.mul_le_mul_left _
    (Rails.SlotAssembly.twoLayerCap_le _ _ hp)).trans
  gcongr

def reservedSlotVolumeCap (M : ℕ) (H : ℕ → ℕ) (R J L : ℕ) : ℕ :=
  min (reservedVolumeCapWith (narrowWidth M) H R J L) (compactVolumeCap M H R J L)

theorem shearVolumeCap_le (H : ℕ → ℕ) (R J L : ℕ) :
    shearVolumeCap H R J L ≤ reservedSlotVolumeCap 35 H R J L := by
  let a := shearCountCap 35 H
  let A := compactCountCap 35 H
  let A' := countCapWith (narrowWidth 35) H
  let B := railHeight (4*R+1)
  let C := railHeight (3*R+1)
  have hB : B ≤ 2*C := by unfold B C railHeight; omega
  have hA : 3*a ≤ 5*A := shearCount_le_compact H
  have hA' : 3*a≤5*A' := shearCount_le_narrow H
  unfold shearVolumeCap reservedSlotVolumeCap reservedVolumeCapWith compactVolumeCap
  apply le_min
  · apply Nat.mul_le_mul_left
    have hx : 3*(4*a+B+3) ≤ 5*(4*A'+7*(C+2)+1) := by omega
    have hy : 48*(2*a+2) ≤ 96*(4*A'+1) := by omega
    have hbound : 3*(48*(4*a+B+3)*(2*a+2)) ≤ 3*(216*(4*A'+7*(C+2)+1)*(4*A'+1)) := by
      calc
        _ = (3*(4*a+B+3))*(48*(2*a+2)) := by ring
        _ ≤ (5*(4*A'+7*(C+2)+1))*(96*(4*A'+1)) := Nat.mul_le_mul hx hy
        _ ≤ _ := by
          have h₀ := Nat.mul_le_mul_right ((4*A'+7*(C+2)+1)*(4*A'+1)) (by decide : 5*96≤3*216)
          simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h₀
    exact Nat.le_of_mul_le_mul_left hbound (by decide)
  · apply Nat.mul_le_mul_left
    have hx : 3*(4*a+B+3) ≤ 5*(4*A+2*(C+2)+1) := by omega
    have hy : 48*(2*a+2) ≤ 96*(2*A+1) := by omega
    have hm := Nat.mul_le_mul hx hy
    have hbound : 3*(48*(4*a+B+3)*(2*a+2)) ≤ 3*(162*(4*A+2*(C+2)+1)*(2*A+1)) := by
      calc
        _ = (3*(4*a+B+3))*(48*(2*a+2)) := by ring
        _ ≤ (5*(4*A+2*(C+2)+1))*(96*(2*A+1)) := hm
        _ ≤ _ := by
          have h₀ := Nat.mul_le_mul_right ((4*A+2*(C+2)+1)*(2*A+1)) (by decide : 5*96≤3*162)
          simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h₀
    exact Nat.le_of_mul_le_mul_left hbound (by decide)

theorem narrowVolumeCap_le (M : ℕ) (H : ℕ → ℕ) (R J L : ℕ) :
    reservedVolumeCapWith (narrowWidth M) H R J L ≤ reservedVolumeCap M H R J L := by
  have h : countCapWith (narrowWidth M) H ≤ countCapAt M H := by
    unfold countCapAt countCapWith
    generalize List.range 17 = xs
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      simp only [List.map_cons,List.sum_cons]
      refine Nat.add_le_add ?_ ih
      gcongr
      exact narrowWidth_le M s
  unfold reservedVolumeCapWith reservedVolumeCap
  dsimp only
  gcongr

theorem reservedVolumeWith (d : CyclicTileData) (hQ : 0<d.1) (W H : ℕ → ℕ)
    (R J q L : ℕ) (hq : q≤L) (hm : (cyclicTileSet d.1 d.2).card≤J*q) :
    (SlotAssembly.assemble (integerTile d) (slotsWith W H) (railHeight (3*R+1))).length≤
      reservedVolumeCapWith W H R J L := by
  have hr := (Size.integerTile_cubeCount_sharp d hQ).trans (Nat.mul_le_mul_left _ hm)
  have hlen := SlotAssembly.length_le _ (validWith W H) (integerTile d) (railHeight (3*R+1))
    (countCapWith W H) (length_leWith W H)
  have he : (integerTile d).dedup.length=Size.cubeCount (integerTile d) := by rw [←List.card_toFinset]; rfl
  rw [he] at hlen
  exact hlen.trans (Nat.mul_le_mul_right _
    (hr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq))))

theorem reservedVolume (d : CyclicTileData) (hQ : 0<d.1) (M : ℕ) (H : ℕ → ℕ)
    (R J q L : ℕ) (hq : q≤L) (hm : (cyclicTileSet d.1 d.2).card≤J*q) :
    (SlotAssembly.assemble (integerTile d) (slotsAt M H) (railHeight (3*R+1))).length≤
      reservedVolumeCap M H R J L :=
  reservedVolumeWith d hQ (widthAt M) H R J q L hq hm

theorem reservedVolumeCap_le (H R J L : ℕ) (hR : 0<R) (hL : 4≤L) :
    reservedVolumeCap 175 (fun _ => H) R J L≤volumeCap H R J L := by
  unfold reservedVolumeCap volumeCap shellCap
  dsimp only
  rw [countCapAt_uniform]
  have hu : 3*R+1≤R*L := by
    have hm := Nat.mul_le_mul_left R hL
    omega
  unfold railHeight
  gcongr

theorem shellCap_coarse (H U : ℕ) (hH : 175≤H) :
    shellCap H U≤(549072*8003^4)*H^2*max (H^2) U := by
  let A := 4000*H+2003
  let B := max (A^2) (4000*max (H^2) U+2003)
  have ha : countCap H≤10*A^2 := by
    unfold countCap
    dsimp [A]
    nlinarith
  have hB : 1≤B := by dsimp [B]; omega
  have hB' : A^2≤B := le_max_left _ _
  have hU : railHeight U≤B := by unfold railHeight; dsimp [B]; omega
  have hx : 4*countCap H+7*(railHeight U+2)+1≤62*B := by omega
  have hy : 4*countCap H+1≤41*A^2 := by dsimp [A] at *; nlinarith
  have hA : A≤8003*H := by dsimp [A]; omega
  have hB'' : B≤8003^2*max (H^2) U := by
    dsimp [B]
    apply max_le
    · have hh : A^2≤(8003*H)^2 := Nat.pow_le_pow_left hA _
      have hh' := Nat.mul_le_mul_left (8003^2) (le_max_left (H^2) U)
      simpa [mul_pow] using hh.trans (by simpa [mul_pow] using hh')
    · have hh : 1≤max (H^2) U := (by nlinarith : 1≤H^2).trans (le_max_left _ _)
      omega
  calc
    _ ≤ 216*(62*B)*(41*A^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hy
    _ = 549072*A^2*B := by ring
    _ ≤ _ := by
      have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 549072 (Nat.pow_le_pow_left hA 2)) hB''
      convert hh using 1 <;> ring

theorem volumeCap_coarse (H R J L : ℕ) (hH : 175≤H) :
    volumeCap H R J L≤
      (2^24*(J*L))*(549072*8003^4)*H^2*max (H^2) (R*L) := by
  unfold volumeCap
  calc
    _ ≤ (2^24*(J*L))*((549072*8003^4)*H^2*max (H^2) (R*L)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (shellCap_coarse _ _ hH)
    _ = _ := by ring

end
end TranslationTiling.Compiler.StripLift

namespace TranslationTiling.FiniteCompiler
open scoped BigOperators
noncomputable section
variable [SeedFrame] {T : System} [AlphabetFamily T] (E : EncodingParameters T)

theorem inputOrder_eq_div : inputOrder E = E.cyclicOrder / MassSize.mass E := by
  have hmass : 0 < MassSize.mass E := by
    unfold MassSize.mass D
    exact Nat.mul_pos (pow_pos (NeZero.pos _) _) (Finset.prod_pos fun i _ =>
      Nat.mul_pos (E.r_pos i) (Nat.mul_pos (E.a_pos i) (E.b_pos i)))
  have he : E.cyclicOrder = inputOrder E * MassSize.mass E := by
    simp only [inputOrder,MassSize.mass,D,EncodingParameters.cyclicOrder,EncodingParameters.blockModulus]
    rw [mul_left_comm,←Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [he,Nat.mul_div_cancel _ hmass]

end
end TranslationTiling.FiniteCompiler
