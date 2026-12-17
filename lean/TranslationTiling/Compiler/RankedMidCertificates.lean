import TranslationTiling.Compiler.RankedMidBound

namespace TranslationTiling.Compiler.Size

def start (b i : ℕ) : ℕ := (64+i)*2^(b-6)
def maxDigits (b i : ℕ) : ℕ :=
  ((start b (i+1)+2)/2+4*(b+2)+13+25)/26

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private theorem midCertificate10 : ∀ i : Fin 64,
    let L := start 10 i.val
    let K := maxDigits 10 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (10^4))) := by
  decide +kernel

private theorem midCertificate11 : ∀ i : Fin 64,
    let L := start 11 i.val
    let K := maxDigits 11 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (11^4))) := by
  decide +kernel

private theorem midCertificate12 : ∀ i : Fin 64,
    let L := start 12 i.val
    let K := maxDigits 12 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (12^4))) := by
  decide +kernel

private theorem midCertificate13 : ∀ i : Fin 64,
    let L := start 13 i.val
    let K := maxDigits 13 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (13^4))) := by
  decide +kernel

private theorem midCertificate14 : ∀ i : Fin 64,
    let L := start 14 i.val
    let K := maxDigits 14 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (14^4))) := by
  decide +kernel

private theorem midCertificate15 : ∀ i : Fin 64,
    let L := start 15 i.val
    let K := maxDigits 15 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (15^4))) := by
  decide +kernel

private theorem midCertificate16 : ∀ i : Fin 64,
    let L := start 16 i.val
    let K := maxDigits 16 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (16^4))) := by
  decide +kernel

private theorem midCertificate17 : ∀ i : Fin 64,
    let L := start 17 i.val
    let K := maxDigits 17 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (17^4))) := by
  decide +kernel

private theorem midCertificate18 : ∀ i : Fin 64,
    let L := start 18 i.val
    let K := maxDigits 18 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (18^4))) := by
  decide +kernel

private theorem midCertificate19 : ∀ i : Fin 64,
    let L := start 19 i.val
    let K := maxDigits 19 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (19^4))) := by
  decide +kernel

private theorem midCertificate20 : ∀ i : Fin 64,
    let L := start 20 i.val
    let K := maxDigits 20 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (20^4))) := by
  decide +kernel

private theorem midCertificate21 : ∀ i : Fin 64,
    let L := start 21 i.val
    let K := maxDigits 21 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (21^4))) := by
  decide +kernel

private theorem midCertificate22 : ∀ i : Fin 64,
    let L := start 22 i.val
    let K := maxDigits 22 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (22^4))) := by
  decide +kernel

private theorem midCertificate23 : ∀ i : Fin 64,
    let L := start 23 i.val
    let K := maxDigits 23 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (23^4))) := by
  decide +kernel

private theorem midCertificate24 : ∀ i : Fin 64,
    let L := start 24 i.val
    let K := maxDigits 24 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (24^4))) := by
  decide +kernel

private theorem midCertificate25 : ∀ i : Fin 64,
    let L := start 25 i.val
    let K := maxDigits 25 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (25^4))) := by
  decide +kernel

private theorem midCertificate26 : ∀ i : Fin 64,
    let L := start 26 i.val
    let K := maxDigits 26 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (26^4))) := by
  decide +kernel

private theorem midCertificate27 : ∀ i : Fin 64,
    let L := start 27 i.val
    let K := maxDigits 27 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (27^4))) := by
  decide +kernel

private theorem midCertificate28 : ∀ i : Fin 64,
    let L := start 28 i.val
    let K := maxDigits 28 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (28^4))) := by
  decide +kernel

private theorem midCertificate29 : ∀ i : Fin 64,
    let L := start 29 i.val
    let K := maxDigits 29 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (29^4))) := by
  decide +kernel

private theorem midCertificate30 : ∀ i : Fin 64,
    let L := start 30 i.val
    let K := maxDigits 30 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (30^4))) := by
  decide +kernel

private theorem midCertificate31 : ∀ i : Fin 64,
    let L := start 31 i.val
    let K := maxDigits 31 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (31^4))) := by
  decide +kernel

private theorem midCertificate32 : ∀ i : Fin 64,
    let L := start 32 i.val
    let K := maxDigits 32 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (32^4))) := by
  decide +kernel

private theorem midCertificate33 : ∀ i : Fin 64,
    let L := start 33 i.val
    let K := maxDigits 33 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (33^4))) := by
  decide +kernel

private theorem midCertificate34 : ∀ i : Fin 64,
    let L := start 34 i.val
    let K := maxDigits 34 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (34^4))) := by
  decide +kernel

private theorem midCertificate35 : ∀ i : Fin 64,
    let L := start 35 i.val
    let K := maxDigits 35 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (35^4))) := by
  decide +kernel

private theorem midCertificate36 : ∀ i : Fin 64,
    let L := start 36 i.val
    let K := maxDigits 36 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (36^4))) := by
  decide +kernel

private theorem midCertificate37 : ∀ i : Fin 64,
    let L := start 37 i.val
    let K := maxDigits 37 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (37^4))) := by
  decide +kernel

private theorem midCertificate38 : ∀ i : Fin 64,
    let L := start 38 i.val
    let K := maxDigits 38 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (38^4))) := by
  decide +kernel

private theorem midCertificate39 : ∀ i : Fin 64,
    let L := start 39 i.val
    let K := maxDigits 39 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (39^4))) := by
  decide +kernel

private theorem midCertificate40 : ∀ i : Fin 64,
    let L := start 40 i.val
    let K := maxDigits 40 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (40^4))) := by
  decide +kernel

private theorem midCertificate41 : ∀ i : Fin 64,
    let L := start 41 i.val
    let K := maxDigits 41 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (41^4))) := by
  decide +kernel

private theorem midCertificate42 : ∀ i : Fin 64,
    let L := start 42 i.val
    let K := maxDigits 42 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (42^4))) := by
  decide +kernel

private theorem midCertificate43 : ∀ i : Fin 64,
    let L := start 43 i.val
    let K := maxDigits 43 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (43^4))) := by
  decide +kernel

private theorem midCertificate44 : ∀ i : Fin 64,
    let L := start 44 i.val
    let K := maxDigits 44 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (44^4))) := by
  decide +kernel

private theorem midCertificate45 : ∀ i : Fin 64,
    let L := start 45 i.val
    let K := maxDigits 45 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (45^4))) := by
  decide +kernel

private theorem midCertificate46 : ∀ i : Fin 64,
    let L := start 46 i.val
    let K := maxDigits 46 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (46^4))) := by
  decide +kernel

private theorem midCertificate47 : ∀ i : Fin 64,
    let L := start 47 i.val
    let K := maxDigits 47 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (47^4))) := by
  decide +kernel

private theorem midCertificate48 : ∀ i : Fin 64,
    let L := start 48 i.val
    let K := maxDigits 48 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (48^4))) := by
  decide +kernel

private theorem midCertificate49 : ∀ i : Fin 64,
    let L := start 49 i.val
    let K := maxDigits 49 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (49^4))) := by
  decide +kernel

private theorem midCertificate50 : ∀ i : Fin 64,
    let L := start 50 i.val
    let K := maxDigits 50 i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 (50^4))) := by
  decide +kernel

theorem midCertificate (b : Fin 41) (i : Fin 64) :
    let L := start (b.val+10) i.val
    let K := maxDigits (b.val+10) i.val
    4000000*midExponent K ≤ 4000000*537 + L*
      (4000000*88+2303623*(Nat.log 2 (L^4)+Nat.log 2 ((b.val+10)^4))) := by
  fin_cases b
  · exact midCertificate10 i
  · exact midCertificate11 i
  · exact midCertificate12 i
  · exact midCertificate13 i
  · exact midCertificate14 i
  · exact midCertificate15 i
  · exact midCertificate16 i
  · exact midCertificate17 i
  · exact midCertificate18 i
  · exact midCertificate19 i
  · exact midCertificate20 i
  · exact midCertificate21 i
  · exact midCertificate22 i
  · exact midCertificate23 i
  · exact midCertificate24 i
  · exact midCertificate25 i
  · exact midCertificate26 i
  · exact midCertificate27 i
  · exact midCertificate28 i
  · exact midCertificate29 i
  · exact midCertificate30 i
  · exact midCertificate31 i
  · exact midCertificate32 i
  · exact midCertificate33 i
  · exact midCertificate34 i
  · exact midCertificate35 i
  · exact midCertificate36 i
  · exact midCertificate37 i
  · exact midCertificate38 i
  · exact midCertificate39 i
  · exact midCertificate40 i
  · exact midCertificate41 i
  · exact midCertificate42 i
  · exact midCertificate43 i
  · exact midCertificate44 i
  · exact midCertificate45 i
  · exact midCertificate46 i
  · exact midCertificate47 i
  · exact midCertificate48 i
  · exact midCertificate49 i
  · exact midCertificate50 i

end TranslationTiling.Compiler.Size
