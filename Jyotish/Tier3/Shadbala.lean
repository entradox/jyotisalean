import Jyotish.Core

/-!
# Jyotish.Tier3.Shadbala

Fixed-point integer Virupa Shadbala components for the seven classical planets (`SaptaGraha`):
- Uchcha Bala (exaltation strength, 0–60 virupas)
- Dig Bala (directional strength, 0–60 virupas, whole-sign house distance)
- Naisargika Bala (natural strength, fixed-point centi-virupas)
- Classical minimum required Shadbala thresholds (in virupas)
- Core Shadbala aggregate (Uchcha + Dig + Naisargika)
-/

namespace Jyotish

/-- Deep exaltation longitude (Paramochcha) in arcseconds (`Fin 1296000`). -/
def exaltationPointArcsec (g : SaptaGraha) : Arcsec :=
  match g with
  | .sun     => ⟨36000, by omega⟩
  | .moon    => ⟨118800, by omega⟩
  | .mars    => ⟨1072800, by omega⟩
  | .mercury => ⟨594000, by omega⟩
  | .jupiter => ⟨342000, by omega⟩
  | .venus   => ⟨1285200, by omega⟩
  | .saturn  => ⟨720000, by omega⟩

/-- Deep debilitation longitude (Paramanicha), 180° opposite the exaltation point. -/
def debilitationPointArcsec (g : SaptaGraha) : Arcsec :=
  ⟨((exaltationPointArcsec g).val + 648000) % 1296000, by omega⟩

/-- Uchcha Bala (exaltation strength) in integer virupas (0 to 60). -/
def uchchaBalaVirupa (g : SaptaGraha) (lon : Arcsec) : Nat :=
  angDist lon (debilitationPointArcsec g) / 10800

theorem uchchaBala_le_60 (g : SaptaGraha) (lon : Arcsec) :
    uchchaBalaVirupa g lon ≤ 60 := by
  unfold uchchaBalaVirupa
  have h := @angDist_le_half lon (debilitationPointArcsec g)
  omega

theorem uchchaBala_at_exaltation (g : SaptaGraha) :
    uchchaBalaVirupa g (exaltationPointArcsec g) = 60 := by
  cases g <;> decide

theorem uchchaBala_at_debilitation (g : SaptaGraha) :
    uchchaBalaVirupa g (debilitationPointArcsec g) = 0 := by
  cases g <;> decide

/-- Zero-strength house (0-indexed `Fin 12`) for Dig Bala. -/
def digBalaZeroHouse (g : SaptaGraha) : Fin 12 :=
  match g with
  | .sun     => ⟨3, by omega⟩
  | .moon    => ⟨9, by omega⟩
  | .mars    => ⟨3, by omega⟩
  | .mercury => ⟨6, by omega⟩
  | .jupiter => ⟨6, by omega⟩
  | .venus   => ⟨9, by omega⟩
  | .saturn  => ⟨0, by omega⟩

/-- Dig Bala (directional strength) in integer virupas (0 to 60) via whole-sign house distance. -/
def digBalaVirupa (g : SaptaGraha) (lagna planetSign : Rashi) : Nat :=
  let h := (houseFrom lagna planetSign).val
  let z := (digBalaZeroHouse g).val
  let diff := (h + 12 - z) % 12
  let steps := if diff ≤ 6 then diff else 12 - diff
  steps * 10

theorem digBala_le_60 (g : SaptaGraha) (lagna planetSign : Rashi) :
    digBalaVirupa g lagna planetSign ≤ 60 := by
  unfold digBalaVirupa
  dsimp only
  split <;> omega

theorem digBala_at_zero_house (g : SaptaGraha) (lagna planetSign : Rashi)
    (h : houseFrom lagna planetSign = digBalaZeroHouse g) :
    digBalaVirupa g lagna planetSign = 0 := by
  unfold digBalaVirupa
  rw [h]
  dsimp only
  split <;> omega

/-- Naisargika Bala (natural strength) scaled to centi-virupas (100 = 1 virupa). -/
def naisargikaBalaCentiVirupa (g : SaptaGraha) : Nat :=
  match g with
  | .sun     => 6000
  | .moon    => 5143
  | .venus   => 4286
  | .jupiter => 3429
  | .mercury => 2571
  | .mars    => 1714
  | .saturn  => 857

theorem naisargika_strict_hierarchy :
    naisargikaBalaCentiVirupa .sun > naisargikaBalaCentiVirupa .moon ∧
    naisargikaBalaCentiVirupa .moon > naisargikaBalaCentiVirupa .venus ∧
    naisargikaBalaCentiVirupa .venus > naisargikaBalaCentiVirupa .jupiter ∧
    naisargikaBalaCentiVirupa .jupiter > naisargikaBalaCentiVirupa .mercury ∧
    naisargikaBalaCentiVirupa .mercury > naisargikaBalaCentiVirupa .mars ∧
    naisargikaBalaCentiVirupa .mars > naisargikaBalaCentiVirupa .saturn ∧
    naisargikaBalaCentiVirupa .saturn > 0 := by
  decide

theorem naisargika_le_6000 (g : SaptaGraha) :
    naisargikaBalaCentiVirupa g ≤ 6000 := by
  cases g <;> decide

/-- Minimum required total Shadbala strength in virupas (BPHS). -/
def shadbalaRequiredVirupa (g : SaptaGraha) : Nat :=
  match g with
  | .sun     => 390
  | .moon    => 360
  | .mars    => 300
  | .mercury => 420
  | .jupiter => 390
  | .venus   => 330
  | .saturn  => 300

theorem shadbalaRequired_ge_300 (g : SaptaGraha) :
    300 ≤ shadbalaRequiredVirupa g := by
  cases g <;> decide

/-- Core Shadbala sum (Uchcha + Dig + Naisargika) in integer virupas. -/
def coreShadbalaVirupa (s : EphemerisSnapshot) (g : SaptaGraha) : Nat :=
  uchchaBalaVirupa g (s.lon g.toGraha) +
  digBalaVirupa g (rashiOf s.ascendant) (rashiOf (s.lon g.toGraha)) +
  naisargikaBalaCentiVirupa g / 100

theorem coreShadbala_le_180 (s : EphemerisSnapshot) (g : SaptaGraha) :
    coreShadbalaVirupa s g ≤ 180 := by
  unfold coreShadbalaVirupa
  have h1 := uchchaBala_le_60 g (s.lon g.toGraha)
  have h2 := digBala_le_60 g (rashiOf s.ascendant) (rashiOf (s.lon g.toGraha))
  have h3 := naisargika_le_6000 g
  omega

theorem coreShadbala_ge_8 (s : EphemerisSnapshot) (g : SaptaGraha) :
    8 ≤ coreShadbalaVirupa s g := by
  unfold coreShadbalaVirupa
  have h : 8 ≤ naisargikaBalaCentiVirupa g / 100 := by cases g <;> decide
  omega

end Jyotish
