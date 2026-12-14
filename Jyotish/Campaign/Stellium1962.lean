import Jyotish.Core
import Jyotish.Tier1.Varga
import Jyotish.Tier1.Nakshatra
import Jyotish.Tier1.Stability
import Jyotish.Tier1.Dignity
import Jyotish.Tier1.Ashtakavarga
import Jyotish.Tier1.Dasha
import Jyotish.Tier2.RuleEngine
import Jyotish.Tier2.Yogas

namespace Jyotish

def dms (d m s : Nat) (h : d * 3600 + m * 60 + s < 1296000 := by decide) : Arcsec :=
  ⟨d * 3600 + m * 60 + s, h⟩

def stellium1962 : EphemerisSnapshot :=
  { chartId := "1962-02-05-delhi-stellium"
  , birthEpochSec := -249436042
  , ayanamsaArcsec := 83982
  , ascendant := dms 288 14 10
  , sun := ⟨dms 292 22 45, 3648, 0⟩
  , moon := ⟨dms 291 55 12, 49320, -210⟩
  , mars := ⟨dms 282 18 30, 2790, -3420⟩
  , mercury := ⟨dms 294 05 20, -4120, 9450⟩
  , jupiter := ⟨dms 294 52 15, 810, -2340⟩
  , venus := ⟨dms 293 48 10, 4510, -4180⟩
  , saturn := ⟨dms 280 54 05, 420, -2250⟩
  , rahu := ⟨dms 114 35 18, -191, 0⟩
  , ketu := ⟨dms 294 35 18, -191, 0⟩ }

def exampleDelhi1990 : EphemerisSnapshot :=
  { chartId := "1990-05-15-delhi"
  , birthEpochSec := 642740400
  , ayanamsaArcsec := 85392
  , ascendant := dms 68 12 30
  , sun := ⟨dms 30 14 20, 3480, 0⟩
  , moon := ⟨dms 262 45 10, 44280, 1260⟩
  , mars := ⟨dms 326 10 05, 2700, -5400⟩
  , mercury := ⟨dms 18 22 40, 4100, -9000⟩
  , jupiter := ⟨dms 76 18 55, 690, 1440⟩
  , venus := ⟨dms 349 04 12, 4320, -6120⟩
  , saturn := ⟨dms 271 38 44, -120, 1800⟩
  , rahu := ⟨dms 286 41 00, -191, 0⟩
  , ketu := ⟨dms 106 41 00, -191, 0⟩ }

def exampleAtlanta2000 : EphemerisSnapshot :=
  { chartId := "2000-01-01-atlanta"
  , birthEpochSec := 946746000
  , ayanamsaArcsec := 85866
  , ascendant := dms 358 15 00
  , sun := ⟨dms 256 42 18, 3670, 0⟩
  , moon := ⟨dms 199 20 05, 42900, 16500⟩
  , mars := ⟨dms 304 12 30, 2810, -4500⟩
  , mercury := ⟨dms 249 30 45, 5620, -5400⟩
  , jupiter := ⟨dms 1 32 10, 210, -4680⟩
  , venus := ⟨dms 217 48 22, 4450, 5760⟩
  , saturn := ⟨dms 16 25 14, -95, -8280⟩
  , rahu := ⟨dms 100 18 40, -191, 0⟩
  , ketu := ⟨dms 280 18 40, -191, 0⟩ }

theorem stellium1962_valid : stellium1962.isValid = true := by decide
theorem stellium1962_ketu_opposite : stellium1962.ketuOppositeProp := by
  unfold EphemerisSnapshot.ketuOppositeProp; decide

theorem stellium1962_eight_bodies_in_capricorn :
    rashiOf stellium1962.ascendant = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.sun.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.moon.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.mars.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.mercury.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.jupiter.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.venus.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.saturn.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.ketu.lon = ⟨9, by decide⟩ ∧
    rashiOf stellium1962.rahu.lon = ⟨3, by decide⟩ := by decide

theorem stellium1962_total_solar_eclipse_alignment :
    angDist stellium1962.sun.lon stellium1962.moon.lon < 3600 ∧
    angDist stellium1962.sun.lon stellium1962.ketu.lon < 10800 := by decide

theorem stellium1962_dignities :
    dignityOf anagataProfile .mars stellium1962.mars.lon = .exalted ∧
    dignityOf anagataProfile .saturn stellium1962.saturn.lon = .ownSign ∧
    dignityOf anagataProfile .jupiter stellium1962.jupiter.lon = .debilitated := by decide

theorem stellium1962_combustion_audit :
    isCombust anagataProfile .moon stellium1962.sun.lon stellium1962.moon = true ∧
    isCombust anagataProfile .mars stellium1962.sun.lon stellium1962.mars = true ∧
    isCombust anagataProfile .mercury stellium1962.sun.lon stellium1962.mercury = true ∧
    isCombust anagataProfile .jupiter stellium1962.sun.lon stellium1962.jupiter = true ∧
    isCombust anagataProfile .venus stellium1962.sun.lon stellium1962.venus = true ∧
    isCombust anagataProfile .saturn stellium1962.sun.lon stellium1962.saturn = true := by decide

theorem stellium1962_moon_shravana_pada4 :
    nakshatraOf stellium1962.moon.lon = ⟨21, by decide⟩ ∧
    padaOf stellium1962.moon.lon = ⟨3, by decide⟩ := by decide

theorem stellium1962_sav_337 : savTotal stellium1962 = 337 := sav_total_always_337 stellium1962

theorem stellium1962_yogas_active :
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "RUCHAKA" = some .active ∧
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "SHASHA" = some .active ∧
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "GAJAKESARI" = some .active ∧
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "BUDHADITYA" = some .active ∧
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "CHANDRA_MANGALA" = some .active ∧
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "PRAVRAJYA" = some .active := by decide

theorem stellium1962_cancellations_override :
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "JUPITER_DEBILITATED" = some .cancelled ∧
    lookupRuleStatus canonicalYogaRules anagataProfile stellium1962 "MANGAL_DOSHA" = some .cancelled := by decide

theorem exampleDelhi1990_valid : exampleDelhi1990.isValid = true := by decide
theorem exampleAtlanta2000_valid : exampleAtlanta2000.isValid = true := by decide

end Jyotish
