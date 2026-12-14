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

structure GrahaCert where
  graha       : Graha
  lonArcsec   : Nat
  d1Rashi     : Rashi
  d9Rashi     : Rashi
  houseFromLg : House
  nakshatra   : Nakshatra
  pada        : Pada
  dignity     : Dignity
  combust     : Bool
  retrograde  : Bool
  rashiStable : StabilityStatus
  d9Stable    : StabilityStatus
  deriving DecidableEq, Repr

structure ChartCertificate where
  chartId        : String
  snapshotValid  : Bool
  lagnaD1        : Rashi
  lagnaD9        : Rashi
  lagnaNak       : Nakshatra
  lagnaPada      : Pada
  grahas         : List GrahaCert
  savByRashi     : List Nat
  savSum         : Nat
  birthDashaLord : Graha
  birthBalTicks  : Nat
  ruleOutcomes   : List RuleOutcome
  activeRuleIds  : List RuleId
  cancelledIds   : List RuleId
  deriving DecidableEq, Repr

def defaultDeltaArcsec : Nat := 60

def certifyGraha (prof : TraditionProfile) (s : EphemerisSnapshot) (g : Graha) : GrahaCert :=
  let b := s.body g
  { graha := g, lonArcsec := b.lon.val, d1Rashi := rashiOf b.lon, d9Rashi := vargaD9 b.lon
  , houseFromLg := grahaHouseFromLagna s g, nakshatra := nakshatraOf b.lon, pada := padaOf b.lon
  , dignity := dignityOf prof g b.lon, combust := isCombust prof g s.sun.lon b
  , retrograde := b.isRetrograde
  , rashiStable := checkRashiStability g.name b.lon defaultDeltaArcsec
  , d9Stable := checkD9Stability g.name b.lon defaultDeltaArcsec }

def certifyChart (prof : TraditionProfile) (s : EphemerisSnapshot) : ChartCertificate :=
  let outcomes := evalRuleSet canonicalYogaRules prof s
  let savList := (List.finRange 12).map (savBindu s)
  let lordIdx := birthNakshatraLordIdx s.moon.lon
  { chartId := s.chartId, snapshotValid := s.isValid
  , lagnaD1 := rashiOf s.ascendant, lagnaD9 := vargaD9 s.ascendant
  , lagnaNak := nakshatraOf s.ascendant, lagnaPada := padaOf s.ascendant
  , grahas := allGrahas.map (certifyGraha prof s), savByRashi := savList, savSum := savTotal s
  , birthDashaLord := dashaLordAt lordIdx, birthBalTicks := birthBalanceTicks s.moon.lon
  , ruleOutcomes := outcomes
  , activeRuleIds := (outcomes.filter (fun o => o.status == .active)).map (·.id)
  , cancelledIds := (outcomes.filter (fun o => o.status == .cancelled)).map (·.id) }

theorem certifyChart_sav_337 (prof : TraditionProfile) (s : EphemerisSnapshot) :
    (certifyChart prof s).savSum = 337 := by
  unfold certifyChart; exact sav_total_always_337 s

theorem certifyChart_grahas_count_9 (prof : TraditionProfile) (s : EphemerisSnapshot) :
    (certifyChart prof s).grahas.length = 9 := by
  simp [certifyChart, allGrahas]

theorem certifyChart_sav_buckets_12 (prof : TraditionProfile) (s : EphemerisSnapshot) :
    (certifyChart prof s).savByRashi.length = 12 := by
  simp [certifyChart]

end Jyotish
