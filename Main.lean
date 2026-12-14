import Jyotish

open Jyotish

private def escJson (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

private def qStr (s : String) : String := "\"" ++ escJson s ++ "\""
private def boolJson (b : Bool) : String := if b then "true" else "false"

private def dignityLabel : Dignity → String
  | .exalted => "exalted" | .moolatrikona => "moolatrikona" | .ownSign => "own_sign"
  | .friendly => "friendly" | .neutral => "neutral" | .enemy => "enemy" | .debilitated => "debilitated"

private def stabilityJson : StabilityStatus → String
  | .certifiedStable margin => s!"\{\"status\":\"certified_stable\",\"marginArcsec\":{margin}}"
  | .boundarySensitive _ _ margin => s!"\{\"status\":\"boundary_sensitive\",\"marginArcsec\":{margin}}"

private def grahaCertJson (gc : GrahaCert) : String :=
  "{" ++
  s!"\"graha\":{qStr gc.graha.name},\"lonArcsec\":{gc.lonArcsec},\"d1Rashi\":{gc.d1Rashi.val}," ++
  s!"\"d1Name\":{qStr (rashiName gc.d1Rashi)},\"d9Rashi\":{gc.d9Rashi.val},\"d9Name\":{qStr (rashiName gc.d9Rashi)}," ++
  s!"\"house\":{gc.houseFromLg.val + 1},\"nakshatra\":{gc.nakshatra.val},\"nakshatraName\":{qStr (nakshatraName gc.nakshatra)}," ++
  s!"\"pada\":{gc.pada.val + 1},\"dignity\":{qStr (dignityLabel gc.dignity)},\"combust\":{boolJson gc.combust}," ++
  s!"\"retrograde\":{boolJson gc.retrograde},\"rashiStability\":{stabilityJson gc.rashiStable},\"d9Stability\":{stabilityJson gc.d9Stable}" ++
  "}"

private def ruleOutcomeJson (o : RuleOutcome) : String :=
  let cList := String.intercalate "," (o.cancelledBy.map qStr)
  "{" ++
  s!"\"id\":{qStr o.id},\"name\":{qStr o.name},\"stratum\":{o.stratum}," ++
  s!"\"citation\":{qStr (o.citation.text ++ " " ++ o.citation.chapter ++ " " ++ o.citation.verse)}," ++
  s!"\"triggered\":{boolJson o.triggered},\"cancelledBy\":[{cList}],\"status\":{qStr o.status.label}" ++
  "}"

private def certJson (c : ChartCertificate) : String :=
  let grahasArr := String.intercalate "," (c.grahas.map grahaCertJson)
  let savArr := String.intercalate "," (c.savByRashi.map toString)
  let rulesArr := String.intercalate "," (c.ruleOutcomes.map ruleOutcomeJson)
  let activeArr := String.intercalate "," (c.activeRuleIds.map qStr)
  let cancelArr := String.intercalate "," (c.cancelledIds.map qStr)
  "{" ++
  s!"\"chartId\":{qStr c.chartId},\"snapshotValid\":{boolJson c.snapshotValid}," ++
  s!"\"lagnaD1\":{c.lagnaD1.val},\"lagnaD1Name\":{qStr (rashiName c.lagnaD1)}," ++
  s!"\"lagnaD9\":{c.lagnaD9.val},\"lagnaD9Name\":{qStr (rashiName c.lagnaD9)}," ++
  s!"\"lagnaNakshatra\":{qStr (nakshatraName c.lagnaNak)},\"lagnaPada\":{c.lagnaPada.val + 1}," ++
  s!"\"birthDashaLord\":{qStr c.birthDashaLord.name},\"birthBalanceTicks\":{c.birthBalTicks}," ++
  s!"\"savTotal\":{c.savSum},\"savByRashi\":[{savArr}],\"activeRules\":[{activeArr}]," ++
  s!"\"cancelledRules\":[{cancelArr}],\"grahas\":[{grahasArr}],\"ruleOutcomes\":[{rulesArr}]" ++
  "}"

private def mkArcsec (n : Nat) : Arcsec := ⟨n % 1296000, Nat.mod_lt _ (by decide)⟩
private def mkBody (n : Nat) : BodyState := ⟨mkArcsec n, 3600, 0⟩

private def challengeJson : String :=
  let cases : List (String × String × Bool × Bool) :=
    [ ("tamper-mars-aries", "Claim: Mars is in Aries on 1962 Stellium", verifyClaim anagataProfile stellium1962 (.grahaInRashi .mars ⟨0, by decide⟩), false)
    , ("tamper-jupiter-exalted", "Claim: Jupiter is Exalted on 1962 Stellium", verifyClaim anagataProfile stellium1962 (.grahaDignity .jupiter .exalted), false)
    , ("hallucination-mangal-dosha-active", "Claim: MANGAL_DOSHA is Active on 1962 Stellium (ignoring exaltation cancellation)", verifyClaim anagataProfile stellium1962 (.ruleActive "MANGAL_DOSHA"), false)
    , ("hallucination-jupiter-debil-active", "Claim: JUPITER_DEBILITATED is Active on 1962 Stellium (ignoring Neecha Bhanga)", verifyClaim anagataProfile stellium1962 (.ruleActive "JUPITER_DEBILITATED"), false)
    , ("tamper-sav-338", "Claim: Sarvashtakavarga total equals 338", verifyClaim anagataProfile stellium1962 (.savTotalEq 338), false)
    , ("accept-ruchaka-active", "Claim: RUCHAKA Mahapurusha Yoga is Active on 1962 Stellium", verifyClaim anagataProfile stellium1962 (.ruleActive "RUCHAKA"), true)
    , ("accept-mangal-dosha-cancelled", "Claim: MANGAL_DOSHA is Cancelled on 1962 Stellium", verifyClaim anagataProfile stellium1962 (.ruleCancelled "MANGAL_DOSHA"), true) ]
  let items := cases.map fun (cid, desc, got, expected) =>
    s!"\{\"id\":{qStr cid},\"claim\":{qStr desc},\"kernelVerdict\":{boolJson got},\"expected\":{boolJson expected},\"passed\":{boolJson (got == expected)}}"
  "[" ++ String.intercalate "," items ++ "]"

def main (args : List String) : IO Unit := do
  match args with
  | ["--check", a, su, mo, ma, me, ju, ve, sa, ra, ke] =>
    let parse (s : String) : Nat := (s.toNat?).getD 0
    let snap : EphemerisSnapshot :=
      { chartId := "cli-check", birthEpochSec := 0, ayanamsaArcsec := 85000
      , ascendant := mkArcsec (parse a), sun := mkBody (parse su), moon := mkBody (parse mo)
      , mars := mkBody (parse ma), mercury := mkBody (parse me), jupiter := mkBody (parse ju)
      , venus := mkBody (parse ve), saturn := mkBody (parse sa), rahu := mkBody (parse ra), ketu := mkBody (parse ke) }
    IO.println ("{\"anagata\":" ++ certJson (certifyChart anagataProfile snap) ++ ",\"jyotishganit017\":" ++ certJson (certifyChart jyotishganit017Profile snap) ++ "}")
  | _ =>
    let certs := String.intercalate "," ([stellium1962, exampleDelhi1990, exampleAtlanta2000].map (fun s => certJson (certifyChart anagataProfile s)))
    IO.println ("{\"tool\":\"jyotish-cert\",\"leanVersion\":\"4.24.0\",\"profile\":\"anagataProfile\",\"charts\":[" ++ certs ++ "],\"challenges\":" ++ challengeJson ++ "}")
