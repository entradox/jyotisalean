import Jyotish.Core
import Jyotish.Tier1.Dignity
import Jyotish.Tier1.Ashtakavarga
import Jyotish.Tier2.RuleEngine
import Jyotish.Tier2.Yogas
import Jyotish.Campaign.Stellium1962

namespace Jyotish

inductive Claim where
  | grahaInRashi   (g : Graha) (r : Rashi)
  | grahaDignity   (g : Graha) (d : Dignity)
  | grahaCombust   (g : Graha) (c : Bool)
  | savTotalEq     (n : Nat)
  | ruleActive     (id : RuleId)
  | ruleCancelled  (id : RuleId)
  deriving DecidableEq, Repr

def verifyClaim (prof : TraditionProfile) (s : EphemerisSnapshot) : Claim → Bool
  | .grahaInRashi g r  => rashiOf (s.lon g) == r
  | .grahaDignity g d  => dignityOf prof g (s.lon g) == d
  | .grahaCombust g c  => isCombust prof g s.sun.lon (s.body g) == c
  | .savTotalEq n      => savTotal s == n
  | .ruleActive rid    => lookupRuleStatus canonicalYogaRules prof s rid == some .active
  | .ruleCancelled rid => lookupRuleStatus canonicalYogaRules prof s rid == some .cancelled

theorem reject_tampered_sav_ne_337 (prof : TraditionProfile) (s : EphemerisSnapshot)
    (n : Nat) (hne : n ≠ 337) :
    verifyClaim prof s (.savTotalEq n) = false := by
  simp [verifyClaim, sav_total_always_337 s]
  omega

theorem reject_jyotishganit017_moon_cancer_claim (s : EphemerisSnapshot)
    (hCancer : rashiOf s.moon.lon = ⟨3, by decide⟩) :
    verifyClaim anagataProfile s (.grahaDignity .moon .moolatrikona) = false := by
  have h := (bphs_3_51_moon_cancer_override s.moon.lon hCancer).1
  simp [verifyClaim, EphemerisSnapshot.lon, EphemerisSnapshot.body, h]

theorem reject_tampered_1962_mars_aries :
    verifyClaim anagataProfile stellium1962 (.grahaInRashi .mars ⟨0, by decide⟩) = false := by decide

theorem reject_tampered_1962_jupiter_exalted :
    verifyClaim anagataProfile stellium1962 (.grahaDignity .jupiter .exalted) = false := by decide

theorem reject_hallucinated_1962_mangal_dosha_active :
    verifyClaim anagataProfile stellium1962 (.ruleActive "MANGAL_DOSHA") = false := by decide

theorem reject_hallucinated_1962_jupiter_debil_active :
    verifyClaim anagataProfile stellium1962 (.ruleActive "JUPITER_DEBILITATED") = false := by decide

theorem accept_1962_mangal_dosha_cancelled :
    verifyClaim anagataProfile stellium1962 (.ruleCancelled "MANGAL_DOSHA") = true := by decide

theorem accept_1962_ruchaka_active :
    verifyClaim anagataProfile stellium1962 (.ruleActive "RUCHAKA") = true := by decide

end Jyotish
