import Jyotish.Core
import Jyotish.Tier1.Dignity
import Jyotish.Tier2.RuleEngine

namespace Jyotish

def isKendra (h : House) : Bool := h.val == 0 || h.val == 3 || h.val == 6 || h.val == 9
def isTrikona (h : House) : Bool := h.val == 0 || h.val == 4 || h.val == 8
def isDusthana (h : House) : Bool := h.val == 5 || h.val == 7 || h.val == 11
def isMangalDoshaHouse (h : House) : Bool :=
  h.val == 0 || h.val == 1 || h.val == 3 || h.val == 6 || h.val == 7 || h.val == 11

def grahaHouseFromLagna (s : EphemerisSnapshot) (g : Graha) : House :=
  houseFrom (rashiOf s.ascendant) (rashiOf (s.lon g))

def grahaHouseFromMoon (s : EphemerisSnapshot) (g : Graha) : House :=
  houseFrom (rashiOf s.moon.lon) (rashiOf (s.lon g))

def isStrongDignity : Dignity → Bool
  | .exalted | .moolatrikona | .ownSign => true | _ => false

def hasMahapurusha (prof : TraditionProfile) (s : EphemerisSnapshot) (g : Graha) : Bool :=
  isKendra (grahaHouseFromLagna s g) && isStrongDignity (dignityOf prof g (s.lon g))

def saptaCountInRashi (s : EphemerisSnapshot) (r : Rashi) : Nat :=
  (allSaptaGrahas.filter (fun sg => rashiOf (s.lon sg.toGraha) == r)).length

def hasPravrajya (s : EphemerisSnapshot) : Bool :=
  (List.finRange 12).any (fun r => saptaCountInRashi s r ≥ 4)

def nonSunSapta : List Graha := [.mars, .mercury, .jupiter, .venus, .saturn]

def hasKemadruma (s : EphemerisSnapshot) : Bool :=
  nonSunSapta.all fun g =>
    let h := grahaHouseFromMoon s g
    h.val != 1 && h.val != 11

def hasKemadrumaBhanga (s : EphemerisSnapshot) : Bool :=
  nonSunSapta.any fun g =>
    isKendra (grahaHouseFromLagna s g) || isKendra (grahaHouseFromMoon s g)

def hasNeechaBhangaJupiter (s : EphemerisSnapshot) : Bool :=
  (rashiOf s.jupiter.lon == ⟨9, by decide⟩) &&
  (isKendra (grahaHouseFromLagna s .saturn) || isKendra (grahaHouseFromMoon s .saturn) ||
   isKendra (grahaHouseFromLagna s .mars) || isKendra (grahaHouseFromMoon s .mars))

def canonicalYogaRules : List Rule :=
  [ { id := "RUCHAKA", name := "Ruchaka Mahapurusha Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 75", "v.1-2"⟩, predicate := fun prof s => hasMahapurusha prof s .mars }
  , { id := "BHADRA", name := "Bhadra Mahapurusha Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 75", "v.3-4"⟩, predicate := fun prof s => hasMahapurusha prof s .mercury }
  , { id := "HAMSA", name := "Hamsa Mahapurusha Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 75", "v.5-6"⟩, predicate := fun prof s => hasMahapurusha prof s .jupiter }
  , { id := "MALAVYA", name := "Malavya Mahapurusha Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 75", "v.7-8"⟩, predicate := fun prof s => hasMahapurusha prof s .venus }
  , { id := "SHASHA", name := "Shasha Mahapurusha Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 75", "v.9-10"⟩, predicate := fun prof s => hasMahapurusha prof s .saturn }
  , { id := "GAJAKESARI", name := "Gajakesari Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 36", "v.3"⟩, predicate := fun _ s => isKendra (grahaHouseFromMoon s .jupiter) }
  , { id := "BUDHADITYA", name := "Budhaditya Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 35", "v.4"⟩, predicate := fun _ s => rashiOf s.sun.lon == rashiOf s.mercury.lon }
  , { id := "CHANDRA_MANGALA", name := "Chandra-Mangala Yoga", stratum := 0, citation := ⟨"Phaladipika", "Ch. 6", "v.13"⟩, predicate := fun _ s => rashiOf s.moon.lon == rashiOf s.mars.lon }
  , { id := "PRAVRAJYA", name := "Pravrajya Yoga (4+ Saptagrahas in One Rashi)", stratum := 0, citation := ⟨"BPHS", "Ch. 80", "v.1"⟩, predicate := fun _ s => hasPravrajya s }
  , { id := "JUPITER_DEBILITATED", name := "Jupiter Debilitated in Capricorn (Neecha)", stratum := 0, citation := ⟨"BPHS", "Ch. 3", "v.49-50"⟩, predicate := fun prof s => dignityOf prof .jupiter s.jupiter.lon == .debilitated }
  , { id := "MANGAL_DOSHA", name := "Mangal (Kuja) Dosha from Lagna", stratum := 0, citation := ⟨"Brihat Parashara / Classical", "Ch. 81", "v.47"⟩, predicate := fun _ s => isMangalDoshaHouse (grahaHouseFromLagna s .mars) }
  , { id := "KEMADRUMA", name := "Kemadruma Yoga", stratum := 0, citation := ⟨"BPHS", "Ch. 37", "v.1-2"⟩, predicate := fun _ s => hasKemadruma s }
  , { id := "NEECHA_BHANGA_JUPITER", name := "Neecha Bhanga (Jupiter Debilitation Cancelled)", stratum := 1, citation := ⟨"Phaladipika", "Ch. 7", "v.26"⟩, cancels := ["JUPITER_DEBILITATED"], predicate := fun _ s => hasNeechaBhangaJupiter s }
  , { id := "MANGAL_DOSHA_CANCEL_EXALT_OWN", name := "Mangal Dosha Cancelled (Mars Exalted or Own Sign)", stratum := 1, citation := ⟨"Phaladipika / Classical", "Ch. 11", "Exception"⟩, cancels := ["MANGAL_DOSHA"], predicate := fun prof s => isStrongDignity (dignityOf prof .mars s.mars.lon) }
  , { id := "KEMADRUMA_BHANGA", name := "Kemadruma Bhanga (Kendra Cancellation)", stratum := 1, citation := ⟨"BPHS", "Ch. 37", "v.3-4"⟩, cancels := ["KEMADRUMA"], predicate := fun _ s => hasKemadruma s && hasKemadrumaBhanga s }
  ]

theorem canonicalYogaRules_strictly_stratified : isStrictlyStratified canonicalYogaRules = true := by decide
theorem kendra_count_4 : ((List.finRange 12).filter isKendra).length = 4 := by decide
theorem trikona_count_3 : ((List.finRange 12).filter isTrikona).length = 3 := by decide
theorem dusthana_count_3 : ((List.finRange 12).filter isDusthana).length = 3 := by decide
theorem mangal_dosha_house_count_6 : ((List.finRange 12).filter isMangalDoshaHouse).length = 6 := by decide

end Jyotish
