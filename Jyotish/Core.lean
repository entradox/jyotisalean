/-
  Jyotish/Core.lean — Trusted Ephemeris Boundary & Fundamental Discrete Types
  Zero Mathlib. Zero `sorry`. Zero `admit`. Zero `native_decide`.
  Every sidereal longitude is quantized to exact integer arcseconds (`Fin 1296000`).
-/

namespace Jyotish

abbrev ZODIAC_ARCSEC : Nat := 1296000
abbrev RASHI_ARCSEC : Nat := 108000
abbrev NAKSHATRA_ARCSEC : Nat := 48000
abbrev PADA_ARCSEC : Nat := 12000

abbrev Arcsec := Fin 1296000
abbrev Rashi := Fin 12
abbrev House := Fin 12

inductive Graha where
  | sun | moon | mars | mercury | jupiter | venus | saturn | rahu | ketu
  deriving DecidableEq, Repr, Inhabited

inductive SaptaGraha where
  | sun | moon | mars | mercury | jupiter | venus | saturn
  deriving DecidableEq, Repr, Inhabited

def SaptaGraha.toGraha : SaptaGraha → Graha
  | .sun => .sun | .moon => .moon | .mars => .mars | .mercury => .mercury
  | .jupiter => .jupiter | .venus => .venus | .saturn => .saturn

def allGrahas : List Graha :=
  [.sun, .moon, .mars, .mercury, .jupiter, .venus, .saturn, .rahu, .ketu]

def allSaptaGrahas : List SaptaGraha :=
  [.sun, .moon, .mars, .mercury, .jupiter, .venus, .saturn]

def Graha.name : Graha → String
  | .sun => "Sun" | .moon => "Moon" | .mars => "Mars" | .mercury => "Mercury"
  | .jupiter => "Jupiter" | .venus => "Venus" | .saturn => "Saturn"
  | .rahu => "Rahu" | .ketu => "Ketu"

def rashiName (r : Rashi) : String :=
  match r.val with
  | 0 => "Aries" | 1 => "Taurus" | 2 => "Gemini" | 3 => "Cancer"
  | 4 => "Leo" | 5 => "Virgo" | 6 => "Libra" | 7 => "Scorpio"
  | 8 => "Sagittarius" | 9 => "Capricorn" | 10 => "Aquarius" | _ => "Pisces"

def rashiLord (r : Rashi) : Graha :=
  match r.val with
  | 0 => .mars | 1 => .venus | 2 => .mercury | 3 => .moon
  | 4 => .sun | 5 => .mercury | 6 => .venus | 7 => .mars
  | 8 => .jupiter | 9 => .saturn | 10 => .saturn | _ => .jupiter

def isOddRashi (r : Rashi) : Bool := r.val % 2 == 0

def houseFrom (ref sign : Rashi) : House :=
  ⟨(sign.val + 12 - ref.val) % 12, by omega⟩

def shiftArcsec (a : Arcsec) (δ : Int) : Arcsec :=
  let m : Int := ((a.val : Int) + δ) % 1296000
  ⟨m.toNat, by
    have h1 : 0 ≤ m := Int.emod_nonneg _ (by decide)
    have h2 : m < 1296000 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

def angDist (a b : Arcsec) : Nat :=
  let d := if a.val ≥ b.val then a.val - b.val else b.val - a.val
  if d ≤ 648000 then d else 1296000 - d

theorem angDist_symm (a b : Arcsec) : angDist a b = angDist b a := by
  unfold angDist
  have ha := a.isLt
  have hb := b.isLt
  dsimp only
  by_cases h1 : a.val ≥ b.val <;> by_cases h2 : b.val ≥ a.val <;> simp [h1, h2] <;> omega

theorem angDist_self (a : Arcsec) : angDist a a = 0 := by
  unfold angDist
  simp

theorem angDist_le_half (a b : Arcsec) : angDist a b ≤ 648000 := by
  unfold angDist
  have ha := a.isLt
  have hb := b.isLt
  dsimp only
  split <;> split <;> omega

inductive AyanamsaSchool where
  | trueChitraPaksha | meanLahiri | raman
  deriving DecidableEq, Repr, Inhabited

inductive MoonDignityRule where
  | bphsLiteral | phaladipika | jyotishganit017
  deriving DecidableEq, Repr, Inhabited

inductive CombustionRule where
  | suryaSiddhantaDirectRetro | uniformOrbs
  deriving DecidableEq, Repr, Inhabited

inductive GrahaYuddhaRule where
  | northLatitude | lowerLongitude
  deriving DecidableEq, Repr, Inhabited

inductive DashaYearRule where
  | gregorian365_2425 | savana360
  deriving DecidableEq, Repr, Inhabited

structure TraditionProfile where
  ayanamsa               : AyanamsaSchool  := .trueChitraPaksha
  moonDignity            : MoonDignityRule := .bphsLiteral
  combustion             : CombustionRule  := .suryaSiddhantaDirectRetro
  grahaYuddha            : GrahaYuddhaRule := .northLatitude
  dashaYear              : DashaYearRule   := .gregorian365_2425
  includeVipareethaVedha : Bool            := true
  deriving DecidableEq, Repr, Inhabited

def anagataProfile : TraditionProfile := {}

def jyotishganit017Profile : TraditionProfile :=
  { moonDignity := .jyotishganit017, includeVipareethaVedha := false }

structure BodyState where
  lon            : Arcsec
  speedArcsecDay : Int
  latArcsec      : Int
  deriving DecidableEq, Repr

def BodyState.isRetrograde (b : BodyState) : Bool := b.speedArcsecDay < 0

structure EphemerisSnapshot where
  chartId        : String
  birthEpochSec  : Int
  ayanamsaArcsec : Nat
  ascendant      : Arcsec
  sun            : BodyState
  moon           : BodyState
  mars           : BodyState
  mercury        : BodyState
  jupiter        : BodyState
  venus          : BodyState
  saturn         : BodyState
  rahu           : BodyState
  ketu           : BodyState
  deriving DecidableEq, Repr

def EphemerisSnapshot.ketuOppositeProp (s : EphemerisSnapshot) : Prop :=
  s.ketu.lon.val = (s.rahu.lon.val + 648000) % 1296000

def EphemerisSnapshot.isValid (s : EphemerisSnapshot) : Bool :=
  s.ketu.lon.val == (s.rahu.lon.val + 648000) % 1296000

def EphemerisSnapshot.body (s : EphemerisSnapshot) : Graha → BodyState
  | .sun => s.sun | .moon => s.moon | .mars => s.mars | .mercury => s.mercury
  | .jupiter => s.jupiter | .venus => s.venus | .saturn => s.saturn
  | .rahu => s.rahu | .ketu => s.ketu

def EphemerisSnapshot.lon (s : EphemerisSnapshot) (g : Graha) : Arcsec :=
  (s.body g).lon

def rashiOf (lon : Arcsec) : Rashi :=
  ⟨lon.val / 108000, by have h := lon.isLt; omega⟩

def arcsecInRashi (lon : Arcsec) : Fin 108000 :=
  ⟨lon.val % 108000, Nat.mod_lt _ (by decide)⟩

theorem rashiOf_reconstruct (lon : Arcsec) :
    (rashiOf lon).val * 108000 + (arcsecInRashi lon).val = lon.val := by
  unfold rashiOf arcsecInRashi
  dsimp only
  omega

theorem ketu_six_signs_from_rahu (s : EphemerisSnapshot) (h : s.ketuOppositeProp) :
    (rashiOf s.ketu.lon).val = ((rashiOf s.rahu.lon).val + 6) % 12 := by
  unfold rashiOf EphemerisSnapshot.ketuOppositeProp at *
  dsimp only
  have hr := s.rahu.lon.isLt
  omega

theorem houseFrom_self (r : Rashi) : (houseFrom r r).val = 0 := by
  unfold houseFrom
  dsimp only
  have h := r.isLt
  omega

theorem houseFrom_range (ref sign : Rashi) : (houseFrom ref sign).val < 12 :=
  (houseFrom ref sign).isLt

theorem shiftArcsec_zero (a : Arcsec) : shiftArcsec a 0 = a := by
  unfold shiftArcsec
  apply Fin.ext
  have ha := a.isLt
  dsimp only
  omega

end Jyotish
