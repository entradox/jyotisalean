import Jyotish.Core
import Jyotish.Tier1.Varga

namespace Jyotish

abbrev Nakshatra := Fin 27
abbrev Pada := Fin 4

def nakshatraOf (lon : Arcsec) : Nakshatra :=
  ⟨lon.val / 48000, by have h := lon.isLt; omega⟩

def padaOf (lon : Arcsec) : Pada :=
  ⟨(lon.val % 48000) / 12000, by omega⟩

def padaIdx108 (lon : Arcsec) : Fin 108 :=
  ⟨lon.val / 12000, by have h := lon.isLt; omega⟩

def nakshatraName (n : Nakshatra) : String :=
  match n.val with
  | 0 => "Ashwini" | 1 => "Bharani" | 2 => "Krittika" | 3 => "Rohini"
  | 4 => "Mrigashira" | 5 => "Ardra" | 6 => "Punarvasu" | 7 => "Pushya"
  | 8 => "Ashlesha" | 9 => "Magha" | 10 => "Purva Phalguni" | 11 => "Uttara Phalguni"
  | 12 => "Hasta" | 13 => "Chitra" | 14 => "Swati" | 15 => "Vishakha"
  | 16 => "Anuradha" | 17 => "Jyeshtha" | 18 => "Mula" | 19 => "Purva Ashadha"
  | 20 => "Uttara Ashadha" | 21 => "Shravana" | 22 => "Dhanishta" | 23 => "Shatabhisha"
  | 24 => "Purva Bhadrapada" | 25 => "Uttara Bhadrapada" | _ => "Revati"

theorem padaIdx108_eq (lon : Arcsec) :
    (padaIdx108 lon).val = (nakshatraOf lon).val * 4 + (padaOf lon).val := by
  unfold padaIdx108 nakshatraOf padaOf
  dsimp only
  omega

theorem navamsha_eq_nakshatra_pada (lon : Arcsec) :
    (vargaD9 lon).val = ((nakshatraOf lon).val * 4 + (padaOf lon).val) % 12 := by
  rw [vargaD9_eq_pada_mod12, ← padaIdx108_eq]
  rfl

end Jyotish
