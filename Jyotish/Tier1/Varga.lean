import Jyotish.Core

namespace Jyotish

def vargaPart (lon : Arcsec) (k : Nat) (hk : 0 < k) : Fin k :=
  ⟨((arcsecInRashi lon).val * k) / 108000, by
    have h1 := (arcsecInRashi lon).isLt
    have h2 : (arcsecInRashi lon).val * k < 108000 * k := Nat.mul_lt_mul_of_pos_right h1 hk
    exact (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.mul_comm] using h2)⟩

def vargaD1 (lon : Arcsec) : Rashi := rashiOf lon

def vargaD2 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let p := (vargaPart lon 2 (by decide)).val
  if isOddRashi r then
    if p == 0 then ⟨4, by decide⟩ else ⟨3, by decide⟩
  else
    if p == 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩

def vargaD3 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let p := (vargaPart lon 3 (by decide)).val
  ⟨(r.val + p * 4) % 12, by omega⟩

def vargaD7 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let p := (vargaPart lon 7 (by decide)).val
  let start := if isOddRashi r then r.val else (r.val + 6) % 12
  ⟨(start + p) % 12, by omega⟩

def vargaD9 (lon : Arcsec) : Rashi :=
  ⟨(lon.val / 12000) % 12, by omega⟩

def vargaD10 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let p := (vargaPart lon 10 (by decide)).val
  let start := if isOddRashi r then r.val else (r.val + 8) % 12
  ⟨(start + p) % 12, by omega⟩

def vargaD12 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let p := (vargaPart lon 12 (by decide)).val
  ⟨(r.val + p) % 12, by omega⟩

def vargaD30 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let deg := (arcsecInRashi lon).val / 3600
  if isOddRashi r then
    if deg < 5 then ⟨0, by decide⟩
    else if deg < 10 then ⟨10, by decide⟩
    else if deg < 18 then ⟨8, by decide⟩
    else if deg < 25 then ⟨2, by decide⟩
    else ⟨6, by decide⟩
  else
    if deg < 5 then ⟨1, by decide⟩
    else if deg < 12 then ⟨5, by decide⟩
    else if deg < 20 then ⟨11, by decide⟩
    else if deg < 25 then ⟨9, by decide⟩
    else ⟨7, by decide⟩

def vargaD60 (lon : Arcsec) : Rashi :=
  let r := rashiOf lon
  let p := (vargaPart lon 60 (by decide)).val
  ⟨(r.val + p) % 12, by omega⟩

theorem vargaD1_eq_rashiOf (lon : Arcsec) : vargaD1 lon = rashiOf lon := rfl

theorem vargaD9_eq_pada_mod12 (lon : Arcsec) :
    (vargaD9 lon).val = (lon.val / 12000) % 12 := rfl

theorem vargaD2_only_cancer_or_leo (lon : Arcsec) :
    (vargaD2 lon).val = 3 ∨ (vargaD2 lon).val = 4 := by
  unfold vargaD2
  dsimp only
  split <;> split <;> simp

theorem vargaD3_same_element (lon : Arcsec) :
    (vargaD3 lon).val % 4 = (rashiOf lon).val % 4 := by
  unfold vargaD3
  dsimp only
  omega

theorem vargaD12_part0_eq_rashi (lon : Arcsec)
    (h0 : (vargaPart lon 12 (by decide)).val = 0) :
    vargaD12 lon = rashiOf lon := by
  unfold vargaD12
  apply Fin.ext
  dsimp only
  rw [h0]
  have hr := (rashiOf lon).isLt
  omega

theorem vargaD60_part0_eq_rashi (lon : Arcsec)
    (h0 : (vargaPart lon 60 (by decide)).val = 0) :
    vargaD60 lon = rashiOf lon := by
  unfold vargaD60
  apply Fin.ext
  dsimp only
  rw [h0]
  have hr := (rashiOf lon).isLt
  omega

theorem vargaD30_always_valid (lon : Arcsec) :
    (vargaD30 lon).val < 12 := (vargaD30 lon).isLt

end Jyotish
