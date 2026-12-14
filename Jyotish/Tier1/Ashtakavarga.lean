import Jyotish.Core

namespace Jyotish

inductive AshtakaContributor
  | sun | moon | mars | mercury | jupiter | venus | saturn | lagna
  deriving DecidableEq, Repr

def contributorRashi (s : EphemerisSnapshot) : AshtakaContributor → Rashi
  | .sun => rashiOf s.sun.lon | .moon => rashiOf s.moon.lon
  | .mars => rashiOf s.mars.lon | .mercury => rashiOf s.mercury.lon
  | .jupiter => rashiOf s.jupiter.lon | .venus => rashiOf s.venus.lon
  | .saturn => rashiOf s.saturn.lon | .lagna => rashiOf s.ascendant

/-- Classical BPHS Ch. 66–72 Bhinnashtakavarga bindu masks (0-indexed house h = 0..11). -/
def bavMask (p : SaptaGraha) (c : AshtakaContributor) (h : House) : Nat :=
  let v := h.val + 1
  let has (xs : List Nat) : Nat := if xs.contains v then 1 else 0
  match p, c with
  -- Sun (48)
  | .sun, .sun     => has [1,2,4,7,8,9,10,11]
  | .sun, .moon    => has [3,6,10,11]
  | .sun, .mars    => has [1,2,4,7,8,9,10,11]
  | .sun, .mercury => has [3,5,6,9,10,11,12]
  | .sun, .jupiter => has [5,6,9,11]
  | .sun, .venus   => has [6,7,12]
  | .sun, .saturn  => has [1,2,4,7,8,9,10,11]
  | .sun, .lagna   => has [3,4,6,10,11,12]
  -- Moon (49)
  | .moon, .sun     => has [3,6,7,8,10,11]
  | .moon, .moon    => has [1,3,6,7,10,11]
  | .moon, .mars    => has [2,3,5,6,9,10,11]
  | .moon, .mercury => has [1,3,4,5,7,8,10,11]
  | .moon, .jupiter => has [1,4,7,8,10,11,12]
  | .moon, .venus   => has [3,4,5,7,9,10,11]
  | .moon, .saturn  => has [3,5,6,11]
  | .moon, .lagna   => has [3,6,10,11]
  -- Mars (39)
  | .mars, .sun     => has [3,5,6,10,11]
  | .mars, .moon    => has [3,6,11]
  | .mars, .mars    => has [1,2,4,7,8,10,11]
  | .mars, .mercury => has [3,5,6,11]
  | .mars, .jupiter => has [6,10,11,12]
  | .mars, .venus   => has [6,8,11,12]
  | .mars, .saturn  => has [1,4,7,8,9,10,11]
  | .mars, .lagna   => has [1,3,6,10,11]
  -- Mercury (54)
  | .mercury, .sun     => has [5,6,9,11,12]
  | .mercury, .moon    => has [2,4,6,8,10,11]
  | .mercury, .mars    => has [1,2,4,7,8,9,10,11]
  | .mercury, .mercury => has [1,3,5,6,9,10,11,12]
  | .mercury, .jupiter => has [6,8,11,12]
  | .mercury, .venus   => has [1,2,3,4,5,8,9,11]
  | .mercury, .saturn  => has [1,2,4,7,8,9,10,11]
  | .mercury, .lagna   => has [1,2,4,6,8,10,11]
  -- Jupiter (56)
  | .jupiter, .sun     => has [1,2,3,4,7,8,9,10,11]
  | .jupiter, .moon    => has [2,5,7,9,11]
  | .jupiter, .mars    => has [1,2,4,7,8,10,11]
  | .jupiter, .mercury => has [1,2,4,5,6,9,10,11]
  | .jupiter, .jupiter => has [1,2,3,4,7,8,10,11]
  | .jupiter, .venus   => has [2,5,6,9,10,11]
  | .jupiter, .saturn  => has [3,5,6,12]
  | .jupiter, .lagna   => has [1,2,4,5,6,7,9,10,11]
  -- Venus (52)
  | .venus, .sun     => has [8,11,12]
  | .venus, .moon    => has [1,2,3,4,5,8,9,11,12]
  | .venus, .mars    => has [3,5,6,9,11,12]
  | .venus, .mercury => has [3,5,6,9,11]
  | .venus, .jupiter => has [5,8,9,10,11]
  | .venus, .venus   => has [1,2,3,4,5,8,9,10,11]
  | .venus, .saturn  => has [3,4,5,8,9,10,11]
  | .venus, .lagna   => has [1,2,3,4,5,8,9,11]
  -- Saturn (39)
  | .saturn, .sun     => has [1,2,4,7,8,10,11]
  | .saturn, .moon    => has [3,6,11]
  | .saturn, .mars    => has [3,5,6,10,11,12]
  | .saturn, .mercury => has [6,8,9,10,11,12]
  | .saturn, .jupiter => has [5,6,11,12]
  | .saturn, .venus   => has [6,11,12]
  | .saturn, .saturn  => has [3,5,6,11]
  | .saturn, .lagna   => has [1,3,4,6,10,11]

def allContributors : List AshtakaContributor :=
  [.sun, .moon, .mars, .mercury, .jupiter, .venus, .saturn, .lagna]

def bavBindu (s : EphemerisSnapshot) (p : SaptaGraha) (r : Rashi) : Nat :=
  (allContributors.map fun c => bavMask p c (houseFrom (contributorRashi s c) r)).sum

def bavTotal (s : EphemerisSnapshot) (p : SaptaGraha) : Nat :=
  ((List.finRange 12).map (bavBindu s p)).sum

def savBindu (s : EphemerisSnapshot) (r : Rashi) : Nat :=
  (allSaptaGrahas.map fun p => bavBindu s p r).sum

def savTotal (s : EphemerisSnapshot) : Nat :=
  ((List.finRange 12).map (savBindu s)).sum

private def sum12 (f : Fin 12 → Nat) : Nat :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
  f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
  f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩

private theorem list_sum12 (f : Fin 12 → Nat) :
    ((List.finRange 12).map f).sum = sum12 f := by
  simp [List.finRange, sum12]
  omega

theorem sum_cyclic_mask (mask : Fin 12 → Nat) (ref : Rashi) :
    ((List.finRange 12).map fun r => mask (houseFrom ref r)).sum =
    ((List.finRange 12).map mask).sum := by
  rw [list_sum12, list_sum12]
  rcases ref with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _
  | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ =>
    simp [sum12, houseFrom]; try omega

theorem bavTotal_eq_sum_masks (s : EphemerisSnapshot) (p : SaptaGraha) :
    bavTotal s p =
    ((List.finRange 12).map (bavMask p .sun)).sum +
    ((List.finRange 12).map (bavMask p .moon)).sum +
    ((List.finRange 12).map (bavMask p .mars)).sum +
    ((List.finRange 12).map (bavMask p .mercury)).sum +
    ((List.finRange 12).map (bavMask p .jupiter)).sum +
    ((List.finRange 12).map (bavMask p .venus)).sum +
    ((List.finRange 12).map (bavMask p .saturn)).sum +
    ((List.finRange 12).map (bavMask p .lagna)).sum := by
  unfold bavTotal bavBindu allContributors
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have h0 := sum_cyclic_mask (bavMask p .sun) (contributorRashi s .sun)
  have h1 := sum_cyclic_mask (bavMask p .moon) (contributorRashi s .moon)
  have h2 := sum_cyclic_mask (bavMask p .mars) (contributorRashi s .mars)
  have h3 := sum_cyclic_mask (bavMask p .mercury) (contributorRashi s .mercury)
  have h4 := sum_cyclic_mask (bavMask p .jupiter) (contributorRashi s .jupiter)
  have h5 := sum_cyclic_mask (bavMask p .venus) (contributorRashi s .venus)
  have h6 := sum_cyclic_mask (bavMask p .saturn) (contributorRashi s .saturn)
  have h7 := sum_cyclic_mask (bavMask p .lagna) (contributorRashi s .lagna)
  rw [list_sum12] at *
  simp [sum12] at *
  omega

theorem bavTotal_sun (s : EphemerisSnapshot) : bavTotal s .sun = 48 := by
  rw [bavTotal_eq_sum_masks]; decide
theorem bavTotal_moon (s : EphemerisSnapshot) : bavTotal s .moon = 49 := by
  rw [bavTotal_eq_sum_masks]; decide
theorem bavTotal_mars (s : EphemerisSnapshot) : bavTotal s .mars = 39 := by
  rw [bavTotal_eq_sum_masks]; decide
theorem bavTotal_mercury (s : EphemerisSnapshot) : bavTotal s .mercury = 54 := by
  rw [bavTotal_eq_sum_masks]; decide
theorem bavTotal_jupiter (s : EphemerisSnapshot) : bavTotal s .jupiter = 56 := by
  rw [bavTotal_eq_sum_masks]; decide
theorem bavTotal_venus (s : EphemerisSnapshot) : bavTotal s .venus = 52 := by
  rw [bavTotal_eq_sum_masks]; decide
theorem bavTotal_saturn (s : EphemerisSnapshot) : bavTotal s .saturn = 39 := by
  rw [bavTotal_eq_sum_masks]; decide

theorem sav_total_always_337 (s : EphemerisSnapshot) : savTotal s = 337 := by
  unfold savTotal savBindu allSaptaGrahas
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hs := bavTotal_sun s
  have hm := bavTotal_moon s
  have hma := bavTotal_mars s
  have hme := bavTotal_mercury s
  have hj := bavTotal_jupiter s
  have hv := bavTotal_venus s
  have hsa := bavTotal_saturn s
  unfold bavTotal at hs hm hma hme hj hv hsa
  rw [list_sum12] at *
  simp [sum12] at *
  omega

end Jyotish
