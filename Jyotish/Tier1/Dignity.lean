import Jyotish.Core

namespace Jyotish

inductive Dignity
  | exalted | moolatrikona | ownSign | friendly | neutral | enemy | debilitated
  deriving DecidableEq, Repr

def exaltSign (g : Graha) : Option Rashi :=
  match g with
  | .sun => some ⟨0, by decide⟩ | .moon => some ⟨1, by decide⟩
  | .mars => some ⟨9, by decide⟩ | .mercury => some ⟨5, by decide⟩
  | .jupiter => some ⟨3, by decide⟩ | .venus => some ⟨11, by decide⟩
  | .saturn => some ⟨6, by decide⟩ | .rahu => none | .ketu => none

def debilSign (g : Graha) : Option Rashi :=
  match g with
  | .sun => some ⟨6, by decide⟩ | .moon => some ⟨7, by decide⟩
  | .mars => some ⟨3, by decide⟩ | .mercury => some ⟨11, by decide⟩
  | .jupiter => some ⟨9, by decide⟩ | .venus => some ⟨5, by decide⟩
  | .saturn => some ⟨0, by decide⟩ | .rahu => none | .ketu => none

def naturalFriendshipDignity (g lord : Graha) : Dignity :=
  match g, lord with
  | .sun, .moon | .sun, .mars | .sun, .jupiter => .friendly
  | .sun, .mercury => .neutral
  | .sun, .venus | .sun, .saturn | .sun, .rahu | .sun, .ketu => .enemy
  | .sun, .sun => .ownSign
  | .moon, .sun | .moon, .mercury => .friendly
  | .moon, .moon => .ownSign
  | .moon, _ => .neutral
  | .mars, .sun | .mars, .moon | .mars, .jupiter => .friendly
  | .mars, .venus | .mars, .saturn => .neutral
  | .mars, .mars => .ownSign
  | .mars, _ => .enemy
  | .mercury, .sun | .mercury, .venus => .friendly
  | .mercury, .mars | .mercury, .jupiter | .mercury, .saturn => .neutral
  | .mercury, .mercury => .ownSign
  | .mercury, _ => .enemy
  | .jupiter, .sun | .jupiter, .moon | .jupiter, .mars => .friendly
  | .jupiter, .saturn => .neutral
  | .jupiter, .jupiter => .ownSign
  | .jupiter, _ => .enemy
  | .venus, .mercury | .venus, .saturn => .friendly
  | .venus, .mars | .venus, .jupiter => .neutral
  | .venus, .venus => .ownSign
  | .venus, _ => .enemy
  | .saturn, .mercury | .saturn, .venus => .friendly
  | .saturn, .jupiter => .neutral
  | .saturn, .saturn => .ownSign
  | .saturn, _ => .enemy
  | .rahu, .mercury | .rahu, .venus | .rahu, .saturn => .friendly
  | .rahu, .jupiter => .neutral
  | .rahu, .rahu => .ownSign
  | .rahu, _ => .enemy
  | .ketu, .mars | .ketu, .venus | .ketu, .saturn => .friendly
  | .ketu, .mercury | .ketu, .jupiter => .neutral
  | .ketu, .ketu => .ownSign
  | .ketu, _ => .enemy

def dignityOf (prof : TraditionProfile) (g : Graha) (lon : Arcsec) : Dignity :=
  let r := rashiOf lon
  let degSec := (arcsecInRashi lon).val
  match g with
  | .sun =>
    match r.val with
    | 0 => .exalted | 6 => .debilitated
    | 4 => if degSec ≤ 72000 then .moolatrikona else .ownSign
    | _ => naturalFriendshipDignity .sun (rashiLord r)
  | .moon =>
    match r.val with
    | 7 => .debilitated
    | 1 =>
      match prof.moonDignity with
      | .bphsLiteral => if degSec ≤ 10800 then .exalted else .moolatrikona
      | .phaladipika =>
        if degSec ≤ 10800 then .exalted else if degSec ≤ 72000 then .moolatrikona else .neutral
      | .jyotishganit017 => .exalted
    | 3 =>
      match prof.moonDignity with
      | .jyotishganit017 => .moolatrikona
      | .bphsLiteral | .phaladipika => .ownSign
    | _ => naturalFriendshipDignity .moon (rashiLord r)
  | .mars =>
    match r.val with
    | 9 => .exalted | 3 => .debilitated
    | 0 => if degSec ≤ 43200 then .moolatrikona else .ownSign
    | 7 => .ownSign | _ => naturalFriendshipDignity .mars (rashiLord r)
  | .mercury =>
    match r.val with
    | 11 => .debilitated
    | 5 => if degSec ≤ 54000 then .exalted else if degSec ≤ 72000 then .moolatrikona else .ownSign
    | 2 => .ownSign | _ => naturalFriendshipDignity .mercury (rashiLord r)
  | .jupiter =>
    match r.val with
    | 3 => .exalted | 9 => .debilitated
    | 8 => if degSec ≤ 36000 then .moolatrikona else .ownSign
    | 11 => .ownSign | _ => naturalFriendshipDignity .jupiter (rashiLord r)
  | .venus =>
    match r.val with
    | 11 => .exalted | 5 => .debilitated
    | 6 => if degSec ≤ 54000 then .moolatrikona else .ownSign
    | 1 => .ownSign | _ => naturalFriendshipDignity .venus (rashiLord r)
  | .saturn =>
    match r.val with
    | 6 => .exalted | 0 => .debilitated
    | 10 => if degSec ≤ 72000 then .moolatrikona else .ownSign
    | 9 => .ownSign | _ => naturalFriendshipDignity .saturn (rashiLord r)
  | .rahu => naturalFriendshipDignity .rahu (rashiLord r)
  | .ketu => naturalFriendshipDignity .ketu (rashiLord r)

def combustionOrb (prof : TraditionProfile) (g : Graha) (retro : Bool) : Nat :=
  match g with
  | .sun | .rahu | .ketu => 0
  | .moon => 43200 | .mars => 61200 | .jupiter => 39600 | .saturn => 54000
  | .mercury => match prof.combustion with | .suryaSiddhantaDirectRetro => if retro then 43200 else 50400 | .uniformOrbs => 50400
  | .venus => match prof.combustion with | .suryaSiddhantaDirectRetro => if retro then 28800 else 36000 | .uniformOrbs => 36000

def isCombust (prof : TraditionProfile) (g : Graha) (sunLon : Arcsec) (b : BodyState) : Bool :=
  match g with
  | .sun | .rahu | .ketu => false
  | _ => decide (angDist sunLon b.lon < combustionOrb prof g b.isRetrograde)

theorem debil_opposite_exalt (g : Graha) (e d : Rashi)
    (he : exaltSign g = some e) (hd : debilSign g = some d) :
    (e.val + 6) % 12 = d.val := by
  cases g <;> simp [exaltSign, debilSign] at he hd
  all_goals (subst he; subst hd; decide)

theorem bphs_3_51_moon_cancer_override (lon : Arcsec)
    (hCancer : rashiOf lon = ⟨3, by decide⟩) :
    dignityOf anagataProfile .moon lon = .ownSign ∧
    dignityOf jyotishganit017Profile .moon lon = .moolatrikona := by
  simp [dignityOf, hCancer, anagataProfile, jyotishganit017Profile]

theorem bphs_3_51_moon_taurus_gt3_override :
    let lon : Arcsec := ⟨144000, by decide⟩
    dignityOf anagataProfile .moon lon = .moolatrikona ∧
    dignityOf jyotishganit017Profile .moon lon = .exalted := by
  decide

theorem sun_never_combust (prof : TraditionProfile) (sunLon : Arcsec) (b : BodyState) :
    isCombust prof .sun sunLon b = false := rfl

theorem rahu_never_combust (prof : TraditionProfile) (sunLon : Arcsec) (b : BodyState) :
    isCombust prof .rahu sunLon b = false := rfl

theorem ketu_never_combust (prof : TraditionProfile) (sunLon : Arcsec) (b : BodyState) :
    isCombust prof .ketu sunLon b = false := rfl

end Jyotish
