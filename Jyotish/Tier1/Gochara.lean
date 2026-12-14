import Jyotish.Core

namespace Jyotish

def gocharaFavorable (g : Graha) (h : House) : Bool :=
  match g with
  | .sun => h.val == 2 || h.val == 5 || h.val == 9 || h.val == 10
  | .moon => h.val == 0 || h.val == 2 || h.val == 5 || h.val == 6 || h.val == 9 || h.val == 10
  | .mars => h.val == 2 || h.val == 5 || h.val == 10
  | .mercury => h.val == 1 || h.val == 3 || h.val == 5 || h.val == 7 || h.val == 9 || h.val == 10
  | .jupiter => h.val == 1 || h.val == 4 || h.val == 6 || h.val == 8 || h.val == 10
  | .venus => h.val == 0 || h.val == 1 || h.val == 2 || h.val == 3 || h.val == 4 || h.val == 7 || h.val == 8 || h.val == 10 || h.val == 11
  | .saturn | .rahu | .ketu => h.val == 2 || h.val == 5 || h.val == 10

def vedhaPoint (g : Graha) (h : House) : Option House :=
  match g, h.val with
  | .sun, 2 => some ⟨8, by decide⟩ | .sun, 5 => some ⟨11, by decide⟩
  | .sun, 9 => some ⟨3, by decide⟩ | .sun, 10 => some ⟨4, by decide⟩
  | .sun, 8 => some ⟨2, by decide⟩ | .sun, 11 => some ⟨5, by decide⟩
  | .sun, 3 => some ⟨9, by decide⟩ | .sun, 4 => some ⟨10, by decide⟩
  | .moon, 0 => some ⟨4, by decide⟩ | .moon, 2 => some ⟨8, by decide⟩
  | .moon, 5 => some ⟨11, by decide⟩ | .moon, 6 => some ⟨1, by decide⟩
  | .moon, 9 => some ⟨3, by decide⟩ | .moon, 10 => some ⟨7, by decide⟩
  | .mars, 2 => some ⟨11, by decide⟩ | .mars, 5 => some ⟨8, by decide⟩ | .mars, 10 => some ⟨4, by decide⟩
  | .mercury, 1 => some ⟨4, by decide⟩ | .mercury, 3 => some ⟨2, by decide⟩
  | .mercury, 5 => some ⟨8, by decide⟩ | .mercury, 7 => some ⟨0, by decide⟩
  | .mercury, 9 => some ⟨7, by decide⟩ | .mercury, 10 => some ⟨11, by decide⟩
  | .jupiter, 1 => some ⟨11, by decide⟩ | .jupiter, 4 => some ⟨3, by decide⟩
  | .jupiter, 6 => some ⟨2, by decide⟩ | .jupiter, 8 => some ⟨9, by decide⟩ | .jupiter, 10 => some ⟨7, by decide⟩
  | .saturn, 2 => some ⟨11, by decide⟩ | .saturn, 5 => some ⟨8, by decide⟩ | .saturn, 10 => some ⟨4, by decide⟩
  | .saturn, 11 => some ⟨2, by decide⟩ | .saturn, 8 => some ⟨5, by decide⟩ | .saturn, 4 => some ⟨10, by decide⟩
  | _, _ => none

def isVedhaExemptPair (g1 g2 : Graha) : Bool :=
  (g1 == .sun && g2 == .saturn) || (g1 == .saturn && g2 == .sun) ||
  (g1 == .moon && g2 == .mercury) || (g1 == .mercury && g2 == .moon)

inductive GocharaOutcome
  | favorable | cancelledFavorable | malefic | cancelledMalefic
  deriving DecidableEq, Repr

def evalGochara (prof : TraditionProfile) (g : Graha) (h : House)
    (otherTransits : List (Graha × House)) : GocharaOutcome :=
  let fav := gocharaFavorable g h
  let obstructed := match vedhaPoint g h with
    | none => false
    | some vp => otherTransits.any fun (og, oh) =>
        og != g && oh == vp && !isVedhaExemptPair g og
  if fav then
    if obstructed then .cancelledFavorable else .favorable
  else
    if prof.includeVipareethaVedha && obstructed then .cancelledMalefic else .malefic

theorem vedha_exempt_symm (a b : Graha) :
    isVedhaExemptPair a b = isVedhaExemptPair b a := by
  cases a <;> cases b <;> decide

theorem d1447_vipareetha_asymmetry_fixed :
    let h : House := ⟨8, by decide⟩
    let obs : List (Graha × House) := [(.jupiter, ⟨2, by decide⟩)]
    evalGochara anagataProfile .sun h obs = .cancelledMalefic ∧
    evalGochara jyotishganit017Profile .sun h obs = .malefic := by
  decide

end Jyotish
