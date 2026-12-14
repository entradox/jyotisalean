import Jyotish.Core

namespace Jyotish

def grahaAspectsHouse (g : Graha) (fromSign toSign : Rashi) : Bool :=
  let h := (houseFrom fromSign toSign).val
  if h == 6 then true
  else match g with
  | .mars => h == 3 || h == 7
  | .jupiter | .rahu | .ketu => h == 4 || h == 8
  | .saturn => h == 2 || h == 9
  | _ => false

def rashiDrishti (a b : Rashi) : Bool :=
  if a == b then false
  else
    let ma := a.val % 3
    let mb := b.val % 3
    if ma == 0 then mb == 1 && (b.val != (a.val + 1) % 12)
    else if ma == 1 then mb == 0 && (a.val != (b.val + 1) % 12)
    else mb == 2

theorem seventh_house_universal (g : Graha) (fromSign toSign : Rashi)
    (h : (houseFrom fromSign toSign).val = 6) :
    grahaAspectsHouse g fromSign toSign = true := by
  simp [grahaAspectsHouse, h]

theorem rashiDrishti_irrefl (a : Rashi) : rashiDrishti a a = false := by
  simp [rashiDrishti]

theorem rashiDrishti_symm (a b : Rashi) : rashiDrishti a b = rashiDrishti b a := by
  revert a b; decide

end Jyotish
