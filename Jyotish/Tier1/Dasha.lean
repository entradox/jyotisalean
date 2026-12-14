import Jyotish.Core
import Jyotish.Tier1.Nakshatra

namespace Jyotish

def ticksPerYear : Nat := 48000
def fullCycleTicks : Nat := 120 * ticksPerYear

def dashaLordAt (idx : Fin 9) : Graha :=
  match idx.val with
  | 0 => .ketu | 1 => .venus | 2 => .sun | 3 => .moon | 4 => .mars
  | 5 => .rahu | 6 => .jupiter | 7 => .saturn | _ => .mercury

def dashaYears (idx : Fin 9) : Nat :=
  match idx.val with
  | 0 => 7 | 1 => 20 | 2 => 6 | 3 => 10 | 4 => 7
  | 5 => 18 | 6 => 16 | 7 => 19 | _ => 17

def nextLordIdx (idx : Fin 9) (k : Nat) : Fin 9 :=
  ⟨(idx.val + k) % 9, Nat.mod_lt _ (by decide)⟩

def birthNakshatraLordIdx (moonLon : Arcsec) : Fin 9 :=
  ⟨(nakshatraOf moonLon).val % 9, Nat.mod_lt _ (by decide)⟩

def birthBalanceTicks (moonLon : Arcsec) : Nat :=
  (48000 - (moonLon.val % 48000)) * dashaYears (birthNakshatraLordIdx moonLon)

def birthElapsedTicks (moonLon : Arcsec) : Nat :=
  (moonLon.val % 48000) * dashaYears (birthNakshatraLordIdx moonLon)

structure DashaSpan where
  lord       : Graha
  startTicks : Nat
  endTicks   : Nat
  deriving DecidableEq, Repr

def mkSpansFrom (t : Nat) : List (Graha × Nat) → List DashaSpan
  | [] => []
  | (g, dur) :: rest => ⟨g, t, t + dur⟩ :: mkSpansFrom (t + dur) rest

def mahadashaDurationsAux (i0 : Fin 9) (b0 e0 k : Nat) : List (Graha × Nat) :=
  [ (dashaLordAt i0, b0)
  , (dashaLordAt (nextLordIdx i0 1), dashaYears (nextLordIdx i0 1) * k)
  , (dashaLordAt (nextLordIdx i0 2), dashaYears (nextLordIdx i0 2) * k)
  , (dashaLordAt (nextLordIdx i0 3), dashaYears (nextLordIdx i0 3) * k)
  , (dashaLordAt (nextLordIdx i0 4), dashaYears (nextLordIdx i0 4) * k)
  , (dashaLordAt (nextLordIdx i0 5), dashaYears (nextLordIdx i0 5) * k)
  , (dashaLordAt (nextLordIdx i0 6), dashaYears (nextLordIdx i0 6) * k)
  , (dashaLordAt (nextLordIdx i0 7), dashaYears (nextLordIdx i0 7) * k)
  , (dashaLordAt (nextLordIdx i0 8), dashaYears (nextLordIdx i0 8) * k)
  , (dashaLordAt i0, e0) ]

def mahadashaDurations (moonLon : Arcsec) : List (Graha × Nat) :=
  mahadashaDurationsAux (birthNakshatraLordIdx moonLon)
    (birthBalanceTicks moonLon) (birthElapsedTicks moonLon) ticksPerYear

def mahadashaSpans (moonLon : Arcsec) : List DashaSpan :=
  mkSpansFrom 0 (mahadashaDurations moonLon)

def SpansContiguous : List DashaSpan → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.endTicks = b.startTicks ∧ SpansContiguous (b :: rest)

theorem mkSpansFrom_duration_sum (t : Nat) (xs : List (Graha × Nat)) :
    ((mkSpansFrom t xs).map (fun sp => sp.endTicks - sp.startTicks)).sum =
    (xs.map Prod.snd).sum := by
  induction xs generalizing t with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨g, dur⟩
    simp only [mkSpansFrom, List.map_cons, List.sum_cons, Nat.add_sub_cancel_left]
    rw [ih (t + dur)]

theorem mkSpansFrom_contiguous (t : Nat) (xs : List (Graha × Nat)) :
    SpansContiguous (mkSpansFrom t xs) := by
  induction xs generalizing t with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨g, dur⟩
    cases tl with
    | nil => trivial
    | cons hd2 tl2 =>
      rcases hd2 with ⟨g2, dur2⟩
      exact ⟨rfl, ih (t + dur)⟩

theorem vimshottari_years_sum_120 :
    ((List.finRange 9).map dashaYears).sum = 120 := by decide

theorem dashaYears_pos (idx : Fin 9) : 0 < dashaYears idx := by
  revert idx; decide

theorem birthBalanceTicks_pos (lon : Arcsec) : 0 < birthBalanceTicks lon := by
  unfold birthBalanceTicks
  have h1 : 0 < 48000 - lon.val % 48000 := by omega
  have h2 := dashaYears_pos (birthNakshatraLordIdx lon)
  exact Nat.mul_pos h1 h2

theorem birthBalance_add_elapsed (moonLon : Arcsec) :
    birthBalanceTicks moonLon + birthElapsedTicks moonLon =
    dashaYears (birthNakshatraLordIdx moonLon) * ticksPerYear := by
  unfold birthBalanceTicks birthElapsedTicks ticksPerYear
  have hmod : moonLon.val % 48000 < 48000 := Nat.mod_lt _ (by decide)
  rw [← Nat.add_mul]
  have hsum : 48000 - moonLon.val % 48000 + moonLon.val % 48000 = 48000 := by omega
  rw [hsum, Nat.mul_comm]

private theorem cyclic_dashaYears_sum (i0 : Fin 9) :
    dashaYears i0 +
    dashaYears (nextLordIdx i0 1) + dashaYears (nextLordIdx i0 2) +
    dashaYears (nextLordIdx i0 3) + dashaYears (nextLordIdx i0 4) +
    dashaYears (nextLordIdx i0 5) + dashaYears (nextLordIdx i0 6) +
    dashaYears (nextLordIdx i0 7) + dashaYears (nextLordIdx i0 8) = 120 := by
  revert i0; decide

private theorem assoc_add_10 (b0 d1 d2 d3 d4 d5 d6 d7 d8 e0 : Nat) :
    b0 + (d1 + (d2 + (d3 + (d4 + (d5 + (d6 + (d7 + (d8 + e0)))))))) =
    (b0 + e0) + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8 := by
  omega

private theorem mul_sum_9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 k : Nat)
    (h : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 = 120) :
    a0 * k + a1 * k + a2 * k + a3 * k + a4 * k + a5 * k + a6 * k + a7 * k + a8 * k = 120 * k := by
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
      ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, h]

private theorem mahadashaDurationsAux_sum (i0 : Fin 9) (b0 e0 k : Nat)
    (hbe : b0 + e0 = dashaYears i0 * k) :
    ((mahadashaDurationsAux i0 b0 e0 k).map Prod.snd).sum = 120 * k := by
  unfold mahadashaDurationsAux
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [assoc_add_10, hbe]
  exact mul_sum_9 _ _ _ _ _ _ _ _ _ k (cyclic_dashaYears_sum i0)

theorem mahadashaSpans_total_120yr (moonLon : Arcsec) :
    ((mahadashaSpans moonLon).map (fun sp => sp.endTicks - sp.startTicks)).sum = fullCycleTicks := by
  unfold mahadashaSpans mahadashaDurations fullCycleTicks
  rw [mkSpansFrom_duration_sum]
  exact mahadashaDurationsAux_sum _ _ _ _ (birthBalance_add_elapsed moonLon)

theorem mahadashaSpans_contiguous (moonLon : Arcsec) :
    SpansContiguous (mahadashaSpans moonLon) :=
  mkSpansFrom_contiguous 0 (mahadashaDurations moonLon)

theorem mahadashaSpans_length (moonLon : Arcsec) :
    (mahadashaSpans moonLon).length = 10 := by
  unfold mahadashaSpans mahadashaDurations mahadashaDurationsAux mkSpansFrom; rfl

end Jyotish
