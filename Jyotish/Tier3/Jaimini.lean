import Jyotish.Core

namespace Jyotish

/-- Carakāraka scheme switch (OQ-12): Parāśara 7-planet vs. Jaimini 8-planet. -/
inductive KarakaScheme where
  | sevenPlanet
  | eightPlanet
  deriving DecidableEq, Repr, Inhabited

/-- Jaimini Chara Karaka roles. -/
inductive CharaKaraka where
  | AK
  | AmK
  | BK
  | MK
  | PiK
  | PK
  | GK
  | DK
  deriving DecidableEq, Repr, Inhabited

/-- Karaka degree in arcseconds within a rāśi; Rāhu is measured in reverse. -/
def karakaDegree (g : Graha) (lon : Arcsec) : Nat :=
  match g with
  | .rahu => 107999 - (arcsecInRashi lon).val
  | _ => (arcsecInRashi lon).val

theorem karakaDegree_lt_rashi (g : Graha) (lon : Arcsec) :
    karakaDegree g lon < 108000 := by
  have h := (arcsecInRashi lon).isLt
  cases g <;> simp [karakaDegree] <;> omega

/-- Candidate grahas eligible for Chara Karaka assignment under the given scheme. -/
def karakaCandidates (scheme : KarakaScheme) : List Graha :=
  match scheme with
  | .sevenPlanet => [.sun, .moon, .mars, .mercury, .jupiter, .venus, .saturn]
  | .eightPlanet => [.sun, .moon, .mars, .mercury, .jupiter, .venus, .saturn, .rahu]

theorem karakaCandidates_length_seven :
    (karakaCandidates .sevenPlanet).length = 7 := rfl

theorem karakaCandidates_length_eight :
    (karakaCandidates .eightPlanet).length = 8 := rfl

theorem ketu_never_karaka (scheme : KarakaScheme) :
    Graha.ketu ∉ karakaCandidates scheme := by
  cases scheme <;> decide

/-- Auxiliary fold selecting the graha with the maximum `karakaDegree`. -/
def bestKarakaAux (s : EphemerisSnapshot) (best : Graha) : List Graha → Graha
  | [] => best
  | g :: gs =>
    if karakaDegree g (s.lon g) > karakaDegree best (s.lon best) then
      bestKarakaAux s g gs
    else
      bestKarakaAux s best gs

/-- Ātmakāraka (graha with the highest karaka degree among scheme candidates). -/
def atmakaraka (s : EphemerisSnapshot) (scheme : KarakaScheme) : Graha :=
  bestKarakaAux s .sun (karakaCandidates scheme).tail

theorem bestKarakaAux_ge_best (s : EphemerisSnapshot) (best : Graha) (gs : List Graha) :
    karakaDegree best (s.lon best) ≤
      karakaDegree (bestKarakaAux s best gs) (s.lon (bestKarakaAux s best gs)) := by
  induction gs generalizing best with
  | nil =>
    exact Nat.le_refl _
  | cons g gs ih =>
    simp only [bestKarakaAux]
    by_cases h : karakaDegree g (s.lon g) > karakaDegree best (s.lon best)
    · simp only [if_pos h]
      exact Nat.le_trans (Nat.le_of_lt h) (ih g)
    · simp only [if_neg h]
      exact ih best

theorem bestKarakaAux_ge_mem (s : EphemerisSnapshot) (best : Graha) (gs : List Graha)
    (g : Graha) (hg : g ∈ gs) :
    karakaDegree g (s.lon g) ≤
      karakaDegree (bestKarakaAux s best gs) (s.lon (bestKarakaAux s best gs)) := by
  induction gs generalizing best with
  | nil =>
    cases hg
  | cons x xs ih =>
    simp only [bestKarakaAux]
    by_cases h : karakaDegree x (s.lon x) > karakaDegree best (s.lon best)
    · simp only [if_pos h]
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact bestKarakaAux_ge_best s _ xs
      · exact ih x hmem
    · simp only [if_neg h]
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact Nat.le_trans (by omega) (bestKarakaAux_ge_best s best xs)
      · exact ih best hmem

theorem atmakaraka_is_maximum (s : EphemerisSnapshot) (scheme : KarakaScheme)
    (g : Graha) (hg : g ∈ karakaCandidates scheme) :
    karakaDegree g (s.lon g) ≤
      karakaDegree (atmakaraka s scheme) (s.lon (atmakaraka s scheme)) := by
  have hcons : karakaCandidates scheme = .sun :: (karakaCandidates scheme).tail := by
    cases scheme <;> rfl
  rw [hcons] at hg
  rcases List.mem_cons.mp hg with rfl | hmem
  · exact bestKarakaAux_ge_best s .sun (karakaCandidates scheme).tail
  · exact bestKarakaAux_ge_mem s .sun (karakaCandidates scheme).tail g hmem

theorem bestKarakaAux_mem (s : EphemerisSnapshot) (best : Graha) (gs : List Graha) :
    bestKarakaAux s best gs = best ∨ bestKarakaAux s best gs ∈ gs := by
  induction gs generalizing best with
  | nil =>
    exact Or.inl rfl
  | cons x xs ih =>
    simp only [bestKarakaAux]
    by_cases h : karakaDegree x (s.lon x) > karakaDegree best (s.lon best)
    · simp only [if_pos h]
      rcases ih x with h1 | h2
      · rw [h1]
        exact Or.inr (List.Mem.head xs)
      · exact Or.inr (List.Mem.tail x h2)
    · simp only [if_neg h]
      rcases ih best with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.Mem.tail x h2)

theorem atmakaraka_mem_candidates (s : EphemerisSnapshot) (scheme : KarakaScheme) :
    atmakaraka s scheme ∈ karakaCandidates scheme := by
  have hcons : karakaCandidates scheme = .sun :: (karakaCandidates scheme).tail := by
    cases scheme <;> rfl
  rw [hcons]
  dsimp only [atmakaraka]
  rcases bestKarakaAux_mem s .sun (karakaCandidates scheme).tail with h1 | h2
  · rw [h1]
    exact List.Mem.head _
  · exact List.Mem.tail .sun h2

/-- Chara Dasha counting direction (K.N. Rao / Jaimini Sutras):
    forward for Aries (0), Leo (4), Virgo (5), Libra (6), Aquarius (10), Pisces (11). -/
def charaDashaForward (r : Rashi) : Bool :=
  match r.val with
  | 0 | 4 | 5 | 6 | 10 | 11 => true
  | _ => false

/-- Chara Dasha duration in years for `dashaSign` given its lord's sign `lordSign`. -/
def charaDashaYears (dashaSign lordSign : Rashi) : Nat :=
  if lordSign == dashaSign then
    12
  else if charaDashaForward dashaSign then
    (lordSign.val + 12 - dashaSign.val) % 12
  else
    (dashaSign.val + 12 - lordSign.val) % 12

theorem charaDashaYears_own_sign (r : Rashi) :
    charaDashaYears r r = 12 := by
  simp [charaDashaYears]

theorem charaDashaYears_bounds (dashaSign lordSign : Rashi) :
    1 ≤ charaDashaYears dashaSign lordSign ∧ charaDashaYears dashaSign lordSign ≤ 12 := by
  have hd := dashaSign.isLt
  have hl := lordSign.isLt
  unfold charaDashaYears
  by_cases h : (lordSign == dashaSign) = true
  · simp only [if_pos h]
    omega
  · have hne : lordSign.val ≠ dashaSign.val := by
      intro hval
      exact h (beq_iff_eq.mpr (Fin.ext hval))
    simp only [if_neg h]
    by_cases hf : charaDashaForward dashaSign = true
    · simp only [if_pos hf]
      omega
    · simp only [if_neg hf]
      omega

end Jyotish
