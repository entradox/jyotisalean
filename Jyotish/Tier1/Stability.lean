import Jyotish.Core
import Jyotish.Tier1.Varga

namespace Jyotish

def distToRashiEdge (lon : Arcsec) : Nat :=
  let rem := lon.val % 108000
  min rem (108000 - 1 - rem)

def distToPadaEdge (lon : Arcsec) : Nat :=
  let rem := lon.val % 12000
  min rem (12000 - 1 - rem)

theorem no_wraparound_rashi (lon : Arcsec) (δ : Int)
    (hδ : δ.natAbs ≤ distToRashiEdge lon) :
    0 ≤ (lon.val : Int) + δ ∧ (lon.val : Int) + δ < 1296000 := by
  simp only [distToRashiEdge, Nat.min_def] at hδ
  have hlt := lon.isLt
  split at hδ <;> omega

theorem no_wraparound_pada (lon : Arcsec) (δ : Int)
    (hδ : δ.natAbs ≤ distToPadaEdge lon) :
    0 ≤ (lon.val : Int) + δ ∧ (lon.val : Int) + δ < 1296000 := by
  simp only [distToPadaEdge, Nat.min_def] at hδ
  have hlt := lon.isLt
  split at hδ <;> omega

theorem rashi_stable_within_delta (lon : Arcsec) (δ : Int)
    (hδ : δ.natAbs ≤ distToRashiEdge lon) :
    rashiOf (shiftArcsec lon δ) = rashiOf lon := by
  have hnw := no_wraparound_rashi lon δ hδ
  unfold rashiOf shiftArcsec
  apply Fin.ext
  dsimp only
  have hmod : ((lon.val : Int) + δ) % 1296000 = (lon.val : Int) + δ :=
    Int.emod_eq_of_lt hnw.1 hnw.2
  rw [hmod]
  simp only [distToRashiEdge, Nat.min_def] at hδ
  split at hδ <;> omega

theorem d9_stable_within_delta (lon : Arcsec) (δ : Int)
    (hδ : δ.natAbs ≤ distToPadaEdge lon) :
    vargaD9 (shiftArcsec lon δ) = vargaD9 lon := by
  have hnw := no_wraparound_pada lon δ hδ
  unfold vargaD9 shiftArcsec
  apply Fin.ext
  dsimp only
  have hmod : ((lon.val : Int) + δ) % 1296000 = (lon.val : Int) + δ :=
    Int.emod_eq_of_lt hnw.1 hnw.2
  rw [hmod]
  simp only [distToPadaEdge, Nat.min_def] at hδ
  split at hδ <;> omega

inductive StabilityStatus where
  | certifiedStable (marginArcsec : Nat)
  | boundarySensitive (body : String) (varga : String) (marginArcsec : Nat)
  deriving Repr, DecidableEq

def checkRashiStability (body : String) (lon : Arcsec) (maxDelta : Nat) : StabilityStatus :=
  let margin := distToRashiEdge lon
  if maxDelta ≤ margin then .certifiedStable margin else .boundarySensitive body "D1" margin

def checkD9Stability (body : String) (lon : Arcsec) (maxDelta : Nat) : StabilityStatus :=
  let margin := distToPadaEdge lon
  if maxDelta ≤ margin then .certifiedStable margin else .boundarySensitive body "D9" margin

/-- Distance in arcseconds from `lon` to the nearest boundary of its 1,800″ D60 (Shashtiamsha) division. -/
def distToD60Edge (lon : Arcsec) : Nat :=
  let rem := lon.val % 1800
  min rem (1800 - 1 - rem)

/-- Any perturbation within `distToD60Edge` cannot cross 0″ or 1,296,000″. -/
theorem no_wraparound_d60 (lon : Arcsec) (δ : Int)
    (hδ : δ.natAbs ≤ distToD60Edge lon) :
    0 ≤ (lon.val : Int) + δ ∧ (lon.val : Int) + δ < 1296000 := by
  have hlt : lon.val < 1296000 := lon.isLt
  simp only [distToD60Edge, Nat.min_def] at hδ
  split at hδ <;> omega

/-- Perturbing `lon` by `δ` within `distToD60Edge lon` preserves the Shashtiamsha (D60). -/
theorem d60_stable_within_delta (lon : Arcsec) (δ : Int)
    (hδ : δ.natAbs ≤ distToD60Edge lon) :
    vargaD60 (shiftArcsec lon δ) = vargaD60 lon := by
  have hnw := no_wraparound_d60 lon δ hδ
  unfold vargaD60 vargaPart rashiOf arcsecInRashi shiftArcsec
  apply Fin.ext
  dsimp only
  rw [Int.emod_eq_of_lt hnw.1 hnw.2]
  have hpart : ∀ x : Nat, ((x % 108000) * 60) / 108000 = (x % 108000) / 1800 := by
    intro x
    omega
  rw [hpart, hpart]
  simp only [distToD60Edge, Nat.min_def] at hδ
  have hbucket : ((lon.val : Int) + δ).toNat / 1800 = lon.val / 1800 := by
    split at hδ <;> omega
  have hrashi : ((lon.val : Int) + δ).toNat / 108000 = lon.val / 108000 := by
    omega
  have hsub : ((lon.val : Int) + δ).toNat % 108000 / 1800 = lon.val % 108000 / 1800 := by
    omega
  rw [hrashi, hsub]

/-- Classify D60 (Shashtiamsha) stability against a birth-time / ephemeris uncertainty bound `maxDelta`. -/
def checkD60Stability (body : String) (lon : Arcsec) (maxDelta : Nat) : StabilityStatus :=
  let margin := distToD60Edge lon
  if maxDelta ≤ margin then
    .certifiedStable margin
  else
    .boundarySensitive body "D60" margin

end Jyotish
