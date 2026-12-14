# JyotiṣaLean (ज्योतिषलीन)

**Machine-Checked Parāśari & Jaimini Jyotiṣa Kernel in Lean 4.24.0 (Zero Mathlib)**

Live Research Preview Monograph: **[https://jyotisalean.entradox.workers.dev](https://jyotisalean.entradox.workers.dev)**

JyotiṣaLean is an independent, open-source Lean 4.24.0 formalization of classical *Parāśari* and *Jaimini* Jyotiṣa arithmetic, divisional charts, conservation invariants, and stratified defeasible cancellation (*Bhanga*) rules. Its compiled native certificate binary (`jyotish-cert`) powers the verification kernels behind **Anagata** and **Adhyayana**.


## Verified v2 Kernel Metrics

Every metric below is extracted directly from the Lean 4.24.0 build (`39/39` Lake build jobs passing) and audited by `tools/axiom_gate.py` and `Jyotish/Campaign/AxiomAudit.lean`:

| Metric | Value |
| :--- | ---: |
| Lean Version | `4.24.0` (zero Mathlib) |
| `.lean` Source Files | `19` |
| Lines of Code (LOC) | `1,895` |
| Proved Theorems | `107` |
| Definitions | `161` |
| `sorry` / `admit` / `native_decide` | `0` / `0` / `0` |
| Custom Axioms | `0` |
| Audited Flagship Theorems (`#print axioms`) | `22` (`[propext, Quot.sound, Classical.choice]` only) |


## Three-Layer Architecture

JyotiṣaLean enforces a strict separation between continuous astronomical physics, discrete symbolic calculation, and natural-language generation:

| Layer | Role | Trust & Verification Boundary |
| :--- | :--- | :--- |
| **1. Continuous Ephemeris** | Computes sidereal planetary longitudes from time and location (e.g., JPL DE421/DE440 via Skyfield or Swiss Ephemeris). | **Trusted Ephemeris Boundary** — numerical N-body integration and historical timezone/LMT records live outside Lean. |
| **2. Discrete Verified Kernel** | Quantizes longitudes into exact integer arcseconds (`Fin 1296000`), computes Vargas, Nakshatras, Ashtakavarga, Dashas, Shadbala, Jaimini, and stratified Yoga/Dosha cancellations, and emits JSON certificates via `jyotish-cert`. | **Machine-Checked in Lean 4.24.0** — `107` proved theorems, `0 sorry`, `0 native_decide`, `0` custom axioms. |
| **3. Constrained LLM Narrator** | Generates human-readable interpretations conditioned on the kernel's certified facts and validated against `jyotish-cert`. | **Bounded, Not Proved** — catches hallucinated placements, tampered `SAV ≠ 337` totals, and asserted cancelled doshas (e.g., claiming active Mangal Dosha when cancelled) before prose reaches the user. |


## What Is Formalized

### Core & School Parameters
- **`Jyotish/Core.lean`**: Exact integer arcsecond representation (`Fin 1296000`, `1,296,000″ = 360°`), eliminating IEEE-754 floating-point boundary drift across divisional charts and padas; typed `TraditionProfile` exposing `OQ-01`–`OQ-12` classical school parameters; `ketu_six_signs_from_rahu`.

### Tier 1 — Foundational Sidereal Calculations & Conservation Laws
- **Vargas (D1–D60)** (`Jyotish/Tier1/Varga.lean`): Divisional chart mappings across D1 through D60, including `navamsha_eq_nakshatra_pada` proving structural equivalence between D9 Navamsha and the 108-pada zodiac cycle.
- **Nakshatras** (`Jyotish/Tier1/Nakshatra.lean`): 27 Nakshatras and 108 Padas (`12,000″` per pada, `48,000″` per Nakshatra).
- **Ephemeris Boundary Stability Certificates** (`Jyotish/Tier1/Stability.lean`): Proves `rashi_stable_within_delta` (D1), Navamsha stability (D9), and `d60_stable_within_delta` (D60 Shashtiamsha) — certifying when a planet is far enough from a sign/division edge that ±δ arcseconds of ephemeris uncertainty cannot flip its placement.
- **Planetary Dignity** (`Jyotish/Tier1/Dignity.lean`): *Bṛhat Parāśara Horā Śāstra* (BPHS) Ch. 3 v.51–54 dignity rules, including `bphs_3_51_moon_cancer_override` (resolving Moon's Own-sign vs. Moolatrikona classification in Cancer and Taurus >3°).
- **Drishti** (`Jyotish/Tier1/Drishti.lean`): Graha Drishti and Rashi Drishti aspect symmetry proofs.
- **Gochara & Vipareetha Vedha** (`Jyotish/Tier1/Gochara.lean`): Transit beneficence tables and `d1447_vipareetha_asymmetry_fixed` (proved with zero axioms).
- **Ashtakavarga Conservation** (`Jyotish/Tier1/Ashtakavarga.lean`): Universal conservation of Sarvashtakavarga `sav_total_always_337` and all 7 Bhinnashtakavarga totals for *every* possible `EphemerisSnapshot` via cyclic shift invariance.
- **120-Year Vimshottari Dasha** (`Jyotish/Tier1/Dasha.lean`): Exact integer-tick rational partition (`48,000` ticks/year; `5,760,000` ticks = 120 years) with zero leap-year or float drift, proving `mahadashaSpans_total_120yr` and `mahadashaSpans_contiguous` via linear `mkSpansFrom` recursion.

### Tier 2 — Strictly Stratified Defeasible Rule Engine
- **Stratified Cancellation Semantics** (`Jyotish/Tier2/RuleEngine.lean`): Formalizes classical *Bhanga* (rule cancellation) as a strictly stratified defeasible logic, proving `cancelled_overrides_active` and `canonicalYogaRules_strictly_stratified` (termination and determinism guaranteed by acyclicity).
- **Canonical Yogas & Doshas** (`Jyotish/Tier2/Yogas.lean`): Formal predicates for Ruchaka, Shasha, Gajakesari, Budhaditya, Chandra Mangala, Pravrajya, Neecha Bhanga, Mangal Dosha (and exaltation/own-sign cancellation), and Kemadruma (and Kemadruma Bhanga).

### Tier 3 — Planetary Strength (Shadbala) & Jaimini
- **Shadbala Virupa Bounds** (`Jyotish/Tier3/Shadbala.lean`): Fixed-point integer Virupa formalization of Uchcha Bala (`uchchaBala_le_60`, exact exaltation = `60`, debilitation = `0`), Dig Bala (`digBala_le_60`), Naisargika Bala (`naisargika_strict_hierarchy`, zero axioms), BPHS minimum thresholds, and `coreShadbala_le_180`.
- **Jaimini System** (`Jyotish/Tier3/Jaimini.lean`): Explicit `OQ-12` 7-vs-8 Carakāraka scheme switch (`atmakaraka_is_maximum`, `atmakaraka_mem_candidates`, `ketu_never_karaka`) and Chara Dasha sign duration bounds (`charaDashaYears_bounds`).

### Campaign — 1962 Stellium Derivation & Adversarial Challenge Suite
- **February 4–5, 1962 Capricorn *Aṣṭagraha* Stellium** (`Jyotish/Campaign/Stellium1962.lean`): End-to-end machine-checked derivation of the 8-body Capricorn Stellium (`stellium1962_eight_bodies_in_capricorn`, `stellium1962_cancellations_override`), producing 9 active rules and 3 cancelled rules (`MANGAL_DOSHA`, `JUPITER_DEBILITATED`, `KEMADRUMA`).
- **Certification & Tamper/Hallucination Challenge** (`Jyotish/Campaign/Certification.lean`, `Jyotish/Campaign/Challenge.lean`): Proves `certifyChart_sav_337`, `reject_tampered_sav_ne_337`, and `reject_hallucinated_1962_mangal_dosha_active` across 7 adversarial test cases executable through `jyotish-cert`.
- **Axiom Audit** (`Jyotish/Campaign/AxiomAudit.lean`): Runs `#print axioms` on 22 flagship theorems spanning every tier.


## Module Breakdown

| File | LOC | Theorems | Defs | Role |
| :--- | ---: | ---: | ---: | :--- |
| `Jyotish.lean` | 16 | 0 | 0 | Root library export |
| `Jyotish/Core.lean` | 194 | 8 | 36 | `Fin 1296000`, core types, `TraditionProfile` |
| `Jyotish/Tier1/Varga.lean` | 107 | 7 | 10 | Vargas D1–D60, Navamsha-pada equivalence |
| `Jyotish/Tier1/Nakshatra.lean` | 39 | 2 | 6 | 27 Nakshatras & 108 Padas |
| `Jyotish/Tier1/Stability.lean` | 110 | 6 | 7 | D1, D9, D60 ±δ boundary stability certificates |
| `Jyotish/Tier1/Dignity.lean` | 151 | 6 | 7 | BPHS Ch. 3 v.51–54 planetary dignity |
| `Jyotish/Tier1/Drishti.lean` | 34 | 3 | 2 | Graha & Rashi Drishti symmetry |
| `Jyotish/Tier1/Gochara.lean` | 65 | 2 | 5 | Transit Vedha & Vipareetha Vedha |
| `Jyotish/Tier1/Ashtakavarga.lean` | 173 | 10 | 9 | Universal `SAV = 337` & 7 BAV totals |
| `Jyotish/Tier1/Dasha.lean` | 149 | 9 | 14 | 120-year Vimshottari Dasha partition |
| `Jyotish/Tier2/RuleEngine.lean` | 98 | 5 | 11 | Stratified defeasible cancellation engine |
| `Jyotish/Tier2/Yogas.lean` | 71 | 5 | 15 | Canonical Yogas, Doshas & Bhanga rules |
| `Jyotish/Tier3/Shadbala.lean` | 142 | 10 | 8 | Fixed-point Virupa Shadbala bounds |
| `Jyotish/Tier3/Jaimini.lean` | 174 | 11 | 8 | `OQ-12` 7-vs-8 Carakāraka & Chara Dasha |
| `Jyotish/Campaign/Stellium1962.lean` | 115 | 12 | 4 | 1962 Capricorn *Aṣṭagraha* Stellium proofs |
| `Jyotish/Campaign/Certification.lean` | 81 | 3 | 5 | Chart certificate assembly & invariants |
| `Jyotish/Campaign/Challenge.lean` | 57 | 8 | 2 | 7-case tamper & hallucination rejection suite |
| `Jyotish/Campaign/AxiomAudit.lean` | 39 | 0 | 0 | `#print axioms` audit of 22 flagship theorems |
| `Main.lean` | 80 | 0 | 12 | Native `jyotish-cert` CLI entry point |
| **Total** | **1,895** | **107** | **161** | **0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms** |


## Epistemic Honesty: The 18-Part Verification Contract

JyotiṣaLean does **not** claim that "astrology is mathematically proved" or that it produces "zero-hallucination AI." Formal verification proves internal consistency of a discrete rule specification — nothing more, and nothing less.

The full **18-Part Verification Contract** (also published at [https://jyotisalean.entradox.workers.dev/contract](https://jyotisalean.entradox.workers.dev/contract)) classifies every requirement into four explicit buckets: **6 Met**, **4 Partial**, **3 Open**, and **5 Permanently Blocked**.

| # | Status | Contract Item | Scope & Boundary |
| ---: | :--- | :--- | :--- |
| 1 | **Met** | Zero `sorry` / `admit` / `native_decide` / custom axioms | Verified across all 19 Lean 4.24.0 files (`1,895` LOC, `107` theorems) via `axiom_gate.py` and `#print axioms`. |
| 2 | **Met** | Exact integer arcsecond arithmetic (`Fin 1296000`) | Eliminates IEEE-754 floating-point boundary drift across D1–D60 and 108 Nakshatra Padas. |
| 3 | **Met** | Universal Ashtakavarga `SAV = 337` & 7 BAV totals | Proved universally for every `EphemerisSnapshot` via cyclic shift invariance (`sav_total_always_337`). |
| 4 | **Met** | Vimshottari 120-year contiguous exact-rational partition | Exact integer ticks (`48,000` ticks/yr; `5,760,000` ticks = 120 yrs) with zero leap-year or float drift. |
| 5 | **Met** | Acyclic stratified cancellation semantics (*Bhanga*) | Proved `cancelled_overrides_active` and `canonicalYogaRules_strictly_stratified`. |
| 6 | **Met** | Kernel rejection of false placements, `SAV ≠ 337` & cancelled doshas | 7/7 Challenge suite assertions proved in Lean 4 and executable via `jyotish-cert`. |
| 7 | **Partial** | 1,000-chart differential parity harness | 1,000/1,000 exact match against the reference Python engine (50 boundary cases + 950 zodiac sweeps); 156 documented BPHS Ch. 3 v.51–54 Moon dignity divergences vs. `jyotishganit 0.1.7`. |
| 8 | **Partial** | ±60″ ephemeris stability certificates | Proved for D1 Rashi, D9 Navamsha, and D60 Shashtiamsha; Bhava Chalita stability remains in progress. |
| 9 | **Partial** | Typed `TraditionProfile` covering `OQ-01`..`OQ-12` | 6 school switches executable in `Core.lean`; 6 remaining on roadmap. |
| 10 | **Partial** | Production LLM grounding-validator sidecar | Integrated as a verification sidecar for Anagata and Adhyayana readings; broader rule-claim coverage ongoing. |
| 11 | **Open** | Complete 6-fold Shadbala in fixed-point Virupas | Uchcha, Dig, and Naisargika Bala bounds proved in `Tier3/Shadbala.lean`; Kala, Chesta, and Drik Bala remain open. |
| 12 | **Open** | Complete Jaimini suite (Argala & full Chara Dasha) | Rashi Drishti symmetry, `OQ-12` 7-vs-8 Carakāraka, and Chara Dasha bounds proved; Argala and Karakamsha rules remain open. |
| 13 | **Open** | Tajika solar return, Muntha & Sahamas | Requires solar-return root-finding tolerance bounds at the ephemeris boundary. |
| 14 | **Permanently Blocked** | *Paramparā* / living pandit scholarly consensus | Permanently outside machine proof. |
| 15 | **Permanently Blocked** | JPL DE421/DE440 numerical N-body integration | Permanently outside the Lean discrete kernel boundary. |
| 16 | **Permanently Blocked** | Hospital clock accuracy & historical DST/LMT records | Permanently outside formal proof. |
| 17 | **Permanently Blocked** | Natural-language reading faithfulness & tone | Lean verifies structured claims, never free-form LLM prose nuance. |
| 18 | **Permanently Blocked** | Predictive or empirical validity of astrology | Permanently outside mathematics. |


## Build & Verification

Requires Lean `4.24.0` (managed automatically by `elan` via `lean-toolchain`) and Python 3.10+.

Install `elan` if not already present:

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
```

Compile the full Lean 4.24.0 kernel and native `jyotish-cert` binary (`39/39` Lake build jobs):

```sh
lake build
```

Run the automated purity and axiom gate (`0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms):

```sh
python3 tools/axiom_gate.py
```

Audit all 22 flagship theorems directly with Lean's `#print axioms`:

```sh
lake env lean Jyotish/Campaign/AxiomAudit.lean
```

Run the compiled `jyotish-cert` binary on a chart or claim check:

```sh
.lake/build/bin/jyotish-cert --help
```


## License

Released under the [MIT License](LICENSE). Copyright (c) 2026 Abhishek Sharma / JyotiṣaLean Contributors.
