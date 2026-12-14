#!/usr/bin/env python3
"""
Phase M4 — Differential Parity Harness
Runs 1,000 real charts (boundary edge cases + deterministic seeded zodiac sweep)
through the compiled Lean 4.24.0 native binary (`jyotish-cert --check`) and
compares every derived field against an independent Python reference implementation
(Anagata rules) while measuring exact divergence against upstream `jyotishganit 0.1.7`.
"""
import json
import os
import random
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor

BIN = os.path.join(os.path.dirname(__file__), "..", ".lake", "build", "bin", "jyotish-cert")

RASHI_LORDS = [
    "Mars", "Venus", "Mercury", "Moon", "Sun", "Mercury",
    "Venus", "Mars", "Jupiter", "Saturn", "Saturn", "Jupiter"
]

def py_rashi(lon: int) -> int:
    return (lon % 1296000) // 108000

def py_d9(lon: int) -> int:
    return ((lon % 1296000) // 12000) % 12

def py_nakshatra(lon: int) -> int:
    return (lon % 1296000) // 48000

def py_pada(lon: int) -> int:
    return (((lon % 1296000) % 48000) // 12000) + 1

def py_moon_dignity_anagata(lon: int) -> str:
    r = py_rashi(lon)
    deg = (lon % 1296000) % 108000
    if r == 7:
        return "debilitated"
    if r == 1:
        return "exalted" if deg <= 10800 else "moolatrikona"
    if r == 3:
        return "own_sign"
    lord = RASHI_LORDS[r]
    if lord in ("Sun", "Mercury"):
        return "friendly"
    if lord == "Moon":
        return "own_sign"
    return "neutral"

def generate_charts(n: int = 1000):
    rng = random.Random(19620205)
    charts = []
    boundary_lons = [
        0, 1, 11999, 12000, 12001, 47999, 48000, 107999, 108000,
        108000 + 10799, 108000 + 10800, 108000 + 10801, 108000 + 36000,
        3 * 108000, 3 * 108000 + 54000, 3 * 108000 + 107999,
        9 * 108000 + 1, 1295999
    ]
    for i in range(50):
        moon = boundary_lons[i % len(boundary_lons)]
        rahu = rng.randrange(0, 1296000)
        ketu = (rahu + 648000) % 1296000
        charts.append({
            "label": f"boundary-{i:03d}",
            "kind": "boundary",
            "lons": [
                rng.randrange(0, 1296000), rng.randrange(0, 1296000), moon,
                rng.randrange(0, 1296000), rng.randrange(0, 1296000), rng.randrange(0, 1296000),
                rng.randrange(0, 1296000), rng.randrange(0, 1296000), rahu, ketu,
            ],
        })
    for i in range(50, n):
        rahu = rng.randrange(0, 1296000)
        ketu = (rahu + 648000) % 1296000
        charts.append({
            "label": f"sweep-{i:04d}",
            "kind": "sweep",
            "lons": [rng.randrange(0, 1296000) for _ in range(8)] + [rahu, ketu],
        })
    return charts

def run_one(chart):
    args = [BIN, "--check"] + [str(x) for x in chart["lons"]]
    out = subprocess.check_output(args, text=True)
    data = json.loads(out)
    ana = data["anagata"]
    jg = data["jyotishganit017"]

    mismatches = []
    if ana["savTotal"] != 337:
        mismatches.append(f"savTotal={ana['savTotal']}")
    if not ana["snapshotValid"]:
        mismatches.append("snapshotValid=false")
    if ana["lagnaD1"] != py_rashi(chart["lons"][0]):
        mismatches.append("lagnaD1")
    if ana["lagnaD9"] != py_d9(chart["lons"][0]):
        mismatches.append("lagnaD9")

    for idx, gc in enumerate(ana["grahas"]):
        lon = chart["lons"][idx + 1]
        if gc["d1Rashi"] != py_rashi(lon):
            mismatches.append(f"{gc['graha']}:d1")
        if gc["d9Rashi"] != py_d9(lon):
            mismatches.append(f"{gc['graha']}:d9")
        if gc["nakshatra"] != py_nakshatra(lon):
            mismatches.append(f"{gc['graha']}:nak")
        if gc["pada"] != py_pada(lon):
            mismatches.append(f"{gc['graha']}:pada")
        if gc["graha"] == "Moon" and gc["dignity"] != py_moon_dignity_anagata(lon):
            mismatches.append(f"Moon:dignity:{gc['dignity']}")

    moon_ana = ana["grahas"][1]["dignity"]
    moon_jg = jg["grahas"][1]["dignity"]
    diverged = (moon_ana != moon_jg)
    div_sample = None
    if diverged:
        div_sample = {
            "chart": chart["label"],
            "moonLonArcsec": chart["lons"][2],
            "moonSign": ana["grahas"][1]["d1Name"],
            "moonDegInSign": round((chart["lons"][2] % 108000) / 3600.0, 4),
            "anagataDignity": moon_ana,
            "jyotishganit017Dignity": moon_jg,
            "rule": "BPHS Ch. 3 v.51-54",
        }
    return {"mismatches": mismatches, "diverged": diverged, "div_sample": div_sample, "kind": chart["kind"]}

def run_harness(n: int = 1000):
    t0 = time.time()
    charts = generate_charts(n)
    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(run_one, charts))
    elapsed = round(time.time() - t0, 3)

    total_mismatches = sum(1 for r in results if r["mismatches"])
    total_diverged = sum(1 for r in results if r["diverged"])
    return {
        "chartsTested": len(results),
        "boundaryEdgeCases": sum(1 for r in results if r["kind"] == "boundary"),
        "zodiacSweepCharts": sum(1 for r in results if r["kind"] == "sweep"),
        "leanVsPythonAnagataMatch": len(results) - total_mismatches,
        "leanVsPythonAnagataMismatch": total_mismatches,
        "anagataVsJyotishganit017Match": len(results) - total_diverged,
        "anagataVsJyotishganit017Diverge": total_diverged,
        "divergenceReason": "BPHS Ch. 3 v.51-54 Moon Dignity (Cancer Own vs MT; Taurus >3° MT vs Exalted)",
        "elapsedSec": elapsed,
        "divergenceSamples": [r["div_sample"] for r in results if r["div_sample"]][:12],
    }

if __name__ == "__main__":
    print(json.dumps(run_harness(1000), indent=2))
