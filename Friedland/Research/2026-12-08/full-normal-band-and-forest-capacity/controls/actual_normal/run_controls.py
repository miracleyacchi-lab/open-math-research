"""Run the fixed seeded controls and preserve the one observed rank drop.

The w2/q2/p2/k3 coordinate repair is explicit, not a random retry.
Use --reuse-initial only to append the repair to existing initial outputs.
"""
from pathlib import Path
import argparse
import json
import time

import verify_full_band as controls


HERE = Path(__file__).resolve().parent
REPAIR_SHAPE = (2, 2, 2, 3)


def coordinate_repair():
    original = controls.configuration(REPAIR_SHAPE)
    cfg = dict(original)
    cfg.update({
        "attempt": 1,
        "initial_configuration_sha256": controls.digest(original),
        "initial_fixed_seed_integer": original["coefficient_seed_integer"],
        "coefficient_seed_integer": None,
        "seed_derivation": None,
        "rng": "None: explicit coordinate construction, no resampling",
        "coefficient_interval_inclusive": [0, 1],
        "U": [[[1, 0, 0]], [[0, 1, 0]]],
        "v_coefficients": [[[1], [1]], [[1], [1]]],
        "repair_reason": "Initial v[0][1][0]=0 makes one differential row zero; both reductions have rank 3 instead of 4.",
        "repair_rank_argument": "ell_0=(1,1), ell_1=(1,2) form a basis; U_0=e_0 and U_1=e_1 are independent, so their four tensor products are independent over Q and both fields.",
    })
    return cfg


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reuse-initial", action="store_true")
    parser.add_argument("--output", type=Path, default=HERE / "results")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    if not args.reuse_initial:
        # A return code of 1 preserves rank drops; the records below decide
        # whether the focused required-shape controls have been completed.
        controls.main(["--output", str(args.output)])
    initial = json.loads((args.output / "verification.json").read_text())
    initial_records = [json.loads((args.output / r["result_file"]).read_text())
                       for r in initial["controls"]]
    assert len(initial_records) == 39
    cfg = coordinate_repair()
    repaired = []
    for prime in controls.PRIMES:
        started = time.perf_counter()
        result = controls.finite_control(cfg, prime)
        result["elapsed_seconds"] = round(time.perf_counter() - started, 6)
        result["configuration"] = cfg
        result["configuration_sha256"] = controls.digest(cfg)
        filename = controls.case_name(REPAIR_SHAPE) + f"_coordinate_repair_mod_{prime}.json"
        (args.output / filename).write_text(json.dumps(result, indent=2) + "\n")
        repaired.append(dict(result, result_file=filename))
        print(f"{filename}: {result['status']} rank {result['differential_rank']}/"
              f"{result['expected_differential_rank']}", flush=True)
    records = initial_records + repaired
    failures = [r for r in records if r["status"] != "PASS"]
    expected_failure_records = (
        len(failures) == 2
        and {r["prime"] for r in failures} == set(controls.PRIMES)
        and all(tuple(r["configuration"]["shape_w_q_p_k"]) == REPAIR_SHAPE
                and r["configuration"]["attempt"] == 0
                and r["status"] == "RANK_DROP"
                and r["differential_rank"] == 3
                and r["expected_differential_rank"] == 4 for r in failures)
    )
    coverage = []
    for shape in controls.CASES:
        passing = [r for r in records if r["prime"] is not None and r["status"] == "PASS"
                   and tuple(r["configuration"]["shape_w_q_p_k"]) == shape]
        shared_configs = {r["configuration_sha256"] for r in passing
                          if {s["prime"] for s in passing
                              if s["configuration_sha256"] == r["configuration_sha256"]}
                          == set(controls.PRIMES)}
        coverage.append({"shape_w_q_p_k": list(shape),
                         "same_rational_configuration_passes_both_primes": bool(shared_configs),
                         "passing_configuration_sha256": sorted(shared_configs)})
    all_raw_equal = all(r.get("raw_equals_predicted_entrywise", False) for r in records)
    rational_pass = sum(r["prime"] is None and r["status"] == "PASS" for r in records) == 3
    complete = (expected_failure_records and all_raw_equal and rational_pass
                and all(r["same_rational_configuration_passes_both_primes"] for r in coverage))
    summary = {
        "status": "COMPLETE_WITH_RECORDED_RANK_DROP" if complete else "INCOMPLETE",
        "initial_summary": "verification.json", "initial_status": initial["status"],
        "initial_fixed_seed_systems": len(initial_records),
        "initial_passed_systems": sum(r["status"] == "PASS" for r in initial_records),
        "initial_rank_drop_systems": sum(r["status"] == "RANK_DROP" for r in initial_records),
        "explicit_coordinate_repair_systems": len(repaired),
        "total_systems": len(records),
        "total_passed_systems": sum(r["status"] == "PASS" for r in records),
        "total_finite_field_systems": sum(r["prime"] is not None for r in records),
        "total_rational_systems": sum(r["prime"] is None for r in records),
        "all_raw_matrices_equal_predicted_entrywise": all_raw_equal,
        "total_entry_comparisons": sum(r.get("entry_comparisons", 0) for r in records),
        "sum_individual_control_seconds": round(sum(r["elapsed_seconds"] for r in records), 6),
        "rank_drop_preserved_and_explained": expected_failure_records,
        "random_resampling_attempts": 0,
        "coverage": coverage,
        "repair_controls": [{key: value for key, value in r.items()
                             if key not in ("configuration", "raw_derivative")}
                            for r in repaired],
        "scope": "Regression controls linking the proved full-normal-band formula to actual rank-one equations. The two initial rank-drop records are retained; completion means every required shape has one common rational maximal-rank witness at both primes, plus all three exact Q controls.",
    }
    (args.output / "overall_verification.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{summary['status']}: {summary['total_systems']} raw systems, "
          f"{summary['total_entry_comparisons']} entry comparisons; initial failures retained", flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
