"""Three fixed actual full-tangent/first-arm controls, with every E prefix.

The integer factors are fixed once per shape and reduced in both fields.
All three full-tangent arms are built literally, retaining their redundant
directions.  Only a previously audited fast elimination function is reused.
No resampling, parameter scan, or general theorem is part of this driver.
"""
from pathlib import Path
from random import Random
import argparse
import hashlib
import json
import platform
import time

import numpy as np
from linear_algebra import rref


BASE_SEED = 20261208
PRIMES = (1009, 1013)
CASES = ((4, 4, 6, 0), (5, 4, 6, 0), (11, 11, 15, 6))
NONZERO = tuple(range(-9, 0)) + tuple(range(1, 10))


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def configuration(shape):
    b, c, t, emax = shape
    text = f"dependent-receiver-control-v1:{BASE_SEED}:{b}:{c}:{t}:{emax}"
    seed = int.from_bytes(hashlib.sha256(text.encode()).digest()[:8], "big")
    rng = Random(seed)

    def vector(dimension):
        # A nonzero first coordinate guarantees a nonzero actual factor,
        # without drawing again or conditioning on a rank observation.
        return [rng.choice(NONZERO)] + [rng.randint(-9, 9) for _ in range(dimension - 1)]

    points = [{"A": vector(3), "B": vector(b), "C": vector(c)} for _ in range(t)]
    probes = [{"B": vector(b), "C": vector(c)} for _ in range(emax)]
    return {"shape_b_c_t_Emax": list(shape), "base_seed": BASE_SEED,
            "seed_derivation": text, "coefficient_seed_integer": str(seed),
            "rng": "Python random.Random (MT19937)",
            "factor_recipe": "Generate own points in A,B,C order, then probes in B,C order. Each vector's first coordinate is a uniform choice in {-9,...,-1,1,...,9}; remaining coordinates are uniform integers in [-9,9].",
            "attempt": 0, "resampling_attempts": 0,
            "actual_own_points": points, "actual_A_only_probes": probes}


def tensor(a, b, c):
    # Independent literal outer-product construction.  No block decomposition,
    # quotient map, normal-space formula, or expected-rank expression enters.
    return [aa * bb * cc for aa in a for bb in b for cc in c]


def unit(dimension, position):
    return [int(i == position) for i in range(dimension)]


def raw_vectors(cfg):
    b, c, t, emax = cfg["shape_b_c_t_Emax"]
    full_tangents = []
    for point in cfg["actual_own_points"]:
        a, y, z = point["A"], point["B"], point["C"]
        full_tangents.extend(tensor(unit(3, i), y, z) for i in range(3))
        full_tangents.extend(tensor(a, unit(b, i), z) for i in range(b))
        full_tangents.extend(tensor(a, y, unit(c, i)) for i in range(c))
    first_arms = [[tensor(unit(3, i), probe["B"], probe["C"]) for i in range(3)]
                  for probe in cfg["actual_A_only_probes"]]
    assert len(full_tangents) == t * (3 + b + c)
    assert len(first_arms) == emax
    assert all(len(row) == 3 * b * c for row in full_tangents)
    return full_tangents, first_arms


def run_one(cfg, prime):
    started = time.perf_counter()
    b, c, t, emax = cfg["shape_b_c_t_Emax"]
    ambient = 3 * b * c
    own, probes = raw_vectors(cfg)
    all_rows = list(own)
    prefixes = []
    for E in range(emax + 1):
        if E:
            block = probes[E - 1]
            all_rows.extend(block)
        basis, pivots = rref(np.array(all_rows, dtype=np.int64) % prime, prime)
        rank_value = len(pivots)
        expected = min(ambient, t * (b + c + 1) + 3 * E)
        status = "PASS" if rank_value == expected else "RANK_DROP" if rank_value < expected else "OVER_EXPECTED_RANK"
        prefixes.append({"E": E, "actual_rank": rank_value, "expected_rank": expected,
                         "corank": ambient - rank_value,
                         "literal_Jacobian_shape": [ambient, len(all_rows)],
                         "integer_vector_rows_sha256": digest(all_rows),
                         "modular_vector_rows_sha256": digest((np.array(all_rows, dtype=np.int64) % prime).tolist()),
                         "echelon_basis_sha256": digest(basis.tolist()),
                         "pivot_tensor_coordinates": pivots, "status": status})
    return {"status": "PASS" if all(r["status"] == "PASS" for r in prefixes) else "OBSERVED_FAILURE",
            "field_prime": prime, "configuration": cfg, "configuration_sha256": digest(cfg),
            "basis_order": "lexicographic A,B,C coordinates; each stored vector is one Jacobian column",
            "column_order": "Own points in order, all A arms then B arms then C arms per point; then A-only probe blocks in order",
            "retains_all_three_arms_and_two_redundant_directions_per_point": True,
            "ambient_dimension": ambient,
            "unclipped_expected_corank_at_E0": ambient - t * (b + c + 1),
            "prefixes": prefixes, "elapsed_seconds": round(time.perf_counter() - started, 6)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("results"))
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    controls = []
    for shape in CASES:
        cfg = configuration(shape)
        for prime in PRIMES:
            record = run_one(cfg, prime)
            b, c, t, emax = shape
            filename = f"b{b}_c{c}_t{t}_E{emax}_mod_{prime}.json"
            (args.output / filename).write_text(json.dumps(record, indent=2) + "\n")
            summary = {"shape_b_c_t_Emax": list(shape), "prime": prime,
                       "coefficient_seed_integer": cfg["coefficient_seed_integer"],
                       "configuration_sha256": record["configuration_sha256"],
                       "status": record["status"], "result_file": filename,
                       "observed_prefix_ranks": [p["actual_rank"] for p in record["prefixes"]],
                       "expected_prefix_ranks": [p["expected_rank"] for p in record["prefixes"]],
                       "elapsed_seconds": record["elapsed_seconds"]}
            controls.append(summary)
            print(f"{shape} mod {prime}: {record['status']} ranks "
                  f"{summary['observed_prefix_ranks']}", flush=True)
    result = {"status": "PASS" if all(c["status"] == "PASS" for c in controls) else "OBSERVED_FAILURES",
              "fixed_shapes": len(CASES), "field_systems": len(controls),
              "prefix_rank_checks": sum(len(c["observed_prefix_ranks"]) for c in controls),
              "resampling_attempts": 0,
              "sum_control_seconds": round(sum(c["elapsed_seconds"] for c in controls), 6),
              "software": {"python": platform.python_version(), "numpy": np.__version__},
              "controls": controls,
              "scope": "Three focused actual raw full-tangent plus A-only-probe controls, not a proof of the general expected-rank formula. Failed initial choices, if any, are retained without resampling."}
    (args.output / "VERIFICATION.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['status']}: {result['field_systems']} fixed-factor field systems, "
          f"{result['prefix_rank_checks']} E-prefix checks, no resampling", flush=True)
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    raise SystemExit(main())
