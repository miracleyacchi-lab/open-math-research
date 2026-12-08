"""Exact finite base minors for gamma=s-2 at a=15,23.

This is the first-overflow case with k one smaller than the maximal-surplus
star theorem.  Every possible positive first-overflow coefficient is covered
by the stated superset.  Random entries lift to integers and the final X
coordinate is solved over Q; no finite-characteristic-only configuration is
being asserted to lift.
"""
from pathlib import Path
import hashlib
import importlib.util
import json
import random

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREVIOUS = HERE / "sources/verify_all_odd_small_bases.py"
if not PREVIOUS.is_file():
    PREVIOUS = ROOT / "continuation/boundary/verify_all_odd_small_bases.py"
OVERFLOW = HERE / "sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md"
if not OVERFLOW.is_file():
    OVERFLOW = ROOT / "continuation/boundary/sources/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md"
OVERFLOW_BLOB = "02fe959a108b774e65d0322438464e2f3eaacc64"

spec = importlib.util.spec_from_file_location("frozen_small_bases", PREVIOUS)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)


def main():
    raw = OVERFLOW.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == OVERFLOW_BLOB
    records = []
    for a in (15, 23):
        s = (a-1)//2
        gamma = s-2
        k = (a+gamma)//4
        assert a+gamma == 4*k
        nodes = list(range(1, a+1))
        for c in range(1, (s+1)//2+1):
            # Drop f_+ from the two-overflow source list.  Every other column
            # is the actual first-overflow list at this gamma.
            columns = old.overflow_vectors(a, nodes, c, 1, False, old.PRIME)[:-1]
            assert len(columns) == gamma
            seed = 202612080700000+a*100+c
            rng = random.Random(seed)
            for attempt in range(1, 31):
                X = old.marked_rows(nodes, k, 0, False, old.PRIME, rng)
                matrix = old.augmented(X, nodes, columns, old.PRIME)
                minor_rows, det = old.full_column_minor(matrix, old.PRIME)
                if minor_rows is not None:
                    break
            else:
                raise AssertionError((a, c, "no nonzero minor"))
            hom_rows, hom_det = old.full_column_minor([row[:a] for row in matrix], old.PRIME)
            assert hom_rows is not None
            encoded = json.dumps({"X": X, "matrix": matrix}, separators=(",", ":")).encode()
            records.append({
                "a": a, "s": s, "gamma": gamma, "k": k,
                "first_overflow_coefficient": c,
                "seed": seed, "attempt": attempt,
                "homogeneous_rank": a, "augmented_rank": a+gamma,
                "residual_rank": gamma,
                "minor_rows": minor_rows,
                "minor_determinant_mod_p": det,
                "homogeneous_minor_determinant_mod_p": hom_det,
                "factor_and_matrix_sha256": hashlib.sha256(encoded).hexdigest(),
            })
    result = {
        "status": "PASS", "prime": old.PRIME,
        "nodes": "the distinct integers 1,...,a",
        "source_git_blob": OVERFLOW_BLOB,
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "frozen_helper_sha256": hashlib.sha256(PREVIOUS.read_bytes()).hexdigest(),
        "scope": "All positive first-overflow coefficients in a covering superset for the finite sizes a=15,23",
        "lift": "Keep the sampled entries of X as integers and set the last coordinate to minus their integer sum; evaluate the exact rational overflow formula at the same integer nodes.",
        "records": records,
    }
    (HERE / "ONE_OVERFLOW_BASE_CERTIFICATES.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": "PASS", "configurations": len(records), "dimensions": [15, 23], "retries": sum(r["attempt"]-1 for r in records)}))


if __name__ == "__main__":
    main()
