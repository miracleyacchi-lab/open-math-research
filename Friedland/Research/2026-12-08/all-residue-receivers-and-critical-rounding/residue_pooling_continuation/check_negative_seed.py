"""Independent fixed-minor check for the excluded 3x5x3 four-mark seed.

Run after regenerating or extracting certificates into the sibling folders.
This is one retained negative control, not an additional parameter search.
"""
from pathlib import Path
import hashlib
import json
import sys

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / "residue_literature_audit"))
from check_growth_and_anchor_certificates import anchor_columns
from check_pooling_minors import determinant_mod_p


def main():
    path = BASE / "residue_receiver_continuation/anchor4_results/anchor4_n1_h0_mod1009.json"
    raw = path.read_bytes()
    saved = json.loads(raw)
    cfg = saved["configuration"]
    assert cfg["dimensions"] == [3, 5, 3]
    assert len(cfg["own"]) == 4 and not cfg["C_only"]
    assert len(cfg["A_only"]) == 3
    rec = next(v for v in saved["prefixes"] if v["E"] == 3)
    cols, base_count = anchor_columns(cfg)
    assert len(cols) == base_count + 9
    rows, indices = rec["minor_rows"], rec["minor_columns"]
    assert len(rows) == len(indices) == len(set(rows)) == len(set(indices)) == 44
    minor = [[cols[j][i] for j in indices] for i in rows]
    det = determinant_mod_p(minor, 1009)
    assert det == rec["minor_determinant_mod_prime"] == 349
    report = {
        "status": "PASS",
        "source_relative": str(path.relative_to(BASE)),
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "prime": 1009,
        "minor_order": 44,
        "determinant": det,
        "lower_bound": "generic original arm-matrix rank is at least 44",
        "upper_bound_source": "NEGATIVE_SEED_SCOPE.md symbolic skew/symmetric argument",
        "scope": "Excluded exploratory seed; not an input to Theorem R",
        "new_parameter_searches": 0,
    }
    out = Path(__file__).with_name("ROOT_NEGATIVE_SEED_CHECK.json")
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, separators=(",", ":")))


if __name__ == "__main__":
    main()
