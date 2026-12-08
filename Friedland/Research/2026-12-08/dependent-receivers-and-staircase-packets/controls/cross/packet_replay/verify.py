"""Small arithmetic controls of the closed formula and packet-label allocator.

These are named edge, tie, interior-minimum, and slack cases.  They are
not a parameter search or numerical evidence for the universal proof.
"""
from pathlib import Path
import json
from packet_capacity import allocate, capacity, count_only_threshold


CASES = [
    ("empty", [], [0, 0], None),
    ("singletons", [1, 1], [0], None),
    ("unit_packets", [2, 2, 2], [1, 0, 1, 1], None),
    ("uniform_higher_order", [4, 4, 4], [1, 1, 1, 15], 4),
    ("wide_height_band", [4, 8], [1, 16, 17], 3),
    ("interior_minimum", [2] * 9 + [11], [1, 1, 1, 1, 60], 5),
    ("larger_interior_minimum", [2] * 100 + [101], [1] * 14 + [5136], 15),
    ("near_perfect", [4, 4, 4], [5, 5, 7], 4),
    ("quadratic_threshold_tie", [2, 2, 2, 5], [1, 1, 1, 10], 4),
]


def verify_certificate(result):
    sizes, demands = result["cluster_sizes"], result["demands"]
    assert result["status"] == "CERTIFIED"
    seen, totals = set(), [0] * len(demands)
    for packet in result["assignment"]:
        cluster = packet["cluster_index"]
        first = packet["packet_first_endpoint"]
        receiver = packet["receiver_index"]
        assert 1 <= first < sizes[cluster]
        assert (cluster, first) not in seen
        seen.add((cluster, first))
        # Source packet j consists of (j,l), j<l<=k, exactly k-j edges.
        actual_edges = [(first, second) for second in range(first + 1, sizes[cluster] + 1)]
        assert len(actual_edges) == packet["packet_weight"]
        totals[receiver] += len(actual_edges)
    assert totals == result["allocated_weight"]
    assert all(t >= w for t, w in zip(totals, demands))
    assert sum(totals) + result["unused_packet_weight"] == result["capacity"]["total_packet_weight"]
    if sum(demands):
        assert len(seen) == sum(k - 1 for k in sizes)


def main():
    records = []
    for name, sizes, demands, expected in CASES:
        result = allocate(sizes, demands)
        assert result["capacity"]["universal_receiver_capacity"] == expected
        verify_certificate(result)
        records.append({"case": name, "result": result})
    # These exact values exercise the non-endpoint minimization in Theorem 2.
    interior = capacity([2] * 9 + [11])["interval_certificates"][-1]
    assert (interior["minimizer_x"], interior["prefix_weight_Rx"]) == (4, 19)
    large = capacity([2] * 100 + [101])["interval_certificates"][-1]
    assert (large["minimizer_x"], large["prefix_weight_Rx"]) == (14, 205)
    tie = capacity([2, 2, 2, 5])["interval_certificates"][-1]
    assert (tie["A"], tie["B"], tie["minimizer_x"]) == (1, 3, 2)
    # A failed universal gate is deliberately not labelled infeasible.
    fixed_tuple = allocate([3, 3], [2, 2, 1, 1])
    assert fixed_tuple["status"] == "UNIVERSAL_GATE_NOT_MET"
    assert sorted([2, 2, 1, 1]) == sorted([1, 2, 1, 2])
    count_cases = [(1, 100, 0), (2, 100, 1), (3, 100, 2),
                   (4, 2, 3), (4, 3, 4), (5, 3, 6), (5, None, 7)]
    count_controls = []
    for receivers, maximum, expected in count_cases:
        observed = count_only_threshold(receivers, maximum)
        assert observed == expected
        count_controls.append({"receivers": receivers, "maximum_packet_size": maximum,
                               "required_nontrivial_clusters": observed})
    assert capacity([2, 2, 4])["universal_receiver_capacity"] == 3
    assert capacity([2, 2, 2, 4])["universal_receiver_capacity"] == 4
    result = {"status": "PASS", "named_allocation_controls": len(records),
              "exact_interior_minimum_checks": [interior, large],
              "count_only_controls": count_controls,
              "fixed_tuple_scope_control": fixed_tuple,
              "records": records,
              "scope": "Small exact implementation controls, not an allocation search or proof from a parameter scan."}
    Path(__file__).with_name("VERIFICATION.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {len(records)} named exact allocation controls, two interior minimizers, fixed-tuple scope")


if __name__ == "__main__":
    main()
