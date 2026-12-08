"""Exact staircase distributability capacity and its guaranteed allocator.

The capacity uses one integer quadratic threshold per distinct positive
height.  The allocator is descending greedy and is invoked only when
the proved universal sufficient gate holds.  A failed gate does not
claim infeasibility for an individual demand tuple.
"""
from collections import Counter
from math import isqrt


def triangular(x):
    return x * (x + 1) // 2


def count_only_threshold(receivers, maximum_packet_size=None):
    """Sharp count-only guarantee; 0 means no count condition is needed.

    For maximum_packet_size>=2 this is Theorem 4's smallest guaranteed
    nontrivial-cluster count.  None permits arbitrary maximum size.
    The all-unit and <=1 positive-receiver cases have no count gate.
    Total supply remains a separate requirement.
    """
    if type(receivers) is not int or receivers < 0:
        raise ValueError("Receiver count must be a nonnegative integer.")
    if maximum_packet_size is not None and (type(maximum_packet_size) is not int or maximum_packet_size < 0):
        raise ValueError("Maximum packet size must be nonnegative or None.")
    if receivers <= 1 or (maximum_packet_size is not None and maximum_packet_size <= 1):
        return 0
    z = receivers - 2
    if maximum_packet_size is not None:
        z = min(z, maximum_packet_size - 1)
    return 1 + (receivers - 1) * z - triangular(z)


def capacity(cluster_sizes):
    sizes = list(cluster_sizes)
    if any(type(k) is not int or k < 1 for k in sizes):
        raise ValueError("Cluster sizes must be positive integers.")
    counts = Counter(k - 1 for k in sizes if k >= 2)
    total = sum(count * triangular(height) for height, count in counts.items())
    nontrivial = sum(counts.values())
    maximum = max(counts, default=0)
    result = {"total_packet_weight": total, "nontrivial_cluster_count": nontrivial,
              "maximum_packet_size": maximum, "height_counts": dict(sorted(counts.items()))}
    if maximum <= 1:
        return dict(result, universal_receiver_capacity=None,
                    capacity_is_unbounded=True, interval_certificates=[])
    active, expired_cost, previous = nontrivial, 0, 0
    candidates = []
    for height, multiplicity in sorted(counts.items()):
        lo, hi = previous + 1, min(height, maximum - 1)
        if lo <= hi:
            # Floor the positive quadratic root, then correct once to ceil.
            z = (isqrt(active * active + 8 * active * expired_cost) - active) // (2 * active)
            if active * z * (z + 1) < 2 * expired_cost:
                z += 1
            assert active * z * (z + 1) >= 2 * expired_cost
            assert z == 0 or active * (z - 1) * z < 2 * expired_cost
            x = min(hi, max(lo, z))
            prefix = active * triangular(x) + expired_cost
            candidates.append({"interval": [lo, hi], "A": active, "B": expired_cost,
                               "quadratic_threshold_z": z, "minimizer_x": x,
                               "prefix_weight_Rx": prefix, "floor_ratio": prefix // x})
        active -= multiplicity
        expired_cost += multiplicity * triangular(height)
        previous = height
    return dict(result, universal_receiver_capacity=1 + min(c["floor_ratio"] for c in candidates),
                capacity_is_unbounded=False, interval_certificates=candidates)


def allocate(cluster_sizes, demands):
    sizes, demands = list(cluster_sizes), list(demands)
    info = capacity(sizes)
    if any(type(w) is not int or w < 0 for w in demands):
        raise ValueError("Demands must be nonnegative integers.")
    C, W = info["total_packet_weight"], sum(demands)
    positive = [g for g, w in enumerate(demands) if w]
    output = {"cluster_sizes": sizes, "demands": demands, "capacity": info,
              "total_demand": W, "positive_demand_count": len(positive)}
    if W > C:
        return dict(output, status="INSUFFICIENT_TOTAL_PACKET_WEIGHT")
    if W == 0:
        return dict(output, status="CERTIFIED", assignment=[],
                    allocated_weight=[0] * len(demands),
                    overfill=[0] * len(demands), unused_packet_weight=C)
    gamma = info["universal_receiver_capacity"]
    if gamma is not None and len(positive) > gamma:
        return dict(output, status="UNIVERSAL_GATE_NOT_MET",
                    scope="The specified tuple may still be feasible; no infeasibility conclusion.")
    remaining = list(demands)
    remaining[positive[0]] += C - W
    enlarged = list(remaining)
    packets = [(k - j, cluster, j)
               for cluster, k in enumerate(sizes) for j in range(1, k)]
    packets.sort(key=lambda item: (-item[0], item[1], item[2]))
    assignment = []
    allocated = [0] * len(demands)
    for weight, cluster, first_endpoint in packets:
        receiver = next((g for g in positive if remaining[g] >= weight), None)
        assert receiver is not None, "The proved greedy gate failed: implementation error."
        remaining[receiver] -= weight
        allocated[receiver] += weight
        assignment.append({"cluster_index": cluster, "packet_first_endpoint": first_endpoint,
                           "packet_weight": weight, "receiver_index": receiver})
    assert not any(remaining)
    assert allocated == enlarged
    assert all(allocated[g] >= demands[g] for g in range(len(demands)))
    return dict(output, status="CERTIFIED", enlarged_demands=enlarged,
                assignment=assignment, allocated_weight=allocated,
                overfill=[allocated[g] - demands[g] for g in range(len(demands))],
                unused_packet_weight=0)
