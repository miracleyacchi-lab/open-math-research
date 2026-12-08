#!/usr/bin/env python3
"""Finite regressions of the symbolic all-odd-language lemma; not E search."""
import json
from math import gcd


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def allowed(word):
    last = None
    for i, bit in enumerate(word):
        if bit == "1":
            if last is not None and (i - last) % 2 == 0:
                return False
            last = i
    return True


def order(b):
    residue, length = 2 % b, 1
    while residue != 1:
        residue = (2 * residue) % b
        length += 1
    return length


def cycle(a, b):
    initial, heights, states = a, [], []
    while True:
        states.append(a)
        value = a + b
        h = (value & -value).bit_length() - 1
        a = value >> h
        assert 0 < a < b and a % 2 and gcd(a, b) == 1
        heights.append(h)
        if a == initial:
            return states, heights
        assert len(states) < b


counts = {"linear_words": 0, "word_lengths": 0, "denominators": 0,
          "orbit_replays": 0, "pure_steps": 0, "all_odd_start_states": 0,
          "order_certificate_denominators": 0, "prefix_checks": 0}
for n in range(15):
    total = 0
    for value in range(1 << n):
        word = format(value, f"0{n}b") if n else ""
        total += allowed(word)
        counts["linear_words"] += 1
    assert total == fib(n + 3) - 1
    counts["word_lengths"] += 1


def replay(a, b, length, record=True):
    states, heights = cycle(a, b)
    assert sum(heights) == length
    code, height = 0, 0
    for h in heights:
        code += 1 << height
        height += h
    assert code * b == ((1 << length) - 1) * a
    word = format(code, f"0{length}b")
    k = (b - 1).bit_length()
    assert k <= length
    prefixes, residue = set(), a
    all_odd = all(h % 2 for h in heights)
    for j in range(length):
        prefix = (residue << k) // b
        rotation = word[j:] + word[:j]
        assert int(rotation[:k], 2) == prefix
        if all_odd:
            assert allowed(rotation[:k])
        prefixes.add(prefix)
        residue = 2 * residue % b
    assert len(prefixes) == length and residue == a
    threshold = fib(k + 3) - 1
    if all_odd:
        assert length <= threshold
    if length > threshold:
        assert not all_odd
        # Every consecutive all-odd segment omits an even-height step.
        assert sum(h for h in heights if h % 2) < length
    if record:
        counts["orbit_replays"] += 1
        counts["pure_steps"] += len(heights)
        counts["all_odd_start_states"] += all_odd
        counts["prefix_checks"] += length
    return {"B": b, "A": a, "order": length, "k": k,
            "word_bound": threshold, "stopping_certificate": length > threshold,
            "replayed_orbit_all_odd": all_odd}


for b in range(3, 102, 2):
    length = order(b)
    counts["denominators"] += 1
    k = (b - 1).bit_length()
    counts["order_certificate_denominators"] += length > fib(k + 3) - 1
    for a in range(1, b, 2):
        if gcd(a, b) == 1:
            replay(a, b, length)

fixtures = [replay(1, b, order(b), record=False)
            for b in (3 * 3511, 3 * 5 * 3511, 3 * 7 * 1093)]
print(json.dumps({"status": "passed", "counts": counts,
                  "fixtures_one_orbit_each": fixtures,
                  "scope": "finite arithmetic regression; not E solutions"},
                 sort_keys=True, indent=2))
