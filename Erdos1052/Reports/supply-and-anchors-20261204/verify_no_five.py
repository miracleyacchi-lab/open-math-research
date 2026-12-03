"""Audit the near-maximal five-free six-run cores using exact fractions."""
from fractions import Fraction as F
from math import prod

from verify_three_runs import prefixes, prime, valid_anchor


def run_options(b):
    # For p != 3,5 the congruence tests below depend on t mod 4.
    # Every nonempty class meets 1..5, even after excluding t=1.
    answer = []
    for path in prefixes(b):
        fixed = 2 ** (len(path) - 1) * F(b, path[-1])
        for singleton in [False, True]:
            for costs_three in [0, 1]:
                exponents = [t for t in range(1, 6) if (t == 1) == singleton
                             and valid_anchor(b, t) and pow(b, t, 5) != 4
                             and int(pow(b, t, 3) == 2) == costs_three]
                if exponents:
                    t = min(exponents)
                    answer.append((fixed * (1 + F(1, b ** t)), costs_three, path, singleton))
    return answer


def check_core():
    threshold = F(4096, 2049) * F(1530, 1532)
    data = {b: run_options(b) for b in range(7, 1000, 2) if prime(b)}
    maximum = {b: max(row[0] for row in options) for b, options in data.items()}
    tail = F(1001, 999)
    top_four = sorted(maximum.values(), reverse=True)[:4]
    assert top_four[-1] > tail
    assert F(4, 3) * prod(top_four) * tail < threshold
    assert F(28, 27) * F(16, 13) * F(10, 9) * F(12, 11) ** 3 < threshold

    records = []

    def visit(first, number, balance, factor, rows):
        if number == 0:
            if factor >= threshold:
                records.append(rows)
            return
        candidates = [p for p in data if p > first]
        possible = sorted((maximum[p] for p in candidates), reverse=True)[:number]
        if len(possible) < number or factor * prod(possible) < threshold:
            return
        for p in candidates:
            for weight, cost, path, singleton in data[p]:
                if cost <= balance:
                    visit(p, number - 1, balance - cost, factor * weight,
                          rows + [(path, singleton)])

    visit(3, 5, 1, F(4, 3), [])
    print("eligible near-maximal path patterns", len(records))
    for record in records:
        print(record)
    expected = [((7, 13), True), ((11,), True), ((19, 37, 73), False),
                ((31, 61), True), ((43,), True)]
    assert records == [expected]


def check_missing_seven():
    threshold = F(4096, 2049) * F(1530, 1532)
    rankings = []
    for avoid_three in [False, True]:
        bounds = []
        for b in range(11, 152, 2):
            if not prime(b):
                continue
            t = 1 if valid_anchor(b, 1) and (not avoid_three or b % 3 != 2) else 2
            path = list(prefixes(b))[-1]
            bounds.append((2 ** (len(path) - 1) * F(b, path[-1]) * (1 + F(1, b ** t)), b))
        top = sorted(bounds, reverse=True)[:5]
        assert top[-1][0] > F(152, 150)
        rankings.append([v for v, _ in top])
        print("five largest roots by run bound, avoid 3 =", avoid_three, [p for _, p in top])
    free, restricted = rankings
    assert F(4, 3) * F(26, 25) * prod(free[:4]) < threshold
    assert F(4, 3) * prod(free) < threshold
    assert F(8, 5) * prod(restricted) < threshold


if __name__ == "__main__":
    check_core()
    check_missing_seven()
