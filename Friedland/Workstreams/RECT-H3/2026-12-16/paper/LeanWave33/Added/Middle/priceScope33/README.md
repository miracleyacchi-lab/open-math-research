# Offline accounting: bidirectional price tests on the small deficit wing

**C only.** The arithmetic uses the strict 13 ≤ a ≤ 24, a ≤ b ≤ 64
deficit endpoint domain of Middle29.DeficitEnds. This is not a count
of all globally unsolved H3 inputs. No assumption is made that another
geometric construction had not already covered the same examples.
Source revisions for the arithmetic are pinned in REFERENCES.

For each d in [L+3,3b], t=endFor a b d and R=ab−d, keep only strict
t satisfying 2L≤t+5 and expected(a,b,t)=R, and discard previous
simple or Wide.Certified hits there. The lower endpoint of the same
rank clipped to this band is max(2L−5, floor((R−1)L/(d+1))+1).
The script also checks this formula pointwise. The orientation code
is a bit mask: 1 for the original sparse tariff, 2 for its transpose.
When a final endpoint passes, every earlier member in the plateau
passes as well. Even if that endpoint fails, a prefix can still pass.
hits.csv lists every such nonempty row, without double counting.

781 of 32,143 endpoint keys pass, including 234 transpose-only hits.
They cover 4,319 triples. An additional 1,638 triples pass on earlier
parts of unpaid plateaus, yielding 5,957 of 186,431. The remaining
180,474 are not certified by these two price tests. This accounting
does not use the directed selector, the odd-tail test or other gates.
The general grid theorem is independently checked in priceGate33; this
script is not a Lean proof or a trusted input to it.

    sha256sum --quiet -c SHA256SUMS
    python3 scope.py /tmp/paid33-replay.csv > /tmp/paid33-replay.log
    cmp hits.csv /tmp/paid33-replay.csv
    cmp scope.log /tmp/paid33-replay.log
