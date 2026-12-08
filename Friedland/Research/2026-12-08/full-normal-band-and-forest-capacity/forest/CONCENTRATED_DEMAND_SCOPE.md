# Scope note: parity costs do not yet eliminate concentrated demands

2026-12-08 JST. Limited follow-up only. The completed theorem
`FOREST_CLUSTER_CAPACITY.md` remains unchanged and frozen at SHA-256
`9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6`.
This note does not add an all-demand Pareto theorem to that result.
No new numerical experiment was needed for the observations below.

## The extra constraint carried by one receiver

For fixed t and P, the cluster count is s=t-P. Let o be the number
of odd cluster sizes. Then the single-receiver capacity is exactly

```
M=(t-o)/2.
```

Thus maximizing total forest supply P does not necessarily give enough
M for a concentrated demand. An extra bound on o has to be imposed
together with the two retained balance inequalities.

## The unconstrained parity cost is simple, but is insufficient

Write t=qs+u with 0<=u<s. The balanced partition has odd count

```
ob=u       if q is even,
ob=s-u     if q is odd.
```

If q>=2 and 0<=o<=ob with o=ob modulo2, the least cost among positive
cluster sizes with these fixed t,s,o, BEFORE either balance inequality
is imposed, is exactly

```
C_bal(t,s)+(ob-o)/2.                             (1)
```

For even q, replace each selected pair of odd sizes q+1,q+1 by q,q+2.
For odd q>=3, replace a pair q,q by q-1,q+1. Each operation costs one
and removes two odd clusters. It also describes the unique minimizing
size multiset for the prescribed parity counts. Optimality follows by
combining the integer quadratic lower bound in Section3 of the frozen
proof with the parity count: every two lost odd entries force at least
one extra cost unit. Equivalently, for even q the equality sizes are
q,q+2 for even entries and q+1 for odd entries; for odd q they are
q-1,q+1 for even entries and q for odd entries.

For q=1, positivity imposes `t>=2(s-o)+o`, hence
`o>=2s-t=ob`. Therefore downward reduction of o is impossible in this
case. Formula (1) must not be used to create a zero-sized cluster.

The minimizer of (1) can fail the actual balance constraints. A more
expensive parity-constrained partition can sometimes repair it; in
other cases no partition with that parity count exists at any cost.

## Exact small counterexamples to importing (1) as the full answer

The following conclusions follow by listing the very short possible
parity patterns under `max k<=floor(t/2)`; they are exact arguments,
not failed modular tests.

| t,s,o | Unconstrained parity minimum | Result after both balance conditions |
|---|---|---|
| 7,3,1 | (3,2,2), cost5 | Impossible at every cost |
| 8,3,0 | (4,2,2), cost8 | Impossible at every cost |
| 9,3,1 | (4,3,2), cost10 | Minimum cost12, realized by (4,4,1) |
| 11,4,1 | (4,3,2,2), cost11 | Minimum cost13, realized by (4,4,2,1) |
| 14,3,0 | (6,4,4), cost27 | Minimum cost31, realized by (6,6,2) |

For (7,3,1), the first balance bound forces every size at most3. Two
positive even sizes must both be2, leaving3. Its cost5 has one cluster
of cost3, so twice that largest cost exceeds5. The known admissible
cost6 repair (3,3,1) has o=3, not1: it decreases M from3 to2. This is
why the frozen total-supply exception cannot automatically be used
under an additional single-color requirement.

For (8,3,0), three positive even sizes summing8 are necessarily4,2,2.
The largest cost is6 while the total is8, violating the second balance
condition. More generally, all-even t=2s+2 forces one4 and s-1 twos;
the second balance condition fails for s=3,4,5,6.

For (9,3,1), the first bound forces sizes at most4. The odd size is1
or3. These give respectively (4,4,1), cost12, or (4,3,2), cost10;
only the former satisfies the second condition.

For (11,4,1), the odd size can be1,3,5 under the first bound. The
three even sizes give respectively (4,4,2,1), cost13;
(4,3,2,2), cost11; or (5,2,2,2), cost13. The middle and last cases
fail the second condition. Hence the displayed minimum is13.

For (14,3,0), the first bound permits only even sizes2,4,6. The two
possible sorted triples are (6,4,4), cost27, and (6,6,2), cost31.
Only the latter balances its largest cost. With two clusters instead,
the first bound forces equal halves, so the odd count is forced by
that half-size; it cannot be independently lowered.

## Consequence for the current completion claim

The frozen exact maximum P and its explicit maximizing partition are
correct. The single inequality `W<=sum P_star` remains an exact
cluster-existence gate for the stated nonconcentrated demand condition,
because `sum M_star>=sum P_star/2`.

For concentrated demands, retain the actual computed `M_star` as a
sufficient gate, and do not declare impossibility merely because this
chosen maximizing partition has too small an M. For example t7,c6
maximizes P at4 with (3,3,1), whose M is2; a demand W=3 concentrated
in one receiver can instead use (2,2,2,1), with P=M=3 and cost3.

A complete Pareto elimination would need the exact minimum cost at
fixed t,s and an upper bound on o, INCLUDING the balance repairs and
infeasible parity patterns. Formula (1) alone does not provide it.
That larger task is left open in this continuation; no stronger
generic-rank or all-width statement is added.
