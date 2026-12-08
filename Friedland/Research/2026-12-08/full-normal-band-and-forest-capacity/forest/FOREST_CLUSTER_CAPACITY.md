# Exact forest-cluster costs and maximal donor supply

2026-12-08 JST. This paper theorem eliminates every cluster-pattern
variable from a forest donor with a fixed own-point count. It extends
the exact receiver allocation and actual forest transfer at source
commit `39dc908de1d23f08c059553cccf172e05e1c4dc0`; those earlier results
are retained, not counted again here. This is not a proof of every
original odd square format or a geometric Lean formalization.

## 1. Definitions and exact optimization problem

Let a donor have t>=1 own labels, divided into nonempty clusters of
positive integer sizes k_1,...,k_s, with sum t. Define

```
C=sum_j binom(k_j,2),
P=sum_j(k_j-1)=t-s,
M=sum_j floor(k_j/2).
```

C is the collision cost charged against donor saturation; P is the
number of available forest edges; M is the capacity for any one receiver
color. These are exactly the three quantities in the frozen actual
forest transfer theorem. They are not interchangeable.

Call the partition admissible for that theorem when

```
2 max_j k_j <= t,
2 max_j binom(k_j,2) <= C.                         (1)
```

The second inequality is the same as the source's inequality written
using k_j(k_j-1). Singletons are allowed, contribute zero to C,P,M,
and remain actual own labels. A zero-cost donor can therefore be used
when it is saturated by the external arms. The case t=1 has no
admissible partition because the first inequality fails. We do not use
empty donors; in the original critical regime H>0 they could not meet
the saturation budget anyway.

For t>=2 and an integer budget c>=0, we will compute the exact largest
P among admissible partitions with C<=c, together with an explicit
maximizing partition and its M. No enumeration of partitions is needed.

## 2. Minimal cost at prescribed t and P

Put s=t-P. A prescribed pair (t,P) is feasible if and only if one of
the following rows applies. Otherwise its minimum cost is infinity.

| Case | Minimum admissible cost and realizing partition |
|---|---|
| P=0, t>=2 | C=0, all t clusters singleton |
| P=1 | Infeasible |
| s=1 | Infeasible |
| s=2, t even | C=t(t-2)/4, two equal clusters of size t/2 |
| s=2, t odd | Infeasible |
| s>=3, (t,s)=(7,3) | C=6, sizes (3,3,1) |
| s>=3, all other cases not excluded above | The balanced partition below |

Here P is required to be an integer with 0<=P<=t-1. In the last row
write

```
q=floor(t/s),       u=t-q*s,       0<=u<s.
```

There are s-u clusters of size q and u of size q+1, and their cost is

```
C_bal(t,s)=(s-u)q(q-1)/2+u q(q+1)/2
         =q*t-q(q+1)*s/2.                        (2)
```

### Cost minimization without the balance hypotheses

If two cluster sizes obey x>=y+2, replace them by x-1,y+1. Their sum
and the number of clusters are unchanged, whereas their cost decreases
by x-y-1>0. Repetition reaches the balanced partition. Thus (2) is the
unrestricted minimum and is the only size multiset attaining it.

### Checking exactly when that minimum is admissible

For s>=3 and u=0, both conditions (1) hold, including q=1 and C=0.
For u>0, the largest size is q+1. The first balance inequality is

```
(s-2)q+u-2>=0,
```

which always holds for s>=3,q>=1,u>=1. The second is precisely

```
(s-2)(q-1)+2u>=4.                               (3)
```

For q=1, this fails exactly when u=1, which is P=1. For q=2 it fails
only when s=3,u=1, namely t=7,P=4. For q>=3 it always holds.
This classifies every possible failure of a balanced minimizer with
s>=3.

P=1 permits only one double cluster and otherwise singletons, so its
cost is1 and the second balance inequality fails for every partition.
For s=1 the first inequality fails. For s=2 it forces the two sizes
equal, which is possible exactly for even t; that partition also meets
the second inequality. Finally at (t,s)=(7,3), the unique cost5
partition (3,2,2) fails the second inequality. Costs are integral and
(3,3,1) is admissible with cost6, proving the exceptional minimum.

This establishes every row of the table. In particular the exception
at t=7 is a one-unit extra cost, not an impossible supply, and P=1
really is impossible within this retained balance criterion.

## 3. A closed formula for the unrestricted least cluster count

For c>=0 put

```
c0=min(c,t(t-1)/2),
z=1+floor(2c0/t),
s0=ceil((z*t-c0)/binom(z+1,2)).                  (4)
```

Then s0 is the smallest positive number of clusters for which ANY
partition of t has cost at most c. Clamping c is harmless because
binom(t,2) is the cost of the single cluster and bounds every partition
cost from above. Thus 1<=z<=t and the denominator in (4) is positive.

For every positive integer k,

```
binom(k,2)-z*k+binom(z+1,2)
     =(k-z)(k-z-1)/2 >=0.
```

After summing, every s-cluster partition has cost at least
`z*t-binom(z+1,2)*s`. Any s<s0 therefore violates C<=c0.

It remains to show s0 works. The definition of z gives

```
(z-1)t/2 <= c0 < zt/2,
t/(z+1) < (zt-c0)/binom(z+1,2) <= t/z.
```

Consequently `t/(z+1)<s0<=ceil(t/z)`. If `s0<=floor(t/z)`, its
balanced partition has q=z and (2) gives cost at most c0. Otherwise
s0=ceil(t/z), and the largest size in its balanced partition is at
most z. Its cost is therefore at most `(z-1)t/2<=c0`. This proves
the claimed exact least count, without trying any z or s in a search.

## 4. Exact maximal admissible supply and actual maximizing clusters

Assume t>=2,c>=0. Compute s0 by (4), then start with

```
s=max(s0, 2+(t mod2)).                           (5)
```

Apply only these two corrections:

```
if s=t-1, replace s by t;
if t=7, s=3 and c<6, replace s by4.              (6)
```

Then

```
P_star(t,c)=t-s                                  (7)
```

is the EXACT maximum admissible forest supply. A maximizing partition
is balanced with s clusters, except when t=7,s=3, where use (3,3,1).
Its M_star is explicitly

```
M_star=(s-u)floor(q/2)+u floor((q+1)/2)
```

in the balanced case, and M_star=2 in the exceptional (3,3,1) case.

Proof: every admissible partition must have at least s0 clusters by
Section3. It must also have at least two clusters for even t and at
least three for odd t by Section2. The only remaining forbidden or
over-budget minimizers are precisely (6). No smaller number of
clusters could be feasible. Increasing the number of clusters cannot
increase the unrestricted minimum cost: split any nonsingleton cluster.
Thus the corrected balanced choice is within budget; when t=7,s=3,
its exceptional cost6 is within budget by the test in (6). The table
in Section2 proves its admissibility. This realizes the largest P.

P=0 is returned when necessary, including every t=2 or3 and every
budget c=0 or1. The all-singleton partition remains allowed in (1).
This differs from the earlier double-cluster-only criterion, which
required at least two colliding pairs in each donor.

## 5. Consequence for the actual forest transfer theorem

Use the frozen setup: first dimension a=3G+2D, long width m, r total
points, H=m^2-r and h=m-1. Receiver g has the retained admissible own
count m+v_g and needs w_g tagged pairs after its extra external arms.
Donor i has a fixed own count `2<=t_i<=m`. Preserve the point budget

```
r=sum_g(m+v_g)+sum_i t_i.
```

Its available collision budget is

```
c_i=h*t_i-H.
```

If c_i<0, no admissible partition of that donor can be saturated under
the retained theorem. Otherwise use Sections3--4 independently to get
P_i_star, an explicit admissible partition, and M_i_star. Put

```
S=sum_i P_i_star,       M_star=sum_i M_i_star,
W=sum_g w_g,           w_max=max_g w_g.
```

The following statements distinguish necessary and sufficient gates.

1. `W<=S` is necessary for ANY cluster choice with these donor counts
   and these collision budgets.
2. `W<=S` and `w_max<=M_star` are sufficient, using the explicit
   maximizing partitions. The original actual forest transfer then
   gives full original tangent span at exactly r points.
3. If `w_max<=S/2`, then the single-color condition in item2 is
   automatic. Indeed for every cluster
   `floor(k/2)>=(k-1)/2`, so `M_star>=S/2`.
4. In particular, when the demands satisfy `w_max<=W/2`, existence
   of admissible cluster choices is EXACTLY the single inequality
   `W<=S`. This includes G>=2 receivers of a common demand w,
   including w=0. No cluster variables remain.

For completeness, the source's matching cuts are exactly the total
demand and the largest single-color demand: a cluster of size k has
total edge capacity k-1 and capacity floor(k/2) for each receiver.
Any subset of at least two colors sees total capacity k-1 because
`2floor(k/2)>=k-1`. The color/path realization and the literal
same-factor collision proof remain the frozen source's actual
geometric input, not an abstract rank replacement.

If one receiver is too dominant for item3 or4, the source's
single-color capacity condition must still be checked. M_star is the
capacity of the specified maximizing partitions; no claim is made that
those partitions maximize M subject to a smaller required total supply.
Thus failure of item2 with W<=S is not declared impossible. The new
exact iff statement is restricted to the explicitly stated
nonconcentrated-demand cases.

## 6. Original target and remaining scope

At `r=ceil(am^2/(a+2m-2))`, satisfaction of the actual forest theorem's
remaining receiver/count conditions and the sufficient gate above
gives the original critical-rank witness. The inherited maximal-minor
argument gives fixed factors in `Fin(2am^2+1)` before every target
tensor. All three original tangent arms are retained.

This theorem is uniform over ALL t and cost budgets and removes every
forest cluster-pattern choice under its stated demand condition. It
does not prove feasibility for every a,m: donor own counts, receiver
choices and the sum budget still need to pass their gates. The existing
exact double-donor receiver allocation criterion was already proved in
the frozen forest source and is not recounted as a new result here.
Larger clusters incur the previously proved slack loss, so the new
capacity formula does not bypass that obstruction or prove a tensor
defect when its gates fail.

## 7. Executed control and provenance

`verify_capacity.py` enumerates all integer partitions only for bounded
small t, checks the original two balance inequalities directly, and
compares every prescribed-P minimum and every budget maximum against
the formulas above. It also checks the returned partitions' literal
C,P,M and all endpoint exceptions. The all-size result is the exchange,
integer quadratic bound and explicit balance classification above;
the bounded computation checks transcription rather than extrapolating.

The exact predecessor and source hashes are in `SOURCE_MANIFEST.json`.
No repository, remote ref, active Lean module or official submission
was changed in this continuation.
