# Exact arbitrary donor margins with a linear label threshold

**M.** Use the split-ladder packet and receiver tests. Fix one sender with $M$ labels, derivative class $d\ge1$, and $h\ge2$ permitted receivers. Prescribe nonnegative integer deliveries $x_1,\ldots,x_h$ of sum $dM$. Zero margins can be omitted. Suppose
$$
                      M\ge (h-1)(2d+1).
$$
Then these deliveries are possible with at most $h-1$ packets split between receivers, no packet visiting more than two receivers, and every packet having at most $3d+1$ labels. In fact the maximum size is at most $2d+1$ unless $M-(h-1)(2d+1)$ is in $[1,d]$. This is a theorem about available joint derivative rows; an explicit sufficient slot condition follows below. For a single receiver and $M\ge d+1$, partition into ordinary plain packets of sizes $d+1,\ldots,2d+1$.

## 1. One flexible group

A group of $2d+1$ labels splits in any prescribed proportion between two permitted receivers: take a size $d+1$ core and $d$ tails. The tokens $1,\ldots,2d$ have all subset sums from zero to $d(2d+1)$.

The same assertion holds for $2d+1+r$ labels with $1\le r\le d$. Use core $d+1+r$ and $d$ tails. The token multiset is
$$
     1,3,\ldots,2d-1,\qquad 2+r,4+r,\ldots,2d+r.
$$
Writing $T=d(2d+1+r)$, its subset sums contain $0,1,[3,T-3],T-1,T$. To see this, a list of sum $S$ with this property retains it after adjoining any integer $3\le t\le S-5$: the intervals $[3,S-3]$ and $[t+3,t+S-3]$ overlap or are consecutive. The four numbers $1,3,5,7$ have the property with $S=16$ by direct addition. All subsequent odd entries $2j+1$ satisfy $2j+1\le j^2-5$ for $j\ge4$. For $d\ge4$, the even-step list begins with $2+r\le d+2\le d^2-5$, and each following entry increases by two while the sum already attained increases by at least three. For $d<4$ the elementary lower-half additions, using symmetry for the rest, are as follows. Start with $\{0\}$ and replace $A$ by $A\cup(t+A)$ at each token.
    
| $d,r$ | tokens | attained up to $\lfloor T/2\rfloor$ |
|---|---|---|
| 1,1 | 1,3 | 0,1 |
| 2,1 | 1,3,3,5 | 0,1,3–6 |
| 2,2 | 1,3,4,6 | 0,1,3–7 |
| 3,1 | 1,3,5,3,5,7 | 0,1,3–12 |
| 3,2 | 1,3,5,4,6,8 | 0,1,3–13 |
| 3,3 | 1,3,5,5,7,9 | 0,1,3–15 |

For the possibly missing split $2,T-2$, change the packet choice. Take two core-only packets of sizes $d+1$ and $d+r$. The first contains a token of size two. Give it alone to the small side and all remaining tokens to the other side. This uses at most one split packet. No subset-sum assumption on a fixed packet is made for these two extreme values.

## 2. Many receivers

Write $C=d(2d+1)$. Reserve $h-1$ flexible groups of $2d+1$ labels each. If there are $r\in[1,d]$ labels left over, enlarge one group by $r$ as in §1. Otherwise partition the remainder into groups of sizes $d+1,\ldots,2d+1$: repeatedly take $d+1$ while the count is at least $2d+2$, then take the remainder if positive. These additional groups are unsplit. To assign a next such group of delivery $c'\le C$, the remaining demand is at least $(h-1)C+c'\ge hc'$, so some receiver can absorb it. Subtract its delivery there.

Now there are $h$ remaining margins and $h-1$ flexible groups of deliveries $C$ with at most one enlarged delivery $C'\le C+d^2<2C$. For $h=2$ use §1 directly. For $h\ge3$, let the smallest margin be $x$. If $x\le C$, take one standard group. Some other margin is at least $C-x$, since the other $h-1$ margins have sum at least $(h-1)C-x$. Make that split and remove the smallest margin. If $x>C$, there is an enlarged group, and $x<C'$ since the total is at most $(h-1)C'$. Split that group as $x,C'-x$: the second part is less than $C$ and fits on any other receiver. In every case the remaining margins have the claimed form for $h-1$ receivers. This proves the theorem. No row need pass a derivative through an intermediate donor.

## 3. Explicit receiver check

Use the unguarded test when its hypothesis holds (in particular for balanced counts), or the pure test when there are no combinations. At receiver $g$ let $D_g$ be its total delivery and $P_g^{\rm res}$ its number of reserved ordinary labels, counting the union of middle supports and evaluations as in the split-ladder proof. Counting the whole of each packet that visits $g$ is a safe upper bound. A donor $i$ visiting $g$ contributes at most $M_i$ reserved labels. If it sends $x_{ig}$ derivatives there, it contributes at most
$$
    \left\lfloor x_{ig}/d_i\right\rfloor+
    (h_i-1)(2d_i+1)+d_i
$$
as well, since unsplit visiting packets contribute their full label counts in the first term and the total size of split packets is at most the remaining two terms. The last $d_i$ can be dropped if no enlarged group was used. Here $h_i$ counts the permitted receivers used for that donor plan.

Let $d_*$ be the largest class visiting $g$ (zero if none). Require every visiting packet's reserved set to have size at most $e_g$, and
$$
         D_g\ge X_g,\qquad
         P_g^{\rm res}+D_g\le K_g e_g-(e_g-1)d_* .
$$
These suffice without an assumed slot allocation. For each visiting packet order its reserved evaluations by decreasing actual weight (ordinary plus deliveries there), pad by zeros to length $e_g$, and put them against the slots ordered by increasing current load. The spread of loads always stays at most $d_*+1$: for a pair of slots the old and added differences have opposite signs and each has magnitude at most $d_*+1$. If a final slot had load at least $K_g+1$, the total would be at least $K_g e_g+1-(e_g-1)d_*$, contradiction. Equivalently, for $D_g=X_g+\delta_g$ the sufficient inequality is $N_g-P_g^{\rm res}-\delta_g\ge(e_g-1)d_*$. In the unbalanced guarded setting add guards separately as specified in §3 of the split-ladder proof; this load calculation by itself does not remove those hypotheses.

The availability of arbitrary margins therefore does not assert unrestricted global feasibility. The full tangent conclusion uses the packet receiver proof only after the stated per-receiver conditions have been checked.
