# Five-source frontier valuation: effective charge bounds and exclusion of small binary transfer

2026-12-15 JST. Paper proof of an explicit general bound; finite exact enumeration for the small-transfer exclusion. This does not solve H2, R2.H1, R2.H2, or Erdős 1052. No formal Lean certification or official submission is claimed.

## 1. Setup and exact balances

Let n=2^a 5^e prod_{p in P} p be unitary perfect, a,e>=1, with distinct ordinary odd primes P excluding 5. The unitary-perfect identity is

    (2^a+1)(5^e+1) prod_{p in P}(p+1)
       = 2^(a+1)5^e prod_{p in P}p.

Each ordinary prime appears in exactly one supplying factor on the left, with multiplicity one. The ordinary children of p are the ordinary prime factors of p+1, all smaller than p. Thus the ordinary vertices form two disjoint rooted forests: roots supplied by 2^a+1, or by 5^e+1. Every row has the form

    p+1=2^h_p 5^w_p prod_{q child of p} q, h_p>=1, w_p>=0.

Let X be the total charge into 5 from the binary source (including v5(2^a+1) and its ordinary forest); let Y be the total binary height of the five-source forest T. Since v2(5^e+1)=1, binary valuation and 5-valuation give

    sum_{p in T} w_p=e-X,    sum_{p in T} h_p=Y,
    F_2=5^X/[2^Y(1+2^(-a))],
    F_5=2^(Y+1)/[5^X(1+5^(-e))],

where F_i is the product of 1+1/p over the corresponding ordinary forest. Each F_i>=1. In particular

    X>=1,     2^Y<5^X<2^(Y+1),     Y=floor(log2 5^X).

(The first inequality follows from F_2>=1, the second from F_5>=1 and 5^(-e)>0.) The five-source forest is nonempty and satisfies

    2 prod_{r root of T} r = 5^e+1.                  (1)

No H2 congruence filters have been used.

## 2. Truncation lemma, explicit upper bound for e

For an ordinary tree, evaluate its root by the recursive polynomial in row multipliers

    p=2^h 5^w prod(child values)-1.

Fix any set of vertices to be cut: evaluate their root values as -1, ignoring descendants at and below each cut. Evaluate all still visible rows normally. Denote twice the product of the resulting root values by F. Every truncated value is an odd nonzero integer, possibly negative. Thus F is even and F-1 is nonzero.

Let the positive five charges in T, with multiplicities, be w_1<=...<=w_k. For 0<=j<k retain all zero-charge vertices and the first j positive-charge vertices and cut all other positive-charge vertices. If equal weights occur, choose any order among them; the set of vertices is indexed. Denote the resulting even integer by F_j, and S_j=sum_{i<=j} w_i.

Every cut multiplier is divisible by 5^(w_{j+1}); the recursive identity therefore gives

    F_j == 5^e+1 == 1 (mod 5^(w_{j+1})),

because w_{j+1}<=e-X<e. As F_j-1 !=0,

    w_{j+1} <= v5(F_j-1).                            (2)

This is an arithmetic upper bound, not a lower bound. It does not use S-unit finiteness.

For a visible vertex its child product has odd nonzero absolute value at least one. Hence

    |2^h 5^w prod(child values)-1|
       <= (2^h 5^w+1) prod |child values|
       <= 3^h 5^w prod |child values|.

At least k-j distinct cut vertices do not contribute binary height to the visible product (hidden cuts are also excluded). Thus

    |F_j| <= 2*3^(Y-k+j)*5^S_j,
    |F_j-1| <= (2*3^(Y-k+j)+1)*5^S_j.

Put c_t=max{r>=0:5^r<=2*3^t+1}. Equations (2) and this inequality yield

    w_{j+1} <= S_j+c_(Y-k+j),
    S_(j+1) <= 2S_j+c_(Y-k+j).

At least one root must have charge zero: if every root has positive charge, every root is -1 mod 5, and 2 times their product is 2 or -2 mod 5, never 1, contradicting (1). Consequently k<=Y-1. Since S_0=0, with an empty sum interpreted as zero,

    e <= X+sum_{j=0}^{k-1} 2^(k-1-j)c_(Y-k+j)
      <= X+sum_{t=1}^{Y-1} 2^(Y-1-t)c_t.             (3)

The second bound adds nonnegative terms to the same reindexed tail. Since c_t<=t for t>=1 (2*3^t+1<5^(t+1)),

    e <= X+2^Y-Y-1 < 2^Y < 5^X.                     (4)

Here Y>=X, which follows from 5^X>2^X (indeed Y>=2X). Thus for every single-five solution, e<5^X. The stronger bound (3) tracks the number of positively charged vertices, not merely the total height. It is elementary, explicit, and valid even when the binary forest has arbitrary leaf count, nonmodal count, or index-prime magnitudes. It bounds e above for fixed X, but does not bound X.

## 3. A complete finite enumeration for any fixed X

A partial forest has some assigned vertices with assigned h,w and prescribed child slots; a slot not yet resolved is called a frontier hole. Each hole has unknown actual subtree. Evaluate holes as -1 and compute the truncated even integer F. For a genuine completion, let m be the minimum actual charge of the current holes. Every actual root value at a hole is -1 modulo 5^m (if m=0 this congruence is vacuous). This gives

    F == 5^e+1 == 1 (mod 5^m), so m<=v5(F-1).

Because F is even, this valuation is always finite, regardless of signs, even when all holes are initially unresolved. At least one hole can therefore be revealed with charge w in the finite list 0,...,v5(F-1). There is no requirement that newly exposed children have charge at least w.

If H is the assigned height, f is the number of holes and the chosen hole is assigned height h and c children, then the necessary height-budget condition is

    H+h+f-1+c<=Y, h>=1, c>=0.

For every possible number of roots 1,...,Y, start with that many holes. Enumerate all possible holes, charges in the valuation range, heights and child counts in the height range. Canonicalize unordered siblings and identical roots. The assigned height increases by at least one at every step, so the tree of states has finite depth <=Y and finite branching. Inductively any genuine completion has at least one enumerated continuation by choosing a minimum-charge hole. At the terminal state require H=Y, e=X+sum w and exact integer equality (1).

Necessary pruning rules only:
* Every fully closed subtree supplies its actual vertex labels. Each label must be >1, not 5, not divisible by a tested small prime unless equal to that prime, and all closed labels must be distinct. No probable-prime acceptance or general factorization is needed. This deliberately permits some undetected composite candidates, which is safe for exclusion.
* For the set C of currently closed labels, exact positivity gives 5^X prod_{p in C}(p+1)<2^(Y+1) prod_{p in C}p. Reject if this strict inequality fails.
* If 3*2^(Y+1)<=4*5^X, then F_5<4/3 and 3 cannot occur in T. No ordinary vertex can be 2 mod 3 either, because its row would supply 3. All labels are 1 mod 3, so comparison of p+1 and its row modulo 3 gives h+w odd at every vertex.

The general scan check.py uses the canonical unordered forest with no charge-order constraints. The second implementation check_ordered.py assigns lower bounds to unresolved holes, choosing a minimum-charge hole with ties broken by the current left-to-right order. All earlier holes must then have charge >=w+1, all later holes >=w; newly exposed children have lower bound zero. Reordering canonical siblings carries these bounds with the slots. A real completion always has such a first minimum hole. This is a different search order and state space. It uses a longer small-prime divisor list, but no abundance or row-parity pruning in its general scan.

The actual general runs returned:
* X=1, Y=2: e=1, labels [3].
* X=2, Y=4: e=2, labels [7,13].
* X=3, Y=6: e=4, labels [79,157,313].
* X=4, Y=9: no terminal identity.
* X=5, Y=11: no terminal identity.

The independent general search completed X=1 through 4 and agrees on all identities. The unrestricted X=5 general scan completed in the first implementation only (606235 canonical states). Its slower unrestricted independent search was stopped intentionally, in favor of the much smaller two independently completed forced-base searches below.

## 4. Forced base packets: broader exclusion when 8 does not divide e

Write kappa=v2(e). If kappa=0,1,2 respectively, then 5^(2^kappa)+1 divides 5^e+1, and the ordinary prime factors and their mandatory disjoint subtrees are

    kappa=0: 5+1=2*3;       3+1=2^2.
    kappa=1: 5^2+1=2*13;   13+1=2*7; 7+1=2^3.
    kappa=2: 5^4+1=2*313;  313+1=2*157; 157+1=2*79; 79+1=2^4*5.

All these ordinary labels are primes by small trial division. By unique supply they must occur exactly as complete rooted trees with (height, own-charge) totals (2,0), (4,0), (6,1), respectively. If e>2^kappa there must be at least one additional ordinary root, since otherwise (1) would give e=2^kappa. For even e every ordinary root p divides 5^e+1, so ord_p(5) has 2-valuation kappa+1>=2. Therefore 4|p-1, and each root has h=v2(p+1)=1.

When kappa=0 the 3-root is already fixed. Every other vertex is 1 mod 3, since a vertex 2 mod 3 would supply 3 a second time. Hence the h+w odd condition applies to all subsequently revealed rows in that case, too. When the abundance test itself excludes 3, the same correction applies.

Start the previous enumeration with the fixed base tree and at least one other root hole. The terminal test is simply e>2^kappa, v2(e)=kappa and (1); in particular the official lower bound e>=41 and all the other official e and a congruence filters are NOT needed. The exact height/valuation/closed-label/abundance and parity cuts are all necessary conditions for genuine five-source forests.

The two seeded implementations independently completed all 18 (X,kappa) cases with X=1,...,6 and kappa=0,1,2. No terminal identity in any case. The first used 41602 canonical states total, the second 72141 visits total (several cases eliminated immediately by the fixed-base abundance or height). Each of those two runs was replayed with identical output. Thus the computer-assisted exclusion is

    8 does not divide e, e>2^v2(e)  ==>  X>=7.

For the actual H2, e>=41 and 8 does not divide e, so in particular X>=7 and Y>=floor(log2 5^7)=16. This excludes all smaller transfer values, including both parities of e and all allowed dyadic a-layers. It does NOT exclude all X>=7. This conclusion is based on exact exhaustive finite computations with the completeness proof above; it has not been translated into or checked by Lean.

## 5. General repeated odd prime source (extension of the truncation method)

For an odd repeated prime beta, let beta^E+1=D prod roots, with D even and beta-coprime (direct foreign factors). Let ordinary rows be p+1=m_v beta^w_v prod children, where m_v>=2 is even and beta-coprime. Suppose E=I+sum w_v with I>=0 the input charge from other sources. Let n be the number of ordinary vertices, K the number of positive own charges, M=D prod m_v the source's total foreign multiplier. For positive charges sorted as above, a cutoff yields an even F_j and F_j==1 mod beta^(w_(j+1)); the same proof gives

    |F_j-1| <= [ M*2^(-(K-j))*(3/2)^(n-K+j)+1 ] beta^S_j,
    w_(j+1)<=S_j+floor(log_beta(M*2^(-(K-j))*(3/2)^(n-K+j)+1)).

Indeed every cut row removes at least a factor 2 from M, and each visible row introduces at most the factor 1+1/m_v<=3/2. This proves an explicit bound on each successive own charge and hence on E for fixed I,M (since n<=log2(M/D), K<=n). It remains valid when foreign multipliers contain arbitrary other repeated odd primes. It does not control M or I in a moving hub circulation, and no analogous even-root cutoff contradiction is asserted for beta=2.

## 6. Sources, controls, and limitations

* Left to Solve assigned H2 exact statement and R1/R2 status checked 2026-12-15 JST: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (the four child steps were marked open).
* S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989): https://www.fq.math.ca/Scanned/27-5/graham.pdf (classical forest/prime-supply starting point).
* Prior reports reviewed selectively: mixed-packet-selective-pairing-20261215 (previous local binary packet theorem); foreign-transfer-circulation-20261214 (odd-source rational-gap and transfer flow estimates). The elementary valuation cutoff here is proved directly, not inferred from their asymptotic estimates. No exhaustive priority audit or complete independent review of all historical reports is claimed.

Reproduction (Python standard library only):
    python check.py 1 2 3 4 5
    python check_ordered.py 1 2 3 4
    python check_seeded.py 1 2 3 4 5 6
    python check_seeded_ordered.py 1 2 3 4 5 6

Logs: check_final.log, check_ordered.log, check_seeded.log, check_seeded_ordered.log. The seeded replay logs match byte for byte. Finite exact exclusion does not resolve the original problem, fixed-e binary escape, the remaining leaf/nonmodal-count upper bounds, or any official open hypothesis. The next obstruction is the unbounded X branch and, separately, the binary-side escape at any feasible fixed five-source forest.

The exploratory X=7, kappa=2 search was stopped before completion, and no exclusion is claimed there. It is not included among the completed logs.
