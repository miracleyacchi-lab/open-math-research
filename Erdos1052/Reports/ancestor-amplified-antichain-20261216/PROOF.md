# Ancestor-amplified antichain truncation and charge dispersion (2026-12-16 JST)

M: elementary paper proof; C: exact finite arithmetic controls. O: H2 and both R2 children remain open. Initial main 568b19d339574a125a0bac7fab0c48107a0b112f. Continues incomparable-overlap-cell-contrast-20261216, five-frontier-valuation-20261215 and joint-shadow-escape-20261215. The new truncation works uniformly for arbitrary antichains, both sources, all parities, and arbitrary divisor cells, with an exact nonvanishing exception and a one-branch dispersion inequality. No global novelty claim.

## 1. Setup
For actual single-five even UPN n=2^a5^e prod_P p, ordinary labels distinct outside {2,5}. Unique ordinary supplier and intrinsic complete descendant trees follow from
 (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p.
For b in {2,5}, q=7-b, consider any divisor Q of b^E+1 (E=a or e). All its ordinary roots and descendants form a complete forest D. Write Q=D0 prod_roots p where D0 is a nonnegative power of q (D0>=1). Each row p_v+1=m_v prod_child p, m_v=b^alpha_v q^beta_v with alpha_v,beta_v>=0 and m_v even >=2. Let A=sum alpha, B=sum beta. In the full b=2 source, A=a-Y and B+v5(D0)=X. In the full b=5 source, A=e-X, B=Y=floor(X log_2 5) and D0=2. Here X is the total 5 supply from binary source, Y ordinary 2 supply from five source. X>=1, 2^Y<5^X<2^(Y+1).
A nonempty antichain C consists of pairwise ancestor-incomparable vertices. Cut their full subtrees, substitute -1 at each cut vertex, and evaluate all remaining (visible) rows by the original recursive rule. Call the resulting signed source integer Q_C, still including D0. Write A0,B0 for own/foreign charges of visible vertices, k=|C|. For each cut v define
 a_v=sum_(u on root-to-v path inclusive)alpha_u,
 b_v=sum_(u on root-to-v path inclusive)beta_u.
Set d=min_C a_v and t=min_C b_v. These include the ancestors, not merely the own charge of the cut vertices.

## 2. Exact congruence and magnitude bound
At a cut v, p_v-(-1)=m_v prod_child p is divisible by b^alpha_v q^beta_v. Propagating differences through each ancestor multiplies by its row multiplier; for a merge use telescoping difference of products, which preserves the minimum divisibility. More explicitly, replace holes one at a time in any order: each replacement changes the source product by an integer multiple of D0 (p_v+1) prod_(strict ancestors) m_u. Sibling values may be signed but integral. Since the cuts are incomparable, all ancestor rows remain unchanged in each replacement. Therefore
  Q_C == Q mod b^d, and Q_C == Q mod q^(t+v_q(D0)).       (1)
All intermediate labels are odd nonzero integers: m is even, product odd, so m prod-1 odd. Its sign is the sign of the child product, since a positive integer product is >=1 and m>=2. Thus sign(Q_C)=(-1)^k.

The sharper absolute bound is
  |Q_C| < D0 2^k b^A0 q^B0.                              (2)
Proof: in affected trees use a positive surrogate for absolute values, setting each cut to 1 and replacing each affected row by m prod(child surrogate)+1. Unaffected subtrees have true positive labels and root value <= product of their smooth multipliers (strict for a nonempty subtree). These choices bound the magnitude, inductively. The affected part includes precisely the cut vertices and their strict ancestors. At each affected ancestor select one affected child, obtaining disjoint paths from the k cuts. At the j-th ancestor along a selected path, j>=1, the selected child's surrogate is >=2^j-1 (start at 1 and iterate z->2z+1). The relative +1 correction is therefore at most
  (2^(j+1)-1)/(2^(j+1)-2).
On a selected path of length r, these corrections multiply to <=(2^(r+1)-1)/2^r<2, also for r=0. All unaffected side subtrees contribute at most their smooth products. Multiplying along the forest proves (2), including components untouched by cuts. No bound on branch count, height, leaf count, multipliers, or selected cut size.

## 3. Exact exceptional case and local divisor-cell inequality
If Q_C=1 then D0=1, k even, all visible rows have multiplier EXACTLY 2, and there are no visible genuine leaves. To see this, each shadow root has absolute value 1. A visible row with shadow -1 would give m prod=0, impossible; if it has shadow +1 then m prod=2, hence m=2 and every child has magnitude 1. Recurse through visible vertices. A genuine leaf would require m=2 and true label=1, impossible. Every visible row has an even number of immediate cut children (all visible children evaluate to +1); conversely these properties imply Q_C=1 by recursion. In particular the exception removes all foreign-charged ordinary vertices, and every visible vertex has own b-charge 1 when b=2, and own b-charge 0 when b=5. If b=5 in the FULL source, D0=2, so this exception is impossible. For ANY source odd k excludes it, as does an untouched ordinary root or D0>1.
Let r=v_b(Q-1) for Q>1. If Q_C!=1, (1) forces
  min(d,r) <= log_b |Q_C-1|
              < log_b(D0 2^k b^A0 q^B0+1).              (3)
For Q=b^E+1, r=E and d<=A<=E by exact balances, so no min is needed.
For any full divisor cell Q=Phi_(2h)(b^g), h odd, r=g h/rad(h) EXACTLY, including h=1. Indeed Q=prod_(j|rad(h))(1+b^(rj))^mu(rad(h)/j) by inversion. Modulo b^(r+1) it equals 1+mu(rad(h))*b^r, the other j>=3 terms vanish; the leading coefficient is a unit. Hence (3) constrains every divisor cell, not just prime-power layers; either pure shadow exception, small path own charge, or visible-resource cost at least min(d,r). No compositeness or factorization-size restriction.

## 4. Individual row bound and quantitative dispersion
In a full source choose the singleton cut C={v}. The shadow is negative, so nonvanishing is automatic in BOTH parities of either source. Denote by Inc(v) all vertices neither ancestors nor descendants of v, excluding v itself. The visible charges consist precisely of the strict ancestors and Inc(v). Using (2)-(3), cancel the strict ancestor own charge from the two sides:
  alpha_v < A_Inc(v) + B0 log_b q + log_b(2D0+1).        (4)
In fact in (3) the RHS inside log is <= (2D0+1)b^A0 q^B0. This is an upper bound on the own charge at v using ONLY own charge at incomparable vertices, plus visible foreign charge and direct factor.
For the five source (alpha=w_v, beta=h_v):
  w_v < W_Inc(v) + H0 log_5 2 + 1.                     (5)
Here H0=Y-H(T_v); W=sum w=e-X. Equivalently if W_anc and W_desc denote strict ancestor and descendant own charges,
  2w_v + W_anc + W_desc < W + 1 + (Y-H(T_v)) log_5 2.    (6)
This excludes a single vertex carrying essentially all of the five-side own charge whenever e-X is large relative to X. For any upward path P of k ordinary vertices, write Woff=total five-own charge outside P. Each Inc(v) is outside P, and the complete subtree heights H(T_v) along the path are distinct positive integers, giving sum H(T_v)>=k(k+1)/2. Summing (5):
  W < (k+1)Woff + k + log_5(2)*(kY-k(k+1)/2), k>=1.     (7)
Since k<=Y, for every such P,
  W < (Y+1)Woff+Y+log_5(2)*Y(Y-1)/2.
These are unconditional necessary inequalities for any actual solution; for example if all own charge is confined to one arbitrarily long path, e<X+Y+log_5(2)*Y(Y-1)/2, a quadratic bound replacing the general exponential e<2^Y for this concentration pattern. More generally if e-X exceeds that quadratic, every path leaves a quantitatively positive charge outside it. No restriction on the number or shape of the other trees is needed for (5)-(7). This is not a uniform X upper bound.
For the binary source (alpha=h_v, beta=w_v, D0=5^c), (4) gives
  h_v < H_Inc(v) + (W0+c) log_2 5 + log_2 3
      <= H_Inc(v)+X log_2 5 + log_2 3.                 (8)
Thus large binary own height at one row forces substantial incomparable own height or transfer. With an arbitrary upward path P of k vertices,
  H=a-Y < (k+1)Hoff + k(X log_2 5+log_2 3).
This controls concentration but not arbitrarily many small heights.

## 5. Foreign-charge contrast against an arbitrary exponent reference
There is also a foreign-modulus bound directly on X-bearing binary rows; it does NOT require source exponents to divide one another. For a FULL source with exponent E, choose any reference E'>=1 with E'!=E (not necessarily a solution), and let ell=v_q(b^E-b^E'). If k is odd, the shadow Q_C is negative while b^E'+1 is positive. By (1),
 min(t+v_q(D0),ell) <= v_q(Q_C-(b^E'+1))
                    < log_q(D0 2^k b^A0 q^B0+b^E'+1).  (9)
For b=2, q=5 and E=a,E'=a', ell=0 unless 4 divides a-a'; otherwise ell=1+v5(a-a') by LTE. Thus (9) applies to two arbitrary solutions in a common congruence class, with the precise precision dictated by their exponent difference, not actual integer divisibility. In a singleton cut, t is own foreign charge plus all strict-ancestor foreign charges. If ell>=t+c, (9) bounds this path transfer by visible resources and the reference exponent; the bound remains valid for every singleton when ell is smaller, but then only its clipped transfer is controlled. For b=5, q=2, E=e, E'=e', ell=2+v2(e-e') since 5=1 mod4. No claim that the required high congruence precision follows uniformly from arbitrary pairs or that visible resources are bounded.

## 6. Scope, dependencies, verification
The antichain congruence is a generalization of prior five-frontier-valuation-20261215's unamplified own-charge cutoff and prior joint-shadow-escape-20261215's path amplification in a special affine-block setting. Previous incomparable-overlap-cell-contrast compared two actual solutions; this report permits a single actual solution with arbitrary cuts and arbitrary divisor cells, and (9) any exponent reference. Targeted review of prior reports also included subtree-charge-tail-20261215-2221, row-frontier-divisibility-20261215, odd-terminal-budget-20261215, binary-global-charge-20261215, source-order-sparsity-20261216, moving-gcd-dispersion-20261216. See prior ledger entries for earlier results.
The exact official H2 bounds a under single-five exponent restrictions (e>=41, parity and congruence filters): https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; both R2 children open. No official statement or assumptions changed. The open obstacle is to bound actual X, rather than only e(X) or rule out charge concentration: unbounded own charge may spread over incomparable branches and foreign comparison precision ell in (9) may be too small. No global closed proof, no Lean verification, no official submission or priority claim.
Classical sources: Subbarao-Warren 1966 DOI 10.4153/CMB-1966-018-4, Graham 1989 https://www.fq.math.ca/Scanned/27-4/graham.pdf ; Maciejewski bounded-box arXiv:2605.20475 does not prove finiteness. Finite arithmetic checker tests synthetic odd-integer forests (not claimed genuine solutions), actual known small full balances and divisor-cell valuations. Proof does not depend on checking finite sample.
