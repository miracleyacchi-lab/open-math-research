# Seven dyadic units per non-base five-source packet in the high-dyadic Erdős 1052 H2 branch

2026-12-09 (JST). Status: **M** exact all-size paper proof for its explicit hypotheses; **C** reproducible independent finite integer controls; **O** literal assigned H2 and Erdős 1052 still open. No claim of Lean kernel certification, official submission, literature priority or complete proof of H2.

## A. Exact target and necessary balance

We preserve the literal assigned target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` (see `../h2-further-proof-20261207/TARGET_H2.txt`), including `e>=41`, both parities in the definition, all 2- and 5-adic filters, and an **absolute** bound on `a=v2(n)` as the still-open conclusion. This proof concerns its high-dyadic subcase `k=v2(a)>=2`, not all H2 branches. A hypothetical solution yields

    (2^a+1)(5^e+1) prod_{p in P} (p+1) = 2^(a+1) 5^e prod_{p in P} p       (E)

where `P` is a finite set of distinct ordinary primes outside 2 and 5. Every ordinary prime has one supplier among the two sources and the row factors `p+1`; its smaller odd prime children form two disjoint complete forests, binary `B` and five-source `C`. All rows have `p+1=2^h 5^w prod(children)`, `h>=1`, `w>=0`. The **dyadic mass** `H(S)=sum_{p in S} v2(p+1)` and **five mass** `W(S)=sum_{p in S}v5(p+1)` are additive over complete disjoint packet forests. `F(S)=prod_{p in S}(1+1/p)` lies in `(1,2)` for every nonempty packet as a subproduct of the exact full `F(P)<2`.

Because `4|a`, the binary source has no 5 factor and `2^a+1=2 mod 3`; a binary true root `2 mod 3` supplies prime 3. Thus `3` belongs solely to the binary forest and **every ordinary vertex in the five forest is 1 modulo 3**. For any such vertex, reducing its row modulo 3 gives

    h+w = 1 mod 2.                                                (A1)

The five exponent `e` must be even, since an odd `e` would give a second supplier of 3 directly in `5^e+1`.

Write `e=b*v` with `b=2^s`, `s>=1`, and `v>=1` odd. H2 additionally requires `8 ∤ e`, so `s=1` or `s=2`. Put `X=5^b`. Its ordinary five-source cyclotomic packets are

    Q_1=(X+1)/2,     Q_d=Phi_(2d)(X),   d|v, d>1.                    (A2)

They are odd, pairwise coprime under (E), free of factors 2,5 and have disjoint complete ordinary prime forests `C_d`. Denote `D=b*phi(d)`, `H_d=H(C_d)`, `W_d=W(C_d)`, `F_d=F(C_d)`. Each non-base Q_d>1, because its cyclotomic-root product is greater than `(X-1)^phi(d)>1`.

Every five-source true root `r|5^e+1` has exact 2-part `2^(s+1)` in `ord_r(5)`; hence `r=1 mod 4` and `v2(r+1)=1`. Additionally `Q_d=1 mod 5` for all `d>1`. If `Q_d` has one source root `r`, then `r=Q_d=1 mod 5` and in fact `r=1 mod 8`: `5^b=1 mod 8` and `Phi_(2d)(1)=1` for odd `d>1` (evaluate `(Z^d+1)/(Z+1)` at Z=1). Any ordinary leaf has shape `ell=2^h 5^w-1`; a prime leaf with `h=1` requires **even `w>=4`** (odd w makes ell divisible by 3, w=0 gives 1 and w=2 gives 49), so such a leaf is `-1 mod 5`.

## B. Uniform bounded distortion of every non-base packet

For odd `d>1`, the Möbius identity gives

    f_d := Q_d/5^D = prod_{t|d}(1+5^(-bt))^mu(d/t).                   (B1)

Indeed `prod_{t|d}(5^(bt)+1)^mu(d/t)=Phi_(2d)(5^b)`, and `sum_{t|d}t mu(d/t)=phi(d)`. With `u=5^-b <=1/25`, define `S=sum_{t>=1}u^t=u/(1-u)<=1/24`. The positive factor product `prod_{t>=1}(1+u^t)` is at most `1/(1-S)<=24/23`, by `1+x<=1/(1-x)` and `prod(1-x)>=1-sum x`. Since the negative and positive Möbius factors are subproducts,

    23/24 < f_d < 24/23.                                          (B2)

The exact complete-tree telescope is

    Q_d F_d= 2^H_d 5^W_d.

Put `j=W_d-D` an arbitrary integer. Since `1<F_d<2`, (B2) yields

    23/24 < 2^H_d 5^j < 48/23.                                    (B3)

For each `H=1,2,3,4,5,6`, the ONLY possibilities for an integer `j` are:

    H=1: j= 0,  2^H 5^j=2;
    H=2: none;
    H=3: j=-1,  2^H 5^j=8/5;
    H=4: none;
    H=5: j=-2,  2^H 5^j=32/25;
    H=6: none.                                                     (B4)

These exhaustive cases require no numeric packet or exponent cutoff; powers of 5 jump across the interval. We now exclude the three surviving H cases.

## C. Exclusion of dyadic heights 1 and 3

`H_d=1`: every source root has dyadic charge exactly 1, so the packet must have exactly one vertex r, itself a leaf, with r=Q_d=1 mod 5. But an `h=1` prime leaf has `r=-1 mod5`, contradiction.

`H_d=3`: (B4) forces `j=-1`. Since `D` is even, `W_d` is odd. Summing (A1), the number `V_d` of ordinary vertices satisfies `V_d=H_d+W_d=0 mod 2`. Every vertex consumes at least one dyadic unit, so `V_d<=3`; hence `V_d=2`. Every true five-source root has dyadic charge 1. There can only be one true root r, plus one child q with dyadic charge 2, and q must be a leaf. Consequently `r=Q_d=1 mod 5`, the root row has no five factor, and `r+1=2q`, so `q=(r+1)/2=1 mod5`. Yet `q+1=4*5^w` gives `q=3 mod5` for w=0 and `q=-1 mod5` for w>0, neither 1. Contradiction.

## D. Exclusion of dyadic height 5

Suppose `H_d=5`. Then `j=-2` by (B4), so `F_d=(32/25)/f_d > (32/25)/(24/23)=92/75`.

**Step 1: a leaf 7 is necessary.** Any complete forest can be partitioned into vertex-disjoint upward prime chains beginning at genuine leaves. An upward chain from leaf `ell` has abundancy factor at most `(ell+1)/(ell-1)`: the next prime is at least `2ell-1`, and the reciprocals telescope. If the packet had no leaf 7, then it has no leaf 3 by (A); it cannot have leaf 31 either, because 31 itself costs 5 dyadic units and its separate true ancestor costs at least 1. The only other prime leaf below 79 is 19. (Direct enumeration of `2^h 5^w-1 <79` gives the primes 3,7,19,31; the other possibilities 9,15,39,49,63 are composite.) At most one leaf can equal 19, all others are at least 79. There must be at least one nonleaf true root, since an all-root-leaf packet with H=5 would consist of five `h=1` mixed roots, each `-1 mod5`, giving `Q_d=-1 mod5` instead of 1. Thus there are at most four leaves, and

    F_d <=(20/18)*(80/78)^3=(10/9)*(40/39)^3 <92/75,            (D1)

contradicting the lower bound. Therefore leaf 7 is present.

**Step 2: no forest with H=5 and leaf 7 is possible.** Leaf 7 costs 3 dyadic units. Every true five-source root costs 1 and cannot equal 7. Exactly two other vertices with dyadic charge 1 occur in its packet; hence the entire packet contains exactly three vertices, forming one of the following complete configurations:

- **One root r in a chain r -> q -> 7.** Here `q=14*5^t-1`, `r=2*5^u*q-1` for integers t,u>=0. Since `r=Q_d=1 mod5`, we have u=0. For t>0, r=28*5^t-3=2 mod5, contradiction. For t=0, r=25 is composite. This configuration is impossible.
- **One root r branching into 7 and an additional leaf ell.** The latter has charge 1, so `ell=2*5^w-1=-1 mod5`. As `r=Q_d=1 mod5`, its own five charge u=0, making `r=2*7*ell-1=0 mod5`, contradiction because r>5.
- **Two distinct roots r and ell: r -> 7, and ell is a leaf.** Then `r=14*5^t-1` and `ell=2*5^w-1` with w even>=4. Because `Q_d=r*ell=1 mod5`, one must have t>0. Primality of r forces t even (odd t makes r divisible by 3), hence t>=2. Their packet has `W_d=t+w`, and H=5 forces `D=W_d+2` by (B4). Therefore

      f_d=Q_d/5^D=(28/25)*(1-1/(14*5^t))*(1-1/(2*5^w))
          >=(28/25)*(349/350)*(1249/1250)>24/23,

  contradicting (B2).

All H=5 possibilities are excluded, independently of factor searches, number of exponent factors and total five mass.

## E. Main packet height theorem and H2 cross-charge consequences

Together, B–D prove:

    **For every actual (E) with 4|a and even e=2^s*v,**
    **every nonbase packet d|v, d>1 satisfies H(C_d)>=7.**       (E1)

This holds for all s>=1 (not just H2 s=1,2), because the proof uses only b>=2 and the 3-free five forest. No bound on e, v, packet prime sizes, side factors, subtree depth, leaf count, or internal exceptions has been made.

For the literal high-dyadic H2 branch, s=v2(e) is 1 or 2 and `v>1` since e>=41. The base packet is explicitly:

    s=1: Q_1=13; 13 -> 7 -> virtual 1, H(C_1)=1+3=4,W(C_1)=0;
    s=2: Q_1=313; 313 ->157 ->79 ->virtual 1, H(C_1)=1+1+4=6,W(C_1)=1.

So with `tau(v)` the number of positive divisors,

    e=2v:    Y:=H(C) >= 4+7(tau(v)-1)=7 tau(v)-3;     (E2)
    e=4v:    Y:=H(C) >= 6+7(tau(v)-1)=7 tau(v)-1.     (E3)

The inherited full two-source balance gives `Y=floor(X log_2 5)`, where `X=v5(2^a+1)+W(B)=W(B)` since 4|a. Thus

    e=2v: X >= ceil((7 tau(v)-3)/log_2 5);
    e=4v: X >= ceil((7 tau(v)-1)/log_2 5).               (E4)

In particular **X>=5 for e=2 mod4, and X>=6 for e=4 mod8**, on the full high-dyadic H2 domain. These are necessary lower bounds on five charge in the binary source forest, not bounds on e or a. If `X=5` in the first branch, or `X=6` in the second, then `tau(v)=2`, so `v` is an odd prime and the unique nonbase five packet must have `H=7` (because the exact Y values are `floor(5 log2 5)=11` and `floor(6 log2 5)=13`). No claim that these low-X configurations exist.

Since tau(v)>=Omega(v)+1, (E2)–(E3) also give lower budgets linear in all odd prime factors with multiplicity. The result strengthens the earlier merely `H(C_d)>=1` packet budget and the subsequent local source-leaf packet restrictions. It does **not** give a uniform upper bound on number of leaves, internal exceptions, terminal denominators, X, e or a, and leaves assigned H2 OPEN.

## F. Independent checks and literature/provenance limits

The accompanying `check.py` checks the exact interval powers and small-leaf path inequality using rational arithmetic; computes positive cyclotomic packet values without floating-point powers; verifies the uniform `23/24...24/23` bound and possible H signatures; checks the base packet closures and the mixed five-source root leaf quadratic gap as a separate supporting lemma; and audits the original H2 parity implications. These are finite regressions of exact algebraic boundary conditions, not full E witnesses or universal proofs. The all-size proofs are in B–E. No new Lean kernel run or official target check is claimed.

Previously used sources: `Reports/source-leaf-mod8-charge-20261209/PROOF.md`, `Reports/source-leaf-mod8-charge-20261209/FERMAT_PACKET_LEAVES.md`, `Reports/packet-terminal-denominator-20261209/PROOF.md`, `Reports/child-frontier-leaf-cap-20261208/PROOF.md`, `Reports/two-path-witness-20261205/PROOF.md`; primary classification: M. V. Subbarao and L. J. Warren (1966), https://doi.org/10.4153/CMB-1966-018-4; S. W. Graham (1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf. External current status: https://www.erdosproblems.com/1052 and https://www.erdosproblemaday.com/report/1052. This packet proof is not located in the checked primary literature and no priority claim is made.

## G. Companion all-size quadratic obstruction for five-source true-root leaves

The bound in E concerns the *total* dyadic mass of packet forests. A separate
useful fact controls a true **five-source root** that is itself a leaf. Suppose
e is even and an ordinary prime p|5^e+1 has no ordinary children. As in A,
v2(p+1)=1, hence p=2*5^w-1. Uniqueness of supplier 3 makes p=1 mod3;
5^w=(-1)^w mod3 therefore forces w even. The possibilities w=0,2
are 1 and 49, not primes, so w>=4. Let e=wt+r, 0<=r<w. Since
2*5^w=1 mod p, the congruence 5^e=-1 mod p gives

    p | (2^t + 5^r).

The right side is positive, hence >=p. Consequently

    2^t >= p-5^r >= 2*5^w-1-5^(w-1)=9*5^(w-1)-1,

and so, with Q_w=ceil(log_2(9*5^(w-1)-1)),

    e >= w*Q_w;   p <= 2*5^(sqrt(e/log_2(5))+1)-1.        (G1)

For the displayed coarse root bound, observe Q_w >=(w-1) log_2(5):
9*5^(w-1)-1 >= 5^(w-1) for w>=1; hence
e >= (log_2 5)*w*(w-1), implying w <= sqrt(e/log_2 5)+1.
All constants are explicit, without a primality search or unproved factorization.
This does not bound nonleaf roots, the source forest, or e, and does not
replace E1; it only controls the terminal-root subcase.

## H. Independent mod-eight shortcut and excluded overinterpretation

Every nonbase packet Q_d is 1 modulo 8, not merely modulo 5. In the
H=3 two-vertex case the root r=2q-1 with q=4*5^w-1 is 5 modulo 8,
already contradicting Q_d=1 modulo 8. In the H=5 two-root configuration
r=14*5^t-1 is 5 modulo 8, whereas the other root leaf
ell=2*5^w-1 is 1 modulo 8 (w even); their product is 5 modulo 8,
again contradicting Q_d. This independent argument supplies a second
route around some of the longer normalized-factor checks. Other H=5
configurations remain excluded as in D. Modulo 8 alone does not prove
that H=7 or H=8 is impossible, and we do not make that extrapolation.
