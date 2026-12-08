# Fermat-base packet has three leaves: sharp H2 high-dyadic leaf floor and five-leaf classification

2026-12-09 JST. M paper proof of stronger corollary; C finite exact arithmetic controls. Original assigned H2 and Erdős1052 remain OPEN. This strengthens the one-extra-leaf count in PROOF.md of this directory by one **without** any zero-five-charge hypothesis. The older count is correct but non-optimal. No new Lean or official checker has been run.

## 1. Setting

Assume an actual exact squarefree-ordinary unitary-perfect balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)
       = 2^(a+1) 5^e prod_(p in P) p,             (E)

with distinct ordinary primes P, and `a=2^k u`, k>=2,u odd. Let F_k=2^(2^k)+1 be the *base binary packet*. The preceding PROOF.md establishes: ordinary roots from this packet are disjoint plus-closed components, exactly one r0 is 2 mod3 and supplies the unique 3, and T_r0 has at least two leaves. All other ordinary vertices are 1 mod3. No 5 divides F_k. The exponent e must be even. Squarefree ordinary source factors are forced by (E). These are genuine E assumptions; we do not assume F_k's known factorization or its primality status.

## 2. The Fermat packet always has at least THREE leaves

**Theorem.** The union of complete components rooted at the odd prime divisors of F_k has at least three distinct leaves for every actual (E) with k>=2.

If F_k is composite, its ordinary factorization has at least two distinct primes by the squarefree source condition. The distinguished r0 has at least two leaves, and a second distinct root's disjoint component has at least one leaf. So the packet has at least three.

Suppose F_k is prime. Then r0=F_k itself, and r0+1=2(2^(b-1)+1), b=2^k. Since F_k=2 mod5, the root row has w=0 and h=1. It has 3 as a child, exactly once. Suppose the entire rooted component had only two leaves. Since 3 is itself a leaf, r0 has precisely one other immediate ordinary child q; otherwise disjoint child subtrees already yield at least three leaves. Hence

    F_k+1=2*3*q,     q=(2^(b-1)+1)/3             (2.1)

where q must be an ordinary prime other than3 by exact source squarefreeness. Because b-1>=3, the equation 3q=2^(b-1)+1 gives

    q=3 mod8, so h(q)=v2(q+1)=2.              (2.2)

Since b=2^k is divisible by4, b-1=3 mod4 and 2^(b-1)=3 mod5. Dividing 3q=2^(b-1)+1 by 3 modulo5 gives

    q=3 mod5, so w(q)=v5(q+1)=0.              (2.3)

But q!=r0 and q!=3, so unique 3 supply forces q=1 mod3, as well as all ordinary children of q. Reducing the entire q+1 row modulo3 gives

    q+1=2 mod3  but  2^h(q+1) 5^w(q+1) prod(children)=2^2*1=1 mod3,

contradiction. Thus F_k prime also requires at least three leaves. QED.

An independent shortcut in the k even prime-Fermat case is that b-1 is divisible by3, so 2^(b-1)+1 is divisible by9 and F_k+1 contains 3^2, violating unique supply. The above proof works for all k>=2 and does not use this additional factorization fact.

The result does NOT assert F_k composite, does not identify any unknown Fermat prime factor, and does not prove the global E impossible.

## 3. Global all-source bounds

There are tau(u) separate nontrivial binary cyclotomic packets

    2^a+1=prod_(d|u) Phi_(2d)(2^(2^k)).

Under (E) their ordinary prime closures are disjoint. Base packet d=1 contributes at least3 leaves, and every other packet contributes at least1. Thus, writing L_B for all binary-source leaves,

    **L_B >=tau(u)+2.**                           (3.1)

For e even write e=2^s v, s>=1,v odd. As proved in the preceding PROOF.md, the five-source packets give at least tau(v) leaves. Therefore the full ordinary forest has

    **L(P) >=tau(u)+tau(v)+2 >= Omega(u)+Omega(v)+4.**  (3.2)

The earlier full-forest inequality `L>=tau(u)+tau(v)+1` in PROOF.md is hence valid but superseded by (3.2). Omega counts odd prime factors with multiplicity. This refinement is uniform in a,e and the full transfer and five charges; no upper bounds on those are assumed.

## 4. Literal high-dyadic H2 consequences and the five-leaf boundary

The literal assigned H2 has e>=41 and 8 not dividing e. For k>=2 we proved e must be even; hence s=v2(e) belongs to {1,2}. Since e>=41, the odd part v=e/2^s exceeds1, hence tau(v)>=2. Also tau(u)>=1. Equation (3.2) yields

    **L(P) >=5**                                  (4.1)

for every hypothetical H2 solution in its k>=2 branch, including the permitted k=20,24 and k>=33. If u>1, or tau(v)>=3, then L(P)>=6. A family with a fixed total leaf count L0 satisfies Omega(u)+Omega(v)<=L0-4.

If an H2 solution has exactly five ordinary leaves (the minimum allowed by (4.1)), necessarily

    u=1,  a=2^k,
    v=q an odd prime, e=2^s q, s in {1,2},
    5-source packet Phi_(2q)(5^(2^s)) is prime,
    Fermat number F_k has at most two distinct prime factors. (4.2)

Proof: equality in (3.2) forces tau(u)=1 and tau(v)=2, i.e. u=1 and v=q prime. There are exactly two five-source packets, each with at least one leaf. Therefore each packet has precisely one ordinary source root, forcing the nonbase packet value Phi_(2q)(5^(2^s)) itself to be prime by source squarefreeness. (The base packets are respectively (5^2+1)/2=13 and (5^4+1)/2=313, both prime.) The entire binary Fermat packet has precisely three leaves. Since the unique 3-supplying root has at least two leaves, there can be at most one other ordinary source root; F_k is squarefree, hence prime or a product of two distinct primes.

When k is even, F_k itself cannot be prime in any genuine E: if prime, its row F_k+1 has v3>=2 as noted in section 2. Therefore in the five-leaf k-even subcase F_k must be a product of **exactly two distinct primes**, and the other root has a one-leaf unary component. In the k-odd case F_k may be prime or semiprime by these arguments; neither shape is proved to occur. Further original H2 modular filters may exclude individual exponents and must be preserved.

This is an exact *necessary-form* result for the minimal-leaf branch, not an existence theorem. No general method is known here to exclude prime values Phi_(2q)(5^(2^s)) for arbitrary q, to force more than five leaves in every case, or to bound internal exceptions on such unary arms. Both official structural children remain OPEN.

## 5. Reproducibility and sources

The supplement `check_packet.py` performs exact integer packet decompositions and congruences, and records the 3^2 shortcut for even k; it does not enumerate hypothetical H2 solutions. It runs separately from the standard-library `check.py` in the same directory. References: [main proof](PROOF.md), [prior packet terminal-denominator result](../packet-terminal-denominator-20261209/PROOF.md), [first fork](../first-fork-simultaneous-20261208/PROOF.md), [official target text](../h2-further-proof-20261207/TARGET_H2.txt), and https://www.erdosproblems.com/1052 .
