# Erdős 1052 — source-leaf order obstruction, mod-8 forced branches, and simultaneous leaf budgets

**2026-12-09 JST. Status:** M = complete elementary paper proofs of the displayed implications; C = finite independent arithmetic regression; O = assigned original H2 and the full Erdős problem remain OPEN. No newly checked Lean module, official checker verdict or Left to Solve submission. No historical priority claim.

## 0. Literal domain and research continuity

The literal assigned theorem `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` asks for an *absolute* upper bound for `a=v_2(n)` in all of its original filters, including `e>=41`, both admissible parities of `e`, and the original binary/exponent congruence exclusions. Here we prove necessary statements for the broader exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)
       = 2^(a+1) 5^e prod_(p in P) p,           (E)

where `a,e>=1` and `P` is a finite set of *distinct* odd primes excluding 5 (ordinary primes). In a genuine (E), each ordinary prime has exactly one supplier, namely one source `2^a+1`, `5^e+1`, or a strictly larger `p+1`. Hence the two sources generate disjoint, complete, strictly descending forests of ordinary primes `B` and `C`. For an ordinary prime p its row is

    p+1=2^h_p 5^w_p prod_(q in children(p)) q,  h_p>=1,w_p>=0;

all ordinary factors of the row have valuation one. For a complete component T rooted at r write `H(T)=sum v_2(p+1)`, `W(T)=sum v_5(p+1)`, `L(T)=number of leaves`, and `F(T)=prod (1+1/p)`. Exact telescoping is `r F(T)=2^H(T) 5^W(T)`; `F(T)<2` in (E).

This report is a targeted new use of multiplicative orders, quadratic reciprocity, and a three-class mod-8 flow. Inherited evidence: [first-fork-simultaneous](../first-fork-simultaneous-20261208/PROOF.md), [child-frontier-leaf-cap](../child-frontier-leaf-cap-20261208/PROOF.md), [packet-terminal-denominator](../packet-terminal-denominator-20261209/PROOF.md), [charged-denominator-fibers](../charged-denominator-fibers-20261207/PROOF.md), and the archived literal [target](../h2-further-proof-20261207/TARGET_H2.txt). The earlier first-fork proof already uses the uniqueness of the 3 supplier and the local Fermat dyadic budget. Its facts are not claimed novel here. The additional deduction is the exact source-leaf order obstruction and the sharpened zero-charge root leaf/height budget, combined for both source colours.

## 1. The binary-source leaf order theorem — no global forest assumptions

**Theorem 1.** Let `p=2^h 5^w-1` be an odd prime, `h>=1,w>=0`. If `p|2^a+1`, then `v_2(a)<=1`. More precisely:

* `h>=3` is impossible for any a: p=7 mod 8, so 2 is a quadratic residue modulo p while `(p-1)/2` is odd, forcing `ord_p(2)` odd, incompatible with 2^a=-1.
* `h=2` forces `v_2(a)=0`, since p=3 mod 4 and so `v_2(p-1)=1`.
* `h=1` forces `w>=1`, `w` even, and `v_2(ord_p(2))<=2`.

**Proof of the last, nontrivial case.** For h=1 and w=0, p=1 is not prime. For w>=1,

    p=2*5^w-1,     2*5^w=1 (mod p).

Thus `ord_p(2)=ord_p(5^w)`. Also `p=4 (mod 5)` and by the quadratic reciprocity law `(5/p)=(p/5)=(4/5)=1`. Hence `5` is a square in the cyclic group of order p-1, so `ord_p(5)|(p-1)/2`. The exact valuation is

    v_2(p-1)=1+v_2(5^w-1)=3+v_2(w).

For completeness, `v_2(5^w-1)=2+v_2(w)` follows by writing `w=2^t s` with s odd: `v_2(5^s-1)=2`, while squaring once multiplies by `5^(2^j s)+1`, which has v2=1; induct on t. Thus

    v_2(ord_p(5))<=2+v_2(w),
    v_2(ord_p(5^w))
       =max(0,v_2(ord_p(5))-v_2(w)) <=2.

(The power-order identity follows from `ord(g^w)=ord(g)/gcd(ord(g),w)`.) Since `p|2^a+1`, `ord_p(2)` has precisely 2-adic valuation `v_2(a)+1`, proving `v_2(a)<=1`. If w is odd, `p=2*(-1)^w-1=0 (mod3)` and p>3, contradicting primality; so w is even. The h>=2 cases follow as stated from the elementary 2-adic order bound and quadratic supplement for 2. QED.

**Corollary 1.** For any genuine (E) with `4|a`, **every ordinary binary-source root has at least one ordinary child**. This does NOT assume bounded five-charge, bounded e, fixed root size, or high-dyadic packet factorization. It is false to infer the same no-leaf assertion for the five-source roots: for example, prime 31249=2*5^6-1 has `ord_31249(5)=1736`, and therefore divides `5^868+1` with `v_2(868)=2`. This is a local source/leaf witness, not an E solution.

## 2. The Fermat base root and the mod-8 fork

Now impose genuine (E) and `k=v_2(a)>=2`, so `a=2^k u`, u odd. Put b=2^k and F_k=2^b+1. It divides the binary source, is 2 mod 3, and has no 5 factor. Ordinary supply uniqueness makes its prime factors squarefree. Therefore exactly one true binary-source root `r0|F_k` is 2 mod 3: each such root supplies the prime 3 in its `r+1` row, so there cannot be two. The vertex 3 is a direct ordinary child of r0, with valuation one in r0+1. Every other ordinary vertex is 1 mod 3. If e were odd, 3 would also divide `5^e+1`, contradicting unique supply. Thus **e is even**.

The order of 2 modulo r0 is 2^(k+1); quadratic supplement for 2 gives r0=1 mod 2^(k+2), in particular r0=1 mod16. Therefore `h(r0)=1` and

    r0+1=2 * 3 * 5^w * J,   J=prod_(q child of r0, q!=3)q,
    3*5^w*J=1 (mod 8).                            (2.1)

Reducing mod 4 gives `J=3 mod4`, as `5=1 mod4`. Consequently at least one additional child q is 3 mod4. Since q !=3 and q=1 mod3, necessarily q=7 mod12 and `h(q)=v_2(q+1)>=2`. This proves:

    L(T_r0)>=2,                 H(T_r0)>=1+2+2=5.    (2.2)

The first term uses child 3 and another disjoint child subtree; every subtree has a genuine leaf. The second is the contribution from r0, the leaf3 (h=2), and q (h>=2). This is an elementary local fork at the root, not the deeper first non-3 fork from the inherited report.

## 3. Sharpening when the whole base component has zero five-charge

**Theorem 2.** If in addition `W(T_r0)=0`, then

    L(T_r0)>=3,                 H(T_r0)>=12.        (3.1)

**Proof.** All ordinary vertices except r0 and3 are 1 mod3, and all rows in T_r0 have w=0. For a vertex q other than r0 or3, its children also are 1 mod3 and

    2 = q+1 = (-1)^h prod(children) (mod3).

Therefore every such h is odd. In particular q cannot be 3 mod8, since then h=v_2(q+1)=2. Thus the non-3 children of r0 belong to the residue classes {1,5,7} mod8.

At r0, w=0 in (2.1), hence J=3 mod8. The group of units modulo8 is {1,3,5,7} with `5²=7²=1` and `5*7=3`. Since residue 3 is unavailable among child factors, the product J can be 3 only if there is an odd number of child primes 5 mod8 and an odd number 7 mod8. In particular there are distinct **direct children** q5=5 mod8 and q7=7 mod8, besides3. Their descendant trees are disjoint. This gives at least three different genuine leaves, one in each of the 3, q5, q7 subtrees.

The q5 row satisfies h(q5)=1; it is not a leaf, as w=0 and q5+1=2 would give q5=1. Its presence is additional to that of the distinct root r0, which also has h=1. The leaf3 has h=2. The other two leaves have form `2^h-1` with h an odd prime >=3 (the unique leaf3 is already allocated), and being distinct, their exponents are distinct. Thus their h values total at least 3+5. Summing the two nonleaf h=1 values and the three leaf contributions yields

    H(T_r0)>=1+1+2+3+5=12.

No amount of unmarked unary depth can decrease this total. QED.

The local plus-closed tree rooted at prime 2417, with rows

    2417+1=2*3*13*31,
    13+1=2*7,  3+1=4, 7+1=8, 31+1=32,

has W=0, H=12, L=3 and `v_2(ord_2417(2))=3`. Thus the integer 12 is *sharp for these local order and forest conditions*, not for the genuine Fermat-base requirement. The root 2417 divides 2^604+1 but NOT F_2=17: the true base root in a global E would be 17, causing repeated 3 supply. This local tree is explicitly **not** a unitary-perfect example or an H2 witness.

The inherited Fermat-local budget `H(T_r0)<=2^k+1` follows from `r0<=F_k=2^b+1`, `r0 F(T_r0)=2^H5^W` and `F(T_r0)<2`. For k=2,3 it contradicts (3.1), so any hypothetical exact E with k=2 or3 must have `W(T_r0)>=1`. This does not bound W or rule out all k>=4.

## 4. Whole-binary-forest source counts and leaf budget

Let `R2` be the number of true binary source roots, `L_B` the total binary leaf count. Since all binary roots are internal by Theorem 1, each contributes H>=2, and the distinguished r0 contributes H>=5; therefore

    H(B)>=2 R2+3.                                  (4.1)

Also `L_B>=R2+1` due to the two distinct leaves under r0. In the zero-base-charge case these strengthen to `H(B)>=2 R2+10`, `L_B>=R2+2`.

Write `a=2^k u`, u odd. By the cyclotomic decomposition

    2^a+1=prod_(d|u) Phi_(2d)(2^(2^k)),

each factor >1, and the factors cannot have a common ordinary prime in genuine (E), because that would give a square ordinary factor on the left. Thus `R2>=tau(u)` where tau counts positive divisors. So

    L_B>=tau(u)+1 >=Omega(u)+2.                       (4.2)

Omega counts odd prime factors *with multiplicity*, and `tau(u)>=Omega(u)+1` follows from the elementary inequality prod_i(alpha_i+1)>=1+sum_i alpha_i.

## 5. Five-source colour, fixed leaf count, and both exponent odd parts

Because k>=2 forces even e, write `e=2^s v`, s>=1 and v odd. In the literal H2 additionally `8∤e`, so s is exactly 1 or2. The factorization

    5^e+1=prod_(d|v) Phi_(2d)(5^(2^s))

has one factor Q1=5^(2^s)+1 with v2(Q1)=1 and Q1/2>1; the other factors Qd (d>1) are odd and >1. Their ordinary prime factors are disjoint under genuine (E); hence there are at least `tau(v)` five-source roots `R5`. Each generates a disjoint nonempty complete tree and at least one leaf, so `L_C>=R5>=tau(v)`.

Together with (4.2), for every genuine (E) with k>=2,

    **L(P)>=tau(u)+tau(v)+1>=Omega(u)+Omega(v)+3.** (5.1)

In particular the fixed-leaf-child regime `L(P)<=L0` of the official merged H2 reduction forces `Omega(u)+Omega(v)<=L0-3` even when a,e grow and k is unbounded. This bounds the number and multiplicities of odd prime factors but NOT their values or k; it does not solve the fixed-leaf exceptional-vertex problem. When W(T_r0)=0, improve the +1 in (5.1) to +2.

There is also an exact two-colour *height/charge* budget. Define X=W(B) (since 5 does not divide the binary source for k>=2), and let Y=H(C)=floor(log_2(5^X)) from the inherited exact source abundance identity. Then `H(B)=a-Y`, `W(C)=e-X`. Equation (4.1) yields

    **a-floor(X log_2 5)>=2*tau(u)+3**,           (5.2)

or +10 if W(T_r0)=0.

Each five-source root has `h=1`: its 5-order has 2-adic valuation s+1>=2, implying r=1 mod4. If its tree has ordinary children, H(T_r)>=2; if it is a leaf, it has r=2*5^w-1 prime and hence w>=2 is even, so H(T_r)=1 and W(T_r)>=2. In either case H(T_r)+W(T_r)/2>=2. Summing over roots gives

    **2*tau(v)<=2 R5<=Y+(e-X)/2.**               (5.3)

These bounds are necessary resource inequalities, not e-free upper bounds for a. In particular letting X and e grow may satisfy all displayed inequalities. The contribution of charged *internal* vertices remains uncontrolled.

## 6. Scope, independent finite checks, and references

Theorems 1–2 and derived inequalities are mathematical deductions for every size under their stated assumptions; the finite verification is an independent regression, not their proof. No uniform leaf upper bound, internal-exception upper bound, terminal-denominator cap, or absolute `a` bound is claimed. The official H2, its structural children and general Erdős 1052 remain OPEN. This report changes no official Lean file. The sample trees (2417 and 929) are local closure controls only; in particular 929 has `L=2,W=1,ord_929(2)=464`, but is not a Fermat-base factor in an actual E.

Primary definition and status: https://www.erdosproblems.com/1052 ; original 1966 source https://doi.org/10.4153/CMB-1966-018-4 . Classical quadratic reciprocity and `2` supplement: https://dlmf.nist.gov/27.9 (formulas 27.9.2–3). No new factorization of unknown Fermat numbers is used. The report is new paper-level research but not a claim of worldwide first discovery.
