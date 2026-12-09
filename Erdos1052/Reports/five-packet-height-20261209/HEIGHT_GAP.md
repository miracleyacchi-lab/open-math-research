# Five-source packet dyadic height gap and bounded all-minimal packet count

2026-12-09 JST. Supplement to PROOF.md. All-size paper implications under exact E and `4|a`. H2 and general Erdős 1052 remain OPEN; no new Lean/official checker result. The nonbase packet height lower bound H>=7 is established in PROOF.md, not assumed. This supplement sharpens its allowable H values and derives a conditional packet-count cap from the *full two-source balance*, without assuming a priori bounds on the five exponent or number of packets.

## 1. A source-independent 3-free dyadic mass abundance bound

Under (E) and 4|a, the ordinary prime 3 has its unique supplier in the binary source, so every vertex p in a five-source packet C_d is 1 modulo3; as p is an odd prime and p!=3, p is 1 modulo6.

Let V be the number of ordinary vertices and H=sum_{p in C_d}v2(p+1). Every row contributes >=1, so V<=H. Sort the distinct vertices p_1<...<p_V. Necessarily p_i>=6i+1 (since these are distinct integers 1 modulo6 >=7). Consequently

    F(C_d) = prod_i(1+1/p_i)
            <= prod_(i=1)^V (6i+2)/(6i+1)
            <= U_H := prod_(i=1)^H (6i+2)/(6i+1).          (1)

This applies to arbitrary complete 3-free ordinary forests, regardless of primes, branches, charged vertices or packet polynomial. It uses only distinct primes and the unique supplier of 3.

For each nonbase packet, the normalized product f_d=Q_d/5^D lies in (23/24,24/23) by the exact Möbius proof in PROOF.md, and

    23/24 < 2^H 5^j < 48/23,      j=W-D in Z.             (2)

The integer possibilities for H=1..11 are precisely:

    H=1, j=0; H=3, j=-1; H=5, j=-2;
    H=7, j=-3; H=8, j=-3; H=10, j=-4;
    H=2,4,6,9,11 have NO possible j.                        (3)

The main proof already excludes H=1,3,5. For H=8, (2) gives

    F_d=(256/125)/f_d >(256/125)*(23/24)=736/375,

but (1) gives `F_d<=U_8=3604480/2416729<736/375`, contradiction.

For H=10 similarly

    F_d=(1024/625)/f_d >(1024/625)*(23/24)=2944/1875,

whereas `F_d<=U_10=1048576/679357<2944/1875`.

Hence the new all-size *height-gap theorem* is

    **H(C_d)=7 OR H(C_d)>=12**                  (4)

for every nonbase packet d|v,d>1 of every actual E with 4|a and e even. It does NOT assert that H=7 or H=12 occurs in a genuine E. The same comparison may be extended as a finite sieve for additional H, but no infinite cutoff is claimed.

## 2. If every nonbase packet has H=7, its number is bounded

Keep `e=bv` with b=2^s, v odd, and specialize to literal H2, s in{1,2}. Let k=tau(v)-1 count nonbase packets. Suppose EVERY such packet has the minimal permitted H=7. Equation (3) then forces `W_d-D_d=-3` in each packet, where `D_d=b phi(d)`. Since sum_{d|v, d>1} phi(d)=v-1, total nonbase five mass is

    sum_nonbase W_d = b(v-1)-3k = e-b-3k.       (5)

The exact base five-source trees are:

    s=1, b=2, Q_1=13, 13->7,         H_base=4,W_base=0;
    s=2, b=4, Q_1=313,313->157->79,H_base=6,W_base=1.

Since 4|a implies c=v5(2^a+1)=0, the full source balance gives

    e=X+W(C),    Y=H(C)=floor(X log_2 5),
    1 < 5^X/2^Y <2.                                    (6)

Using (5), the all-minimal branch has exactly

    s=1: X=2+3k, Y=4+7k,
    s=2: X=3+3k, Y=6+7k.                            (7)

Thus the required ratio is a simple geometric progression in k:

    s=1: 5^X/2^Y = (25/16)*(125/128)^k;
    s=2: 5^X/2^Y = (125/64)*(125/128)^k.             (8)

Since 125/128<1, the strict lower bound >1 in (6), combined with exact integer comparisons

    25*125^18>16*128^18,   25*125^19<16*128^19,
    125*125^28>64*128^28, 125*125^29<64*128^29,

gives the all-size packet-count caps

    s=1, e=2v:  k<=18,  tau(v)<=19;
    s=2, e=4v:  k<=28,  tau(v)<=29.                    (9)

The upper ratio <2 in (6) is automatic at k=0 and decreases thereafter: 25/16<2,125/64<2.

**Contrapositive dichotomy.** In an actual high-dyadic H2 configuration, either

    e=2v: tau(v)<=19,   or some nonbase packet has H>=12;
    e=4v: tau(v)<=29,   or some nonbase packet has H>=12.

There is no global finite cap on tau(v), X, e, leaves, internal exceptions or a: the alternative with one H>=12 is not excluded. The numerical 19/29 are not estimates or finite-search cutoffs: they follow from the exact rational inequality 5^3/2^7=125/128.

## 3. A five-bit surplus gap and first two packet-count cases

Let k=tau(v)-1>=1 and let H0=4 if s=1, H0=6 if s=2. The main and current packet theorems give

    Y=H0+sum_(d>1) H(C_d),
    Y_min=H0+7k,
    **Y=Y_min OR Y>=Y_min+5.**                     (10)

Indeed each packet's excess over 7 is either zero or at least 5. Thus no exact E can have a five-source dyadic surplus 1,2,3 or4 relative to the minimum.

For k=1 (v odd prime), the all-minimal cases have (X,Y)=(5,11) for e=2v and (6,13) for e=4v. The next X values (6 and 7 respectively) are impossible: their Y values are 13 and 16, forcing the single nonbase packet to have H=9 and H=10, both excluded. Therefore

    v prime, e=2v: X=5 OR X>=7,
    v prime, e=4v: X=6 OR X>=8.                         (11)

For k=2 (tau(v)=3), the all-minimal cases have (X,Y)=(8,18) at e=2v and (9,20) at e=4v. The next X (9 and 10) are excluded by the same gap: Y=20 or23 would require a surplus of 2 or3. These are just examples of the general inequality (10), not a claim that surviving cases exist.

## 4. Verification and limits

Run `python3 check_height_gap.py` from this directory. It checks (1)-(3) and every rational comparison using Python Fraction, all integer power comparisons in (9), exact base packet charge data, and the first packet-surplus X exclusions. No floating point or truncated infinite argument is used to justify the all-size proofs. The proof uses the existing complete E forest/packet identities and the new main H>=7 bound; it does not independently re-prove the main H5 structural exclusion. Formal Lean compilation/checker and submission have not been run. No unresolved H2 structural child has been closed.

Provenance: `PROOF.md`, `../source-leaf-mod8-charge-20261209/FERMAT_PACKET_LEAVES.md`, `../moving-root-sieve-20261209/PROOF.md` and `../zero-charge-quotient-rigidity-20261207/PROOF.md`; see `Erdos1052/LEDGER.md`. Classical sources: Subbarao–Warren 1966 https://doi.org/10.4153/CMB-1966-018-4; Graham 1989 https://www.fq.math.ca/Scanned/27-5/graham.pdf. The original problem remains open: https://www.erdosproblems.com/1052.
