# Repeated mixed-template peeling with protected rational denominators
2026-12-15 JST. Effective all-size bounds on a and X in the odd-a assigned H2 under a compressed-template complexity condition. No restriction on the individual heights, five-charges, prime sizes, repetition counts, or lengths of repeated intervals. This is not an unrestricted absolute upper bound; the template complexity itself remains unbounded.

## 1. Setting and compressed forest
Let n=2^a 5^e prod p be an actual single-five UPN, with a odd, ordinary distinct odd primes p outside 5, and unique ordinary supply. Its ordinary row is
    p+1=2^h 5^w prod(children), h>=1, w>=0.
The two complete forests have source root products 2^a+1 and (5^e+1)/2. The binary forest has 3 as an actual isolated root (since a odd), hence every other ordinary label is 1 mod 3 and every other row has h+w odd. Direct binary five-charge is zero. Let X be binary total w and Y five-side total h. Exact valuations give a=Y+H2, e=X+W5, 2^Y<5^X<2^(Y+1), X>=1. In particular 2X<=Y<=a and X<=e. The ordinary abundance of either forest is <2, as is that of any subforest.

Remove isolated root 3 before compressing the binary forest. For the five forest keep all vertices. Partition each chosen forest into base rows (all leaves and branches, optionally some unary rows) and disjoint contiguous unary blocks. In each block, in ascending order, the multiplier list consists of k>=1 exact repeats of a template (m_1,...,m_t), each m_i=2^h_i 5^w_i. Templates may differ from one block to another. Define K=count of base rows plus sum of template lengths t. No bound on any m_i or k. Every finite forest admits such a representation (single rows suffice), but its minimum K is not known to be bounded. For the protected binary theorem we require each template to have ODD length. Every repeated constant-multiplier run qualifies. For the five source there is no restriction on template length.

At any node or block use D for the total smooth row product below and including it; P for its top label, f=P/D. A base row of multiplier U with child subtrees of normalized values f_i and smooth products D_i has D=U prod D_i and
    f=prod f_i - 1/D.
This adds one signed correction of denominator D.

## 2. Exact repeated-template correction by reciprocal atoms
For one block write D0 for the product in its base subtree, f0=P0/D0, M_j=prod_(i<=j)m_i, M=M_t, D1=D0 M^k. Composing the updates p->m_i p-1 and dividing by smooth product gives
    f1=f0 - sum_(j=1..t) [M/(D0 M_j (M-1))]*(1-M^(-k)).
For j<t decompose its subtracted term as
    1/(D0 M_j) + 1/(D0 M_j (M-1))
      - 1/(D0 M^(k-1) M_j (M-1)).                      (A)
For j=t use the simpler expression
    1/(D0 (M-1)) - 1/(D1 (M-1)).                       (B)
Thus the normalized forest admits N atoms, N=number of base rows + sum_blocks(3t-1) <=3K. Each atom is plus or minus the reciprocal of a positive integer d. At each block every denominator d has smooth part exhibited as a divisor of D1, times either 1 or M-1. This exact divisibility is essential: splitting the last positive term incorrectly using D1*M_j would lose the protection below.

Sort all atoms by nondecreasing d, with negative atoms before positive atoms in ties; preserve all multiplicities, including cancelling pairs when k=1. At every prefix the positive member of each pair in (A) or (B) is restored only after its corresponding negative member (the second term in (A)). Define f_l as the product at the forest roots using only the first l corrections in the recursive normalized formulas. f_0=1, f_N=R/Dtot, R=ordinary root product, Dtot=product of all row multipliers.

Positivity: at a base row its partial unnormalized value is U prod P_i minus 0 or 1. Each child partial P_i>=2 inductively; a leaf U>=4. At a block its partial correction is nonpositive, bounded in magnitude by the sum of ALL negative atoms. This sum is exactly the infinite periodic tail correction in units 1/D0, and is <=1/D0 since every m_i>=2 and sum_(l>=1)2^(-l)=1. Hence its partial unnormalized value is >=M^k(P0_partial-1)>=2. This induction also proves every partial normalized value is >0 and <=1: all local net corrections are nonpositive. It requires no descendant-first ordering. In particular 0<f_l<=1.

Changing any atom of denominator d changes the forest value in magnitude by <=1/d: its effect going upwards crosses unary blocks unchanged and multiplies by normalized siblings in (0,1] at a base row and at the root product. Consequently
    |f_N-f_l| <= N/d_(l+1)                             (C)
when l<N. In the expansion of f_l, each monomial selects atoms only from pairwise disjoint subtrees and at most one per node/block; this follows recursively from the form product(children) plus selected local atoms. Thus its denominator divides prod_(i<=l) d_i. The rational height h(f_l) is <= S_l=sum_(i<=l) ln d_i because 0<f_l<=1.

## 3. Protected rational partial values, without global smoothness
Put G=prod_blocks(M-1). Each partial unnormalized base row is U prod P_i minus 0/1, so its denominator divides the product of the child denominators. Each partial block has unnormalized value M^k P0 plus fractions whose denominators divide M-1, by (A),(B). Induction through disjoint components shows
    G Dtot f_l is an integer for every l.              (D)
We do NOT require d_i smooth (unlike the earlier multiplier-two compression). G is always odd, since M even. For the binary theorem M is a product of odd many multipliers each -1 mod 3; hence M-1=1 mod 3 and 3 does not divide G. This explains why ordinary even-length templates are not claimed for that theorem.

For the binary forest minus 3, take beta=2, E=a, g=3, s=1. For the full five forest take beta=5, E=e, g=2, s=1. In each case the exact source identity is
    beta^E+1=A f_N, A=g Dtot, beta^E+1<=A<3 beta^E,
since A=(beta^E+1)*ordinary abundance of the chosen forest, which is <2, and beta^E>=3 in the assigned H2. By (D), G A f_l is an integer divisible by g. The denominator G is coprime to g (g=3 in the odd-length binary case, g=2 for all five templates). Thus A f_l cannot equal beta^E, because G beta^E is coprime to g. This works for ALL partial values, with no upper bound on G or the template multipliers. The binary argument uses the isolated fixed root 3, not the global ordinary factorization of any partially restored expression.

## 4. Matveev peeling with explicit bound independent of multipliers
Let C=10^12, L=1+ln(4E+4), V=1+ln g<=3, Z=V+ln(6N)+1 for N>=1. For each l write Lambda_l=A f_l/beta^E-1, which is nonzero by Section 3. Apply the degree-one positive-rational product form of Matveev's theorem (Bravo-Herrera, Theorem 3, https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf) to 2,5,g f_l, with the exponents from Dtot/beta^E and 1. Their absolute values are <4E+4 because Dtot<=A<3 beta^E. The respective height parameters 1,2,V+S_l satisfy the theorem since h(g f_l)<=ln g+S_l, and |ln(g f_l)|<=h(g f_l). The constant 1.4*30^6*3^4.5*2<C (and smaller t<=2 constants also fit; trivial bases can be omitted). Therefore
    |Lambda_l| > exp(-CL(V+S_l)).
The exact final Lambda_N=beta^(-E) and (C) give, for l<N,
    |Lambda_l| <= beta^(-E)+3N/d_(l+1).
Stop whenever E ln beta<=CL(V+S_l)+ln 2; otherwise
    ln d_(l+1)<ln(6N)+CL(V+S_l).
With z_l=Z+S_l this implies z_(l+1)<=(CL+2)z_l<=3CL z_l. At l=N stopping is compulsory by the same lower bound and exact final Lambda. At stopping E ln beta<=2CL z_l<=2CL Z(3CL)^N; using ln beta>1/2, L<4+ln E yields the intentionally weakened bound
    E < 2 Z [3C(4+ln E)]^(N+1).
Set r=N+1, t0=ln E. The elementary inequality 4+t0<=4r exp(t0/(4r)) holds for all t0>=0 (e^x>=1+x and r>=1). Thus E^(3/4)<2Z(12Cr)^r. Since Z<=8N, a simple explicit bound is
    E < B(N) := [16 N (12 C (N+1))^(N+1)]^2.           (E)
The inequality is intentionally rounded upwards. It does not use a bound on G, m_i, k, row count, or prime sizes. For an empty chosen forest the source identity would be beta^E+1=g, impossible in the assigned H2. Hence N>=1. B is increasing for positive integer N.

## 5. New consequences for the requested absolute boundedness
Let K2 be the minimum complexity of admissible odd-length template representations of the binary forest minus 3, and K5 the minimum complexity of unrestricted template representations of the full five forest. Both are positive in actual assigned H2. Since N<=3K, (E) gives
    a < B(3K2),    e < B(3K5),
    X < min(B(3K2)/2, B(3K5)).                          (F)
For constant runs only (t=1), use N=#base+2*#runs instead, which is a sharper direct bound. For instance if the binary forest minus 3 is a single complete unary chain with at most r constant multiplier runs above its leaf, take N=1+2r. No prior bound on the actual multipliers or their repetition counts is needed. This is stronger than counting every unary multiplier other than 2 as one critical vertex: even repeated multipliers containing arbitrarily high five-charge can be compressed. The five result additionally compresses arbitrary even-period templates.

If X is unbounded along a family then BOTH K2 and K5 must tend to infinity, since a>=2X,e>=X. More quantitatively ln B(N)<=6(N+1)ln(12C(N+1)). If N<=ln E then
    N+1 > ln E/[6 ln(12C(ln E+1))],
and if N>ln E the same inequality is immediate. In particular each side's minimum atom count, and hence its template complexity, must grow at least on the order of ln X / ln ln X (as X->infinity). This rules out bounded-template-complexity escape in both colors, not just recurrent infinite rays. It applies to finite actual solutions without extracting a diagonal limit; arbitrarily large individual repeated blocks are allowed.

The full binary bound gives an absolute finite enumeration in any class with fixed upper bound K2 (using earlier e<5^X, from five-frontier-20261215). The five bound alone bounds X and e, but does not prove a bounded for fixed X. Neither K2 nor K5 is known to be bounded for all actual H2 solutions. Even-period binary templates can have M-1 divisible by 3, so the protection argument is not asserted for them. In particular (F) is a conditional upper bound, not the requested unconditional numerical bound on X, nor a proof of H2. No Lean check, official submission or exhaustive novelty-priority audit.

## 6. Sources and exact arithmetic controls
- Official H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Previous atomic peeling (pure multiplier-two stretches): local atomic_peeling/PROOF.md; earlier actual single-five e<5^X: local deliver/PROOF.md.
- Previous run complexity: https://github.com/miracleyacchi-lab/open-math-research/blob/c329a46620cb78d3a98024d923d5ba128366854b/Erdos1052/Reports/odd-run-complexity-20261215/PROOF.md
- Previous mixed recurrence restriction: https://github.com/miracleyacchi-lab/open-math-research/blob/b43ce33a443d13497d73bfb329304816fea8663c/Erdos1052/Reports/odd-recurrence-scc-20261215/PROOF.md
- Matveev product-form theorem (Theorem 3 in Bravo-Herrera, cited URL, page 6), live retrieval checked; no unverified numerical approximation is used.
- Run python3 check.py: exact rational controls of atom identities, arbitrary globally sorted prefixes, denominator protection, positivity, height denominator and difference estimates; synthetic arithmetic forests only, not claimed UPNs. The analytic theorem is the proof in Sections 1-5, not a finite extrapolation.
