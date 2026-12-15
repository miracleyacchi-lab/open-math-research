# Fermat-subtree extension rigidity and a single-exponential binary critical-count cap (2026-12-15 JST)

Status: new paper-level deductions from the immediately preceding atomic-one-source-peeling theorem, an explicit Matveev bound, and elementary prime-forest inequalities. No unconditional critical-count bound or official solution. We eliminate the large-a extension of the exact-zero binary prefix, so the bound on a itself is exp(O(M2 log(M2+1))), not the previous two-stage cap through X. We also give a localized necessary proliferation bound for small critical vertices, including the Fermat-prime case. No exhaustive novelty claim.

## 1. Definitions and inherited facts

Actual single-five unitary perfect integer:

    n=2^a 5^e prod_{p in P}p, a,e>=1,
    (2^a+1)(5^e+1)prod_P(p+1)=2^(a+1)5^e prod_P p,

with distinct ordinary odd primes P outside 5. Ordinary prime supply multiplicity is one; descending edges p->q for ordinary q|(p+1) form disjoint complete binary and five-source forests. An ordinary row is p+1=U_p prod children, U_p=2^h 5^w. Every h>=1,w>=0. A complete forest has root product R, smooth product D, and ordinary abundance F=prod(1+1/p), with RF=D and F<2. X is direct and row binary-to-five charge, Y is the total dyadic mass of five forest; 2^Y<5^X<2^(Y+1), X>=1. The binary dyadic mass is a-Y.

Critical vertices are leaves, branching vertices, and unary with U_p!=2; number M2 on binary side, M5 on five side. As in previous report compress pure unary U=2 runs. For compressed vertex with ell pure ancestors and base critical row U, top label P_v and smooth subtree product D_v, write

    P_v=1-2^(ell+1)+2^ell U prod P_child,
    f_v=P_v/D_v=prod f_child - 1/d_v^- + 1/d_v^+,
    d_v^-=D_v/2^(ell+1)=(U/2)prod D_child,
    d_v^+=D_v.

There are exactly 2M atoms for any such forest. Order by nondecreasing denominator, descendant first at ties (negative atom precedes positive). f_k restores first k atoms, f_0=1, f_(2M)=R/D; 0<f_k<=1, D f_k integral, h(G f_k)<=ln G+sum_{i<=k}ln d_i, and single-atom changes bounded in magnitude by 1/d_i. Here h is logarithmic height, not dyadic valuation.

In the binary full source write A=5^c D2, c=v5(2^a+1). The preceding report, Section 5, proves that if some A f_k=2^a, there is exactly one partially restored compressed node, with base (NOT necessarily its top) Fermat prime p_*=2^j+1, j=2^s>=4. All binary five-charge is in its complete base subtree T_*, c=0, and every ordinary binary row outside T_* has pure dyadic multiplier (w=0). If T_* is retained, the five forest unchanged, and the dyadic exponent reduced to j, this yields an actual UPN n' dividing n, same e. Its dyadic mass is j-Y on T_* and H_out=a-j on removed rows. These are the inherited ordered-zero-prefix facts; see linked proof in Section 6. We now show a=j.

## 2. Extension rigidity — no assumption on number or heights of removed rows

More generally suppose an actual n has a complete binary-side subtree rooted at a Fermat prime p_*=2^j+1, j=2^s>=4, and retaining this subtree and the unchanged five-side forest gives an actual n' with dyadic exponent j and the same e. Suppose all removed binary rows have w=0 and a>=j. We prove a=j and no removed rows. These hypotheses hold for the zero-prefix case above.

### 2.1 Forbidden small leaf exponent

Since p_*+1=2(2^(j-1)+1), ordinary 3 occurs as a child of p_* (and stays in the retained subtree). Its supply multiplicity is exactly one. We have j-1 odd and LTE yields

    v3(p_*+1)=1+v3(j-1)=1.

For completeness v3(2^m+1)=1+v3(m) for m odd is standard LTE, or expand (2^(m/3))^3+1 and use the exact extra factor 3 repeatedly. Thus 3 does not divide j-1. Since j=2^s, s is odd; s>=3 and j>=8. Also j+1 is divisible by 3 and >3, so it is composite. This argument needs no information about which Fermat numbers actually are prime.

### 2.2 Every removed prime is large

Let R_out be the set of ordinary primes removed when passing from n to n'. Dividing their exact unitary abundances gives

    prod_(q in R_out)(1+1/q) = (1+2^(-j))/(1+2^(-a)).       (1)

If a>j it follows for every removed q that 1+1/q<1+2^(-j), so q>2^j. Every removed terminal vertex, other than the special attachment p_*, has no ordinary children, and w=0; thus q=2^h-1 is a Mersenne prime. Its h must be prime (factor a^b-1 if h composite). From q>2^j, h>=j+1. But j+1 is composite, j is even and >=8, and h is odd; consequently

    h>=j+3.                                                 (2)

All such Mersenne exponents are distinct by unique ordinary prime labels.

### 2.3 Ascending path cover, special initial jump

Every removed prime is in the outside forest with the special terminal vertex p_* adjoined (including p_* as an isolated marker if it was already an original root). Only p_* can have an outside parent with a retained child; no other vertex of T_* can have an outside supplier, since its actual supplier is inside T_*.

Partition this augmented forest into ascending paths, starting at its leaves/terminal marker: at each nonleaf select one child, making sure that the parent of p_* selects p_* if it exists; selected edges are disjoint paths covering all vertices. Along any of these paths, every parent r satisfies r>=2q-1. Thus for a path beginning at q_0, q_i-1>=2^i(q_0-1) and sum_i 1/q_i<2/(q_0-1), valid for arbitrary length.

For the path beginning at p_*, do NOT count p_* itself. Its first outside parent r, if present, satisfies r>=4p_*-1:

- If unary then r=2^h p_*-1. Since p_* is 2 mod3, odd h would make r divisible by 3. Since r>p_*>3 and prime, h is even, h>=2.
- If branching then another child is at least 3, giving r>=6p_*-1.

Therefore the sum of reciprocals on the special path outside T_* is at most 2/(4p_*-2)<2^(-j)/2 (or zero if no parent).

All other paths begin at distinct Mersenne primes with odd h>=j+3, by (2). Even allowing every such odd h (not only primes), their sum of reciprocal primes is strictly less than

    sum_(r>=0) 2/(2^(j+3+2r)-2)
    <= (1/3) 2^(-j)/(1-2^(-j-2)).

Since j>=8 implies 2^(-j-2)<=1/16, obtain the simple rational upper bound

    sum_(q in R_out) 1/q < (1/2+16/45) 2^(-j)
                       = (77/90) 2^(-j).                 (3)

Paths here are merely a partition; no assumption of unary forest or bounded number of paths.

### 2.4 All positive increments impossible

If a>=j+3, taking natural logs in (1) and using ln(1+x)>=x-x^2/2 for x>=0, ln(1+y)<=y, gives

    ln prod_(q in R_out)(1+1/q)
      >= (7/8 - 2^(-j-1))2^(-j)
      >= (7/8 - 1/512)2^(-j)
      > (77/90)2^(-j).

But ln(1+1/q)<=1/q, contradiction to (3). So a<=j+2.

Now the dyadic mass of outside rows is a-j (valuation balance, since the five forest and base subtree unchanged). If a>j this is at most 2. No outside Mersenne leaf can exist, since any such leaf has h>=j+3>2. The augmented outside forest has only one terminal marker p_*, hence it is a single unary path or just the marker. The first outside row must have h>=2 by Section 2.3. Thus a-j=1 impossible, and for a-j=2 the only outside vertex is r=4p_*-1=2^(j+2)+3. It must be the sole actual binary root, so r divides 2^a+1=2^(j+2)+1, impossible because r is larger. Hence a=j; H_out=0 and every outside row had h>=1, so none existed. QED.

Corollary for the actual binary prefix system:

    A f_k=2^a for any k  ==>  c=0, a=j=2^s, s odd>=3,
                              binary numerator 2^a+1 is prime,
                              complete binary forest rooted at it.

In particular if a is not a dyadic power, or the full binary numerator is composite, or e is odd (then the five-source owns 3), every ordered prefix is nonzero relative to 2^a. Under the official H2 congruence restrictions, a zero prefix requires s>=33 odd (values 20 and 24 permitted by the explicit filter are even, and all smaller odd s>=3 are excluded). No assumption that Fermat numbers with untested indices are composite.

## 3. Direct effective bound on a, only M2

Use the previous atomic peeling estimate for nonzero prefixes, with the rational-field Matveev constant C=10^12:

    E < [2Z (12 C (2M+1))^(2M+1)]^(4/3),
    Z=2+ln G+ln(12M),

for exponent beta in {2,5}, full expression beta^E+1=A f_m, A=G S D with integer G and smooth S, and beta^E+1<=A<3 beta^E. M>=1. If every prefix is nonzero, or all A f_k divisible by some g coprime to beta, this bound follows. For G<=3 the earlier integer bound is

    B(M)=[(12+2M)(12*10^12*(2M+1))^(2M+1)]^2.

If M2=0, 2^a+1=5^c forces a=2 as previously shown. Otherwise, if all binary prefixes nonzero, apply with beta=2, E=a, G=1 to get a<B(M2).

In the equality case, by Section 2 a=j, and p_*=2^a+1 is itself the binary root. The row p_*+1=2(2^(a-1)+1) includes the ordinary child 3 exactly once. Exclude this child (it has no ordinary descendants) and normalize the other child forest, to get

    2^(a-1)+1=3*5^w prod other children.

The other forest cannot be empty, since 2^(a-1)+1=3*5^w contradicts mod4 (a>=8). Its critical count M'<=M2. Use G=3, beta=2, E=a-1, S=5^w, and A=3*5^w D_other; every A f_k divisible by 3. The size hypothesis on A follows from F_other<2 and E>=2. Thus a-1<B(M')<=B(M2), giving a<=B(M2). This step is inherited from atomic-one-source-peeling, but the new rigidity a=j eliminates the previous giant binary-run and dyadic-prefix bounds through X.

In summary, with M=max(1,M2),

    a <= B(M)                                               (4)

for ALL actual single-five solutions, no H2 residue assumptions needed. Since Y<=a and M5<=Y, the previous E5star bounds e in terms of M too. The logarithm of B(M) is O(M ln(M+1)); for M>=1 ln B(M)<=8M ln(36 C M) (12+2M<=14M, 2M+1<=3M). Thus for a>=2 a necessary condition is

    M >= ln a/[8 ln(36 C ln a)],                             (5)

by separating the trivial M>=ln a case. This is a LOWER bound on complexity for a large exponent, not an unconditional upper on complexity. Formula (4) is single-exponential in M log M and improves previous Astar(M2), which used an additional exponential depending on 3^M2 times B(M2).

## 4. Uniform local atom tail independent of M

Work with any complete ordinary forest in the single-five setting, possibly excluding other subforests; its ordinary labels are distinct. Let A_r be the number of atoms d<=2^r, for integer r>=0. For each negative atom d^-_v, p_base+1=U prod P_child<=U prod D_child=2d^-_v. For a positive atom d^+_v=D_v>=P_v+1>=p_base+1. Thus d<=2^r implies some base critical prime <=2^(r+1)-1; at most two atoms per such prime.

The full ordinary forest can be covered by ascending paths starting at distinct leaves, as in Section 2.3, with q_next>=2q-1. Each path that has a vertex <=2^(r+1)-1 starts at a leaf p=2^h5^w-1<=2^(r+1)-1; hence h<=r+1, w<=r+1. There are at most (r+1)(r+2) such distinct leaves, and each path has at most r+2 vertices below that prime bound, using q_i-1>=2^i(q_0-1)>=2^(i+1). Consequently

    A_r <= 2(r+2)^3.                                       (6)

This intentionally coarse count is uniform even with unbounded M, X and arbitrary unary lengths. The same holds for the protected other-child forest of Section 3.

Group atoms with d>=2^r into dyadic intervals [2^(r+k),2^(r+k+1)), k>=0. Then by (6), with x=r+3,

    sum_(d>=2^r) 1/d <= 2^(1-r) sum_(k>=0)(r+k+3)^3 2^(-k)
             = 2^(-r)(4x^3+12x^2+36x+52)
             <= 16 (r+3)^3 2^(-r).                         (7)

Here the geometric moments are sum 2^-k=2, sum k2^-k=2, sum k^2 2^-k=6, sum k^3 2^-k=26. Since x>=3 the last polynomial comparison holds. This bounds the actual truncation error by the same right-hand side where the next atom denominator is >=2^r (the earlier one-atom Lipschitz estimate applies). This tail is independent of the total atom count, in contrast to the previous bound (2M-k)/d_next.

## 5. Quantitative NECESSARY proliferation of low-denominator atoms

Use normalized expression as in Section 3, G<=3 and all prefixes nonzero. Take C=10^12, L=1+ln(4E+4), V=1+ln G<=3, S_i=sum_(l<=i)ln d_l, z_i=V+S_i. The inherited Matveev inequality is

    |A f_i/beta^E -1| > exp(-CL z_i).

If E ln beta>CL z_i+ln2, we have not stopped, i<2M (full value would contradict). Taking r=floor(log2 d_(i+1)) and (7), the upper estimate for |A f_i/beta^E-1| is beta^-E+48(r+3)^3 2^-r. Thus

    r ln 2 < CL z_i+ln96+3 ln(r+3).

For r>=0, 3 ln(r+3)<=6+(r ln2)/2: use the tangent ln x<=ln12+x/12-1 and ln2>1/2. Hence ln d_(i+1)<(r+1)ln2< 2CL z_i+2 ln96+12+ln2 <3CL z_i, as CL>=10^12,z_i>=1. On each nonstopping step,

    z_(i+1)<=(1+3CL)z_i<=4CL z_i.

Fix 0<delta<1. If k>=1 satisfies

    3CL V (4CL)^(k-1) <= E^delta,                         (8)

then inductively no stop is possible at i=0,...,k-1: z_i<=V(4CL)^i, and CL z_i+ln2<=2CL z_i< E ln beta, using (8), (2/3)E^delta<= (2/3)E< E ln2. Thus at least k atoms exist, and each of the first k has ln d<=E^delta. This is a local necessity, not a condition on all atoms.

For binary a>=2 there are two cases: if no zero prefix use E=a,G=1 on binary forest; in the Fermat case use the protected E=a-1,G=3 on the other-child binary subforest of Section 3. The M2=0 possibility has a=2, and the following lower bound trivially counts zero. Let L_a=1+ln(4a+4). Put

    k_delta(a)=max(0,1+floor( ln[(a-1)^delta/(9 C L_a)] / ln(4 C L_a) )).

When k_delta>=1, (8) holds for the applicable forest, and all these atoms have d<=exp((a-1)^delta). Each comes from a compressed base critical prime <=2d; at most two per vertex. Therefore EVERY actual single-five solution with a>=2 has at least ceil(k_delta(a)/2) distinct binary critical vertices whose base prime is <=2 exp((a-1)^delta). For fixed delta and a tending to infinity this lower bound is asymptotic to delta ln a/(2 ln ln a). This is stronger localization than a total complexity lower bound; it asserts required proliferation well below the source-numerator scale, not an upper bound. If the binary leaf count has a fixed upper bound L0, the total number of binary branching vertices is at most L0 (the forest outdegree identity), so at least max(0,ceil(k_delta(a)/2)-2L0) of these low-label vertices must be unary exceptions with multiplier !=2. This localizes the still-open bounded-leaf escape. Conversely a bound on unary exceptions forces proliferation of low-label leaves or branching vertices. It still does not preclude this proliferation, and the counting upper bound (6) does not contradict it.

## 6. Sources, verification, and limitations

- Previous verified research artifact (paper-level proof and arithmetic regressions; NOT Lean checked): https://github.com/miracleyacchi-lab/open-math-research/blob/64949dd8775e2716a871a212ca0e650a4153af30/Erdos1052/Reports/atomic-one-source-peeling-20261215/PROOF.md (Sections 2,3,5,5a,5b). All inherited facts needed above are stated explicitly. New proof extends Section 5b and replaces its Section 6 bound; the local atom tail and forced local proliferation are additional deductions.
- Official assigned H2, retrieved 2026-12-15: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (the two R1 and two R2 children still listed open at retrieval). This report does not establish any of them or claim an official submission.
- Matveev explicit rational bound: https://doi.org/10.1070/IM2000v064n06ABEH000314 ; Theorem 3 in https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf .
- Graham, Unitary Perfect Numbers with Squarefree Odd Part, https://www.fq.math.ca/Scanned/27-4/graham.pdf (1989). Our path-cover reciprocal estimate is inspired by its bottom-up Mersenne-prime abundance method, but applies to a special extension between actual single-five balances. We do not invoke Graham's squarefree theorem for this repeated-five regime.
- This is a targeted continuation with comparison to local previous reports, not a comprehensive priority or global literature audit. The unconditional binary leaf count and internal nonmodal count remain unresolved. No unconditional bound on a, no new actual UPN, no Lean kernel verification. Finite arithmetic regressions check inequalities, small extension cases and atom-tail estimates independently of the all-size paper argument.

Verification: two deterministic complete executions produced identical output. 13 Fermat-index residue controls, 1,017 reciprocal-gap controls, 40 mass<=2 outside arithmetic configurations, 19,598 synthetic forest count/tail threshold checks across 240 synthetic forests, 41 actual source-forest threshold checks over 3 known balances, and 12,002 polynomial/constant controls. The synthetic labels need not be prime; they are arithmetic regression controls only. No universal conclusion is inferred from the finite checks.
