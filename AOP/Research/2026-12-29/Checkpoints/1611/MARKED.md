# Actual nonperfect four-factor single-axis marked rank: q=2,3,4, gcd-coprime exact all radial populations

2027-01-02 JST. New general actual marked theorem extending perfect two-level proof SHA60105dabc0d7c901e70260479d57fe7768814c8e0ecdd188b4cbe44db495e1f2. Consumes only independently accepted exact ordinary+first-axis-radial local ranks CP0883 (q2), CP0899 (q3), CP0848 (q4, SHAa9ef67852ed56ae7cec30fbfcdf0782bfda074f8052f22136935bcadf4c33fc5). These require q<=ordinary own count<=min(A,B) and ANY nonnegative radial auxiliary count. Independent audit required. No finite tensor samples or old H3/PAPER. This is a true marked local sufficient gate useful in mixed global split; not unrestricted AOP.

## 1. Exact actual marked target

Actual physical format (q,d,A,B), q=2,3,4, q<=A<=B. t ordinary pure marks, u additional q-axis auxiliary full arms (each an actual pure label of d,A,B). No other auxiliary types. Set

    D=q+A+B−3, z=t/d,
    L=q, U=min(A,floor((qAB−t)/D)),
    g=gcd(D,q), m=q/g,
    R0=q dAB−(D+d)t, R=R0−q u.

Assume the exact interval margins

    L+m−1 <= z <= U−m+1.                 (I)

Then with g=1, every u>=0 has exact actual marked rank

    min(qdAB, (D+d)t+q u).

For g>1, sufficient inequalities for that same expected rank are

    R>=lambda_lower  OR  R<=−lambda_upper,
    r0=(-t) mod g, p0=t mod g,
    lambda_lower=d r0 + ((R0−d r0) mod q),
    lambda_upper=d p0 + ((−R0−d p0) mod q),          (II)

where residues nonnegative. If (II) fails this proof does NOT assert actual defect. These losses are exact best same-sign rounding thresholds in the specific physical singleton-slot construction with allowed ordinary populations [L,U] under (I). 

## 2. True physical slot rank for arbitrary chosen populations

Split actual d-dimensional factor into d coordinate lines; choose t_i ordinary owner marks, u_i q-axis radial marks supported wholly in line i, with sums t,u. Select q<=t_i<=A, u_i>=0. Then local i-th actual subslot (q,A,B) has t_i genuine full ordinary marks, u_i genuine q-axis auxiliary arms, and t−t_i actual pure products (from other d slots' ordinary d-direction variations), each using that SAME ordinary mark's q,A,B factors. No other d-slot auxiliaries enter it. CP0883/0899/0848 applies to actual own t_i full marks + u_i q-radials, giving expected rank (min ambient, raw). All t−t_i external pure marks are independent variable groups from those own and aux marks and actual pure products span entire local tensor. Hence adding them increases rank to min(ambient, former rank+t−t_i), so exact local rank

    min(qAB,t_i(q+A+B−2)+q u_i+t−t_i)
       = min(qAB,D t_i+t+q u_i).

This is nonempty rank-open for each slot on SAME irreducible d-supported global label chart: own ordinary q,A,B variables and other ordinary pure products arbitrary independently across original labels, supported q-axis aux A,B variables arbitrary. Finite intersection across d slots gives the actual direct sum of those exact local ranks on ONE common marked configuration. True ordinary d-arm decomposes into these slot radials without arbitrary independent duplication of core labels. All q-axis marked auxiliaries fixed in their own d-line contribute only there. Global actual rank is at least this direct slot sum; raw/ambient upper universal. Thus any population allocation for which all slot rooms have same desired sign realizes expected total rank.

## 3. Exact residue-controlled integer allocation

Define slot pre-aux room r_i=qAB−t−D t_i. For every t_i in [L,U], r_i>=0. Their sum is R0 always (because sum t_i=t). The possible remainders r_i mod q are exactly all residues r0, r0+g,...,r0+(m−1)g, each obtained by a unique residue class of t_i modulo m. Similarly the upward padding p_i=(-r_i) mod q ranges p0,p0+g,...,p0+(m−1)g. Negative/signed input uses nonnegative remainders as stipulated.

Lower design: choose one remainder equal to r0+ell, ell=(R0−d r0) mod q, and the other d−1 remainders equal r0. Since R0≡−dt mod g (D divisible by g, q divisible by g), ell is a multiple of g, 0<=ell<=q−g. The chosen remainders are all possible and their sum equals lambda_lower, congruent R0 mod q. For each slot prescribe the unique residue t_i mod m solving D t_i≡−t−rem_i mod q. The sum of these prescribed residue classes equals t mod m: summing D t_i ≡−dt−sum rem_i ≡−dt−R0 ≡ D t (mod q), divide by g and use gcd(D/g,m)=1. 

Upper design analogously choose one padding p0+ell', ell'=(-R0−d p0) mod q, others p0. It is a multiple of g in [0,q−g], since -R0≡dt mod g. Choose unique residue t_i mod m from D t_i≡−t+padding_i (mod q). Sum classes t mod m by sum paddings≡−R0, same argument.

For ANY of these prescribed residue lists, condition (I) guarantees exact t_i assignment summing t. Each residue class has smallest representative in [L,L+m−1] <=z and largest in [U−m+1,U] >=z. Sum minima <=t<=sum maxima, same mod m, so distribute m-sized increments within integer caps. This preserves the exact room remainder/padding conditions and all CP local population lower/upper bounds; r_i>=0 throughout. No assumption t_i real average integer.

Lower same-sign capacity: for fixed t_i, may choose 0<=u_i<=floor(r_i/q), giving all raw slot room nonnegative. The total capacity is (R0−sum remainders)/q. Every possible sum of remainders is at least d r0 and congruent R0 mod q, hence at least lambda_lower, and above explicit residue choice realizes it exactly. Thus if R>=lambda_lower ⇔ u<=(R0−lambda_lower)/q, choose these u_i to sum u. Actual slot rank sum equals global raw independent dimension. No cap violation, since individual r_i>=0.

Upper same-sign: choose u_i>=ceil(r_i/q)>=0, making all raw slot rooms nonpositive. Minimum total is (R0+sum paddings)/q, minimized exactly by lambda_upper because each p_i>=p0 and their sum congruent −R0. If R<=−lambda_upper, add any surplus u_i beyond these minima, all actual slots full. This realizes ambient rank.

If g=1, r0=p0=0, lambda_lower=R0 mod q, lambda_upper=(-R0) mod q. Because R≡R0 mod q, any R>=0 automatically R>=lambda_lower; any R<=0 automatically R<=−lambda_upper. Thus all integer auxiliary counts u work with actual same-sign local allocation chosen for that u; separate lower/upper witnesses suffice for rank theorem, no common u required. At R=0 both losses vanish. 

## 4. Physical permutations and usefulness

For q2 or q4, D=q+A+B−3 odd iff A+B even. Among three physical core dimensions one can choose two with equal parity, leaving third as d; if their actual min>=q and population margin (I) holds in this orientation, true exact all-u result. For q3, D=A+B, choose pair sum not divisible3 if possible. All three pair sums divisible3 iff all three dimensions divisible3; otherwise some gcd-coprime pair exists (still must check actual q<=A and (I)). This is an actual geometric oracle, not generic arbitrary matrix rank. For larger q the same arithmetic and physical allocation proof would hold conditional on a truthful exact local (q,A,B) marked rank at all used populations; this source only consumes audited q2/3/4. 

In particular for an ordinary outer q-slab in actual four factors, t is its own ordinary marks, u is exactly the outside original ordinary count r−t. The present local theorem supplies actual expected local rank for this marked input under exact (I),(II), independent of sign and not merely at perfect endpoints. As always, to reach a global ordinary critical rank with many q-slabs one still needs exact compatible total population allocation or genuine mixed-slab transfer. No claim arbitrary outer signs repaired by local formula alone.
