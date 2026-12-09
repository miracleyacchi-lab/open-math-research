# Scale-12 refinement of the pure binary-packet obstruction

2026-12-09. M/C/O. Assigned H2 remains open. Work under the original exact balance E, with a=b*u, b=2^k>=8 and u odd. All earlier hypotheses remain unchanged. No bound on X, number of primes, branching, or path length is assumed.

For d|u put Q_d=Phi_(2d)(2^b), R=rad(d), m=bd/R, x=2^(-m), and c_d=v5(Q_d)+sum_{p in S_d}v5(p+1) on its complete ordinary forest. Distinct packets have disjoint complete forests. Main new result:

**c_d=0 implies 360|m, 675|d, and omega(d) odd and >=3.**

## 1. Inherited reduction

Use Reports/flat-packet-order-20261209/PROOF.md, paragraphs 1--3, including the earlier paper-level pure-forest cap, Mobius normalization, and complete forest lemma. In the pure case c_d=0, the positive Mobius sign is excluded; hence omega(d) is odd. The negative case yields

1+x-2x^3 < F(S_d) < 1+x+2x^3.

All labels are >2^m and 1 mod 3. Leaves are distinct Mersenne primes 2^(m+t)-1 with positive odd t and m+t prime. Unary heights are odd. The mandatory first leaf is 2^(m+1)-1 and its first parent is the unary multiplier-2 label 2^(m+2)-3. These force m mod 3 in {0,1}, m mod 5 in {0,2,3}, and m>=16, with 4|m. These inputs are inherited, not claimed as new Lean verifications.

## 2. All-size tail bound with cutoff 12

Select one child at each nonleaf, ensuring the mandatory first unary path is retained; partition the forest into ascending paths starting at distinct leaves. Before the first actual branch, a unary prefix has offsets t,z,... strictly increasing by odd increments. Its label at offset z is 2^(m+z)-2^z D_z with D_z=sum_{r<=z in prefix}2^(-r), 0<D_z<1. Thus x*2^(-z)<1/p_z<=x*2^(-z)/(1-x).

Let B=4096 and S12=sum 2^(12-z) over all unary-prefix labels with z<=12. As in the earlier scale-eight proof, S12>=B would imply F>1+x+x^2/4 using the mandatory leaf correction, contrary to F<1+x+2x^3. Thus S12<B.

There are at most six starts t<=12. The contribution of their unary tails beyond 12 is <=6*x/(B*(1-x)). All high odd starts t>=13 contribute at most (4/3)*x/(B*(1-x)) by two geometric sums. If a path starting at leaf s hits its first branch at label P, then P>=2s(2^m+1)-1. Its whole suffix beginning at P contributes sum 1/p<=2/(P-1)<=x/s, by p_next>=2p-1. Distinct leaves give sum 1/s <= (2/3)x/(1-x/2)<x. Hence the sum of ALL branch tails is <x^2, with no restriction on their count or depth.

Writing U=sum_{p in S_d}1/p gives U<=x/(1-x)*(S12+6+4/3)/B+x^2. If S12<=B-8, let c=1/6144, so U<=x*((1-c)/(1-x)+x)<x*(1-c/2) for x<=2^-16. Since F<=1/(1-U), we obtain F<1+x*(1-c/4)<1+x-2x^3. Contradiction. Exact endpoint inequalities (monotonic in x) are checked independently. Necessarily

4089<=S12<=4095.

## 3. Complete finite residue certificate

P={3,5,7,11,13}, M=lcm(P and p-1 for p in P)=60060. For every m mod M with 4|m and the permitted mod 3 and mod 5 residues, enumerate all permissible unary prefixes up through offset 12, including all stops and all odd increments. The start t=1 and step to offset 2 are mandatory; t=3,5,7,9,11 are individually optional, at most one path each. For each start, test primality NECESSARY conditions: m+t not divisible by any member of P, and all labels nonzero modulo P. Actual exponents and labels exceed 13. No assumption that passing residues are primes. All actual possibilities are included, including arbitrary branches after the prefix, independently of all labels outside the cutoff. The modulus controls exponents and all recursive residues by Fermat's theorem.

Primary bitset DP tests the m=0 mod3 class; independent exact intercept/sets DP tests both classes. Both agree on the entire overlapping class:
- m=0 mod3: 3003 residues, 2160 eligible mandatory starts; 720 permit S12>=4089. All 720 satisfy 60|m. Outside those 60-divisible residues maximum S12=4086. Across ALL profiles with S12>=4089 the initial consecutive unit run (count of vertices, not edges) reaches at least z=9. Overall maximum 4095.
- m=1 mod3: 3003 residues, 2160 eligible, maximum 4019, no survivor (also excluded by the prior scale-eight proof).

This is a finite certificate on residues and PREFIXES only. Section 2 covers all possible omitted infinite tails.

Since 60|m, m mod36 lies in {0,12,24}. For the mandatory unit labels p_z=1+2^z(2^m-1), 37 divides p_8 if m=12 mod36, and 37 divides p_2 if m=24 mod36 (2^36=1 mod37). Both labels must actually occur and are >37. Therefore 36|m. Together with 60|m and 8|m, this gives 360|m. As m=b*d/rad(d) with b a power of two, 9|m implies v3(d)>=3; 5|m implies v5(d)>=2. Thus 675|d, and the odd radical rank is >=3.

## 4. Mandatory second leaf, independent of total charge

Let J be the last offset of the initial consecutive unit path of the mandatory leaf in the pure packet, so J>=9. If J>=m, the vertex p_m=2^(2m)-2^m+1 occurs in S_d. If composite, impossible. If prime, it divides 2^(3m)+1. Since 3m/b=3d/R is a proper divisor of d (R contains 3,5 and at least one more prime), p_m belongs to the complete forest of a distinct earlier packet in the same source. This contradicts unique ordinary supply. Hence J<=m-1.

Put A=x*2^(-J). Choose the path partition retaining this chain, with its possible continuation. The main path has abundance between 1/(1-x+A) and 1/(1-x+3A/4). The lower bound is its consecutive prefix. For the upper bound, the next effective multiplier, if present, is at least 8; summing its normalized tail contributions costs at most A/4 in the inverse abundance. All other paths starting at offset t have abundance <=1/(1-2x*2^(-t)).

If any other leaf has offset t<=J, its abundance is >=1/(1-A); multiplying the main lower bound gives F>=1/(1-x+xA-A^2)>=1/(1-x+x^2/4)>1+x+2x^3. Impossible. Thus every other leaf has t>J.

If J odd and J<=m-4, the other leaf weights sum to <=2A/3, yielding F<=1/[(1-x+3A/4)(1-2A/3)]<=1/(1-x+A/12). But A>=16x^2, so this is smaller than 1+x-2x^3. Hence odd J must be m-3 or m-1. If neither a leaf at t=J+2 nor any earlier permissible odd t is present, weights sum to <=A/6; the resulting denominator is >=1-x+7A/12>=1-x+7x^2/6, again a contradiction.

If J even, J<=m-2. In the absence of t=J+1 the weights sum to <=A/3. The denominator is >=1-x+5A/12>=1-x+5x^2/3, a contradiction.

The comparisons follow from (1-x+x^2/4)*(1+x+2x^3)<1 and (1-x+7x^2/6)*(1+x-2x^3)>1 for 0<x<=1/256; the endpoint controls are independent regressions, and the inequalities follow by expansion. Therefore:
- J even: mandatory SECOND leaf 2^(m+J+1)-1, with m+J+1 prime.
- J odd: J in {m-3,m-1}, mandatory SECOND leaf 2^(m+J+2)-1, with m+J+2 prime.

This constrains all remaining hypothetical pure packets, not just bounded-shape examples.

## 5. Consequences for transfer and full-order roots

Let u=3^j*5^l*v, gcd(v,15)=1. Define O(v) as the number of divisors w|v with odd omega(w). Every possible pure d has v3(d)>=3, v5(d)>=2 and odd omega(w) for its remaining part w. Also at most one pure packet can have a given d/rad(d), since its mandatory leaf is determined by m and two such packets would share it. Thus with N=(j-2)_+*(l-1)_+,

X >= tau(u) - N*min(O(v),tau(v/rad(v))).

Here rad(1)=1, O(1)=0. A pure packet entails an odd prime q>=7 dividing d, so 27*25*q divides u. Of its 24 divisors, only the full 27*25*q is even eligible to be pure under the new criterion. All other 23 distinct packet forests have positive charge. Hence a pure packet entails X>=23.

If X<=22, or if 675 does not divide u, or if omega(u) is even or <=2, then the full packet Q_u is positively charged. There exists a true ordinary binary root p of exact half-order a with positive descendant five-charge. Exact order follows by the prior squarefree primitive-order proof; a smaller half-order would make the prime occur in an earlier packet. In particular if X<=22, all packets are charged and tau(u)<=X. No bound on p or its exact order is obtained, so these are not absolute bounds on a.

## Verification and status

Actual Python 3.13.5: check.py (modular bitset) and independent.py (integer intercept/sets), each run twice with identical output, logs retained. The finite certificate, two mod37 exclusions, and charge-count arithmetic pass. These are synthetic residue controls, not H2 witnesses. The proof is paper-level, conditional on the explicitly inherited pure-packet reductions; no new Lean proof, kernel/axiom audit, official checker, assignment change, or submission. Local Lean/Lake unavailable. Both the general bounded-X and unbounded-X cases of original H2 remain unresolved. No worldwide priority claim; targeted comparison, not archive-wide reproof.

Start ledger b841aad3324db6681e8e6f43d69c1362dc4c4d65; latest observed preappend ledger 670d18a5ca9725f2c140c68cad633c08a521c83a. Official parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 and merged reduction PR169273 rechecked. Original H2 unchanged.
