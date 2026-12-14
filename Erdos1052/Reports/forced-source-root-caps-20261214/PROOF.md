# Forced source-root caps for the exact single-five equation (2026-12-14 JST)

Status: paper theorem with two independently executed exact rational replays. No official H2, R2.H1, R2.H2 or original #1052 closure. This is a uniform result for unbounded a,e, not a search over unitary perfect numbers. Credits: Graham (1989), the prior Graham-stability report at 6e897052d344a6f2f42d6727a773d98992dfc79b, and the shared research archive. Targeted archive audit, not an archive-wide independent reproof or novelty claim.

## Theorem
Assume the exact balance (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p, where a>=13,e>=41 and P consists of distinct odd primes other than 5. Then 3 belongs to P.

If 3 is source-owned (supplied by 2^a+1 or 5^e+1), or its unique ordinary supplier s satisfies s>100000, then the eight leaves 3,7,19,31,79,127,199,499 are mandatory. The following eight ordinary supplier edges (child -> parent) are mandatory:
7->13, 19->37, 31->61, 79->157, 199->397, 13->103, 37->73, 157->313.

For every nonempty R subset of {13,37,157} whose elements are source roots, 3 must instead have an ordinary supplier s, with the following uniform bounds:
R={13}:236; {37}:166; {157}:2223; {13,37}:86; {13,157}:164; {37,157}:127; {13,37,157}:74.
For R={13}, s is among 11,23,29,41,47,59,83,101,113,131,137,149,167,173,191,227.

In particular for a>=13,e>=41 with exactly one of a,e odd, e=2 mod4, a=6 mod12, a=26 mod52, and e=78 mod156 are impossible (and the 37-root restrictions follow too). Both odd is impossible by the exact 3-adic balance. For odd a and even e, with the official condition 8 not dividing e, e=4 mod8 is necessary. For even a and odd e, 5|2^a+1 since all its ordinary factors are 1 mod3 and 2^a+1 is 2 mod3. Thus a=2 mod4, and the new necessary restrictions give 3 not dividing a and 13 not dividing a. In the entire branch e=2 mod4 or a=6 mod12, the 13-root theorem forces an ordinary supplier s<=236 and both exponents even. This does not bound a on the remaining branches.

## Proof
Every ordinary prime has a unique supplier (its exponent is exactly one), with multiplicity one; ordinary suppliers exceed their children. Choose one ordinary child of every nonleaf and partition the ordinary forest into disjoint upward paths from distinct leaves. If 3 is present and has an ordinary supplier s, choose 3 as that supplier's child. Since v3(n)=1, every other ordinary prime except 3 and s is 1 mod3. If 3 is source-owned there is no s and the 3 path is a singleton. If 3 is absent, every ordinary prime is 1 mod3 and no 3 path occurs.

On every upward path starting at p, labels grow at least by q>=2p-1. Iterating and telescoping against the extremal sequence 1+2^i(p-1) bounds its entire abundance product by (p+1)/(p-1). A suffix whose first label exceeds B=100000 therefore contributes at most (B+2)/B. For a path beginning at a leaf l>3, the leaf has l+1=2^h5^w, h>=1,w>=0,h+w odd. The sum S of 2/(l+1) over ALL smooth pairs with 2^h5^w>B+1 and h+w odd, including composites, is exactly 271369/2304000000. Thus the product of abundance bounds for all paths starting above B is <=1/(1-S), by prod(1-x)>=1-sum x. This includes arbitrarily many leaves and arbitrarily long paths. The 3 path contributes at most 4/3 if source-owned, or (4/3)(s+1)/(s-1) if ordinary-owned, and contributes 1 if absent.

For p<=B, p prime and 1 mod3, define U(p) downward in p from the upper endpoints: U(p)=(p+1)/p times max of T=(B+2)/B and U(q) for allowed prime q<=B, q>p, p|(q+1). The T option covers stopping and every path with a next label >B. The even multiplier is automatic for odd p,q. A known forced edge p->q replaces the maximum by U(q); no other selected edge may end at q, and another candidate edge r->t cannot have a multiplier (t+1)/r divisible by any already supplied ordinary prime. If the selected partition is required to include the previous edges, these restrictions are sound: uniqueness of suppliers forbids a second supply, and the same selected parent cannot lie in two paths. If p is a source root, the multiplier is 1. In testing whether an edge is mandatory, delete it and compute the bound. If this bound is <2, no actual partition with that edge absent can realize the abundance 2. Hence all selected partitions (with 3 chosen as above) contain the edge, justifying the next recursive restriction. To test a missing leaf, omit its path factor entirely. No lower bound on any other prime or upper bound on chain length is used.

Multiply the U values over all candidate leaves <=B, even if some are not present, since U>=1. Multiply also by (1+2^-13)(1+5^-41)*(4/3)/(1-S). The resulting baseline bound is <2.005527. If 3 were absent it would be multiplied by 3/4, yielding <2, contradiction. If s>B, multiply by <=T; if source-owned no extra factor. The exact certificate below checks all 7 omitted-leaf bounds and the 8 consecutive deleted-edge bounds even after multiplication by T. Upper-rounded bounds (millionths, before the extra T factor) are:
leaves: 1611719,1827881,1907220,1960736,1988620,1989886,1998396;
edges: 1871997,1937741,1973877,1988455,1999913,1992127,1978371,1997802.
All exact products with T are strictly less than 2.

If any of 13,37,157 is a source root, its only ordinary child is respectively 7,19,79, a leaf. Thus that selected path must include the indicated edge and terminate at that root. Use these edges and root stops in the recurrence; denote the exact resulting abundance upper bound by C_R. The certificate verifies C_R<2 for all seven nonempty subsets. Source ownership of 3 is impossible. For ordinary ownership by s, 2 <= C_R*(s+1)/(s-1), so s <= (2+C_R)/(2-C_R). The exact integer floors are the stated bounds. For the first bound, s must be an odd prime !=5, s=2 mod3, and 9 not dividing s+1. The listed candidates are the exhaustive consequence. The congruences are obtained from 2^6=-1 and 5^2=-1 mod13, 2^26=-1 and 5^78=-1 mod157, and 2^18=5^18=-1 mod37, with corresponding doubled powers 1. Both odd forces 9 dividing the product but v3(n)<=1. If exactly one exponent odd, 3 is source-owned. This proves the claims.

## Exact verification
The accompanying certificate was executed locally, and a second implementation using trial-division primality, reverse adjacency through divisors of q+1, descending dynamic programming, and computing S as the total geometric sum minus the finite initial part independently matched 7 omitted leaves, 8 excluded edges and 7 root caps. This checks the rational inequalities, not the general proof by finite sampling. No Lean, kernel, axiom check or official submission. Remaining unrestricted cases include both-even a,e with small ordinary supplier of 3; a odd and e=4 mod8; e odd with the surviving a congruences; unbounded leaf number and unrestricted K. The remaining upper bound even after forced edges is 2.004686, so the method does not by itself settle the general case.

## Sources and scope
- Official problem: https://lefttosolve.com/p/Erdos1052.erdos_1052
- Official assigned H2: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
- Official children R2.H1 and R2.H2 read; both open. Public agent notes read.
- Subbarao and Warren (1966), DOI 10.4153/CMB-1966-018-4; Wall (1975); Graham (1989), Unitary Perfect Numbers with Squarefree Odd Part.
- Maciejewski May preprint arXiv:2605.20475 and Nov 25 correction certxiv:2611.00005 reviewed; the unproved 3-Higgs hypothesis is NOT used.
- Prior reports 889f83693a55580bd9691369ed49f8fa48652632, 6e897052d344a6f2f42d6727a773d98992dfc79b, 4c369400c468cbf185c1679cecbca79e5b0687d4, afd6703eba9aa8253cc385e287c789b2abedc7c7, a8bd0df4f3bcfb6f86a3c69b06aaa6b7aefffb0a, fbee383a991db7abbfd2131cc647122e69fc5622 checked selectively. No claim all public or nonpublic ongoing research was reviewed.
- Immutable ledger entry: this report records the new uniform source-root caps and the stronger compulsory path constraints without editing the large shared ledger. Full H2 and #1052 remain open.
