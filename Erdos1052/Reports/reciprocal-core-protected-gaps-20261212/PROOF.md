# Erdős 1052 — reciprocal-core protected gaps for arbitrary primitive packets

2026-12-12 JST. Paper proof, not Lean-verified and not an official node closure. Current ledger blob 056ab20a3ab3b9a01f271825fec79196d0f099eb read; exact R2 source reread successfully at f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Both official children remain unproved in the verified research record. The results below use the broader exact E (both e parities, including sibling 8|e). Targeted overlap review: local-primitive-index-cap-20261205, cyclotomic-active-rank-20261208, reverse-charge-coefficient-20261206, antichain-quotient-projection-20261208, and the previous locally retained marked-width-20261212/PROOF.md. The latter's odd-quotient support marker is generalized here using reciprocity of the lower cyclotomic core. The active-path norm and marked ideal count are inherited techniques, rederived below. No exhaustive global novelty or archive-reproof claim.

## 1. Exact setup

(E) (2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p, where a,e>0 and P is a finite set of distinct ordinary odd primes outside 5. Ordinary prime valuation one gives each ordinary p exactly one supplying numerator and multiplicity one; its ordinary children q|p+1 strictly decrease. Thus each source factor with its ordinary descendants is a complete forest, and disjoint source factors have disjoint forests. Every ordinary abundance product F=sum-product prod(1+1/p) is <2.

For beta=2 or 5, write the exponent N=b*u with b a power of 2 and u odd. For odd d>1 dividing u, Q=Phi_{2d}(beta^b) is a primitive packet; put m=b*d, R=rad(d), q=max prime factor(d), R0=R/q, l=m/R, M=q*l, f(Z)=Phi_{2R0}(Z), r=deg(f)=phi(R0), s_f=|supp(f)| and A_f=||f||_1. The exact cyclotomic identities give

 Q=Phi_{2R}(beta^l)=f(beta^M)/f(beta^l),
 D=b*phi(d)=r(M-l).

They follow either by the root-order definition or Möbius inversion of the odd divisor factorization. In particular f is reciprocal and monic, f(0)=1; f(1)=1 when R0>1, by the identity Phi_{2R0}(1)=2^(sum_{t|R0}mu(t))=1. If R0=1, f=Z+1. The degree r is even for R0>1. For all beta odd and d>1 the packet Q is odd (constant v2 of the factors beta^(b*t)+1 for t odd cancels in Möbius inversion), coprime to beta and >1. In the single-five case all its roots are ordinary. For beta=2, b>=4, 5 does not divide the binary source, hence all roots are again ordinary.

## 2. A protected-gap lemma (algebraic)

Let beta>=2, p a prime not dividing beta, M=q*l for integers q>=3, l>=1 with beta^M=1 mod p. Let f be as above, with f(1) nonzero mod p or f=Z+1. Let an arbitrary polynomial P in Z[Z] satisfy P(beta) f(beta^l)=f(beta^M) and P mod p constant. Put
 G=P(Z) f(Z^l)-f(Z^M).
Then G(beta)=0. For integer s with r*l<=s<r*M the prefix sum through exponent s, evaluated at beta, is congruent mod p to the tail of the large polynomial. Indeed all nonconstant coefficients of P are zero mod p, the smaller f is fully included mod p, and the full equation holds at beta. Thus this prefix is nonzero whenever
 t_k=sum_{j>k} [Z^j]f !=0 mod p, k=floor(s/M).
By reciprocity t_k+t_{r-1-k}=f(1). Hence at least half the r values k=0,...,r-1 have nonzero tail; for f=Z+1 its single tail is 1. Before truncation to s>=r*l, at least r*M/2 integer positions are protected, and deleting the initial segment loses at most r*l positions. Since q>=3, at least r*(M-2*l)/2>=D/4 positions are protected. For f=Z+1 all D positions in [l,M) are protected.
For each protected s, let u be the last nonzero exponent of G at most s, v the next one. Both exist since the prefix is nonzero and G(beta)=0. The prefix value is divisible by beta^v and has absolute value <=||G||_1 beta^u, so v-u<=log_beta||G||_1. Each gap covers at most v-u protected integer positions. Since |supp(G)|<=s_f(|supp(P)|+1) and ||G||_1<=A_f(||P||_1+1), we obtain

 D/4 <= s_f (|supp(P)|+1) log_beta(A_f(||P||_1+1)).       (G)

There is no assumption that ALL prefixes are nonzero; only the explicitly counted protected ones are used. No bounds on coefficients or degree are assumed before applying (G).

## 3. Marked forest norm and support

Mark any vertices with positive own-base valuation; for beta=5 write own=w=v5(p+1), cross=h=v2(p+1), for beta=2 own=h, cross=w. Define P_v recursively from the actual equation p_v+1=2^h 5^w prod child p by replacing the marked own power beta^k with Z^k. Let P=prod_root P_v. Then P(beta)=Q. Let R_T=number of marks, B=their antichain width, U=sum unmarked own valuations, I=number of ideals in the marked ancestor order. The support of P is contained in the sums of marked own valuations over such ideals (expand recursively, choosing either -1 or the product term). By choosing one continuing child in each nonleaf, preferring one with a marked descendant, there are exactly B paths containing marks; B equals number of deepest marks. Hence I<=prod_i(1+r_i)<=(1+R_T/B)^B for B>0 (r_i marked count per path), and I=1 when B=0.

Collapse all subtrees containing no marks to their positive actual root labels. Each collapsed root is <= the product of smooth multipliers within that subtree, by exact cancellation. Remaining active vertices have positive integer monomial coefficient A_v, including collapsed child labels. Define majorant M_v=A_v prod_active_child M_u+1; then ||P_v||<=M_v. At each active vertex the correction factor is M_v/(M_v-1). Active forest has B leaves (the deepest marks); partition it into B ascending paths. For beta=5, A_v>=2, so along a path starting from virtual 1 the successive majorants are >=2^(j+1)-1 at position j>=1. Product of corrections is <=prod_{j=1}^t (2^(j+1)-1)/(2(2^j-1))<2. For beta=2, A_v>=1, so majorants>=j+1, corrections along a path <=prod_{j=1}^t (j+1)/j=t+1. Multiplying all A_v and collapsed root factors gives
 ||P||_1<=2^(c+B)5^U for beta=5, c=sum h;
 ||P||_1<=2^U 5^W (N_f+1)^B for beta=2, W=sum w, N_f=number of ordinary forest vertices.
When there are no marks P is constant, and the same inequalities follow directly by cancellation. Both bounds allow arbitrary unmarked branching and depth.

## 4. Odd-source theorem, including all composite radicals

For beta=5, all row multipliers are even, hence P mod 2=1. Apply (G) with p=2. Using the forest norm (or the weaker 4^c5^U bound, since B<=c), we get
 D <= 4*s_f*(I+1)*(c+U+1+log_5 A_f).
Since s_f<=r+1, r>=1 and q>=3, this implies
 **M <= 24 I (c+U+1+log_5 A_f).**                       (1)
A sharper unrounded form uses (c+B)log_5 2 instead of c and retains D/s_f. The old prime-power quotient result is recovered at R0=1; novelty here is the arbitrary composite radical and the protected positive fraction of its degree, without treating a whole quotient as one packet.

For s=omega(d)>=1 we have M=m*q/R>=m^(1/s). The elementary norm bound log_5 A_f<=2^(s-1) log_5(2(R0+1)) follows by expanding the signed binomial expression f=prod_{t|R0}(1+Z^t)^mu(R0/t) to degree r: each numerator has norm 2, each truncated inverse has norm<=r+1; r<=R0. For R0=1 norm 2 is immediate. Mark w>=T, so U<=(T-1)c and R_T<=c. Thus
 m^(1/s)<=24(1+c)^B [Tc+1+2^(s-1)log_5(2(m+1))].     (2)
If s<=s0, B<=B0, T=1, first (2) excludes c+1<=1+2^(s0-1)log_5(2(m+1)) for all sufficiently large m, since any fixed power of log m is o(m^(1/s0)). Otherwise absorb that logarithmic term into c+1, giving c+1>= (m^(1/s0)/48)^(1/(B0+1)) up to the indicated threshold. Thus c >>_{s0,B0} m^(1/[s0(B0+1)]). If R0 is fixed the M scale is a constant multiple of m, improving exponent to 1/(B0+1), with core-dependent constant. With T>=1 and R_T used instead of c in I, for c<=C m^theta and T=ceil(m^delta), theta+delta>0 and theta+delta<1/s0, at bounded B<=B0>=1, (1) implies R_T=Omega(m^((1/s0-theta-delta)/B0)). At most B0 of these are leaves, so all others count as actual internal exceptions in R2.H2. If theta+delta=0 then the bounded-c regime is already excluded by the preceding consequence. No uniform bound on c or B is proved.

Same odd-base theorem for any UPN repeated odd beta: assign direct foreign factors of Q to odd C0; rows p+1=M_v beta^w prod child with M_v even on the other repeated bases and 2. Put C=C0 prod M_v, and P=C0 prod P_root. Then P mod2=1, ||P||<=C*2^B beta^U by the same active-path proof. Formula (G) gives M<=24 I (log_beta C+B log_beta 2+U+1+log_beta A_f). The repeated factors themselves are not ordinary vertices and no uniqueness of their supplies is assumed.

## 5. Simultaneous allocation across packets (connection to binary transfer)

Let X=v5(2^a+1)+sum_(D2) w, C5=1+sum_(D5) h. Exact cancellation gives 1<2^C5/5^X<2, hence X log2 5<C5<X log2 5+1. Select J>=1 distinct nonbase five packets with effective scales M_i>=M_* and put A=1+max_i log_5 A_f,i, Z=M_*/(24A)>1. Mark all positive w in each. Formula (1) implies c_i+1>=(Z)^(1/(B_i+1)). If the union of their actual leaf counts is L_*, then sum B_i<=L_*. Since x -> Z^(1/(1+x)) is convex decreasing on x>=0, Jensen yields
 X log2 5+1+J > C5+J >= J Z^(J/(L_*+J)).               (3)
For e=b*u, choose q=P^+(u), q^j||u, and take the J=tau(u/q^j) packets with indices q^j*d0, d0|u/q^j. Then M_i>=b*q^j (other repeated index factors only increase M_i), and all other five packets including the base contain at least one ordinary root and hence one leaf. If global actual leaves <=L0, then L_*<=L0-tau(u)+J, so (3) holds with exponent J/(L0-tau(u)+2J) and M_*=b*q^j. This is a simultaneous constraint on disjoint primitive packet charges and the binary transfer X, not necessarily stronger than earlier full-quotient estimates for X alone. Its advantage is that it retains individual packet restrictions even when the total transfer is large.

## 6. Binary analogue under an explicit shielding condition

Let beta=2, b>=4, d>1. Mark only vertices with a positive five-charge vertex (w>0) on their root-to-vertex path, including the vertex itself. Then P mod5 is constant: at a positive five-charge vertex P_v=-1 mod5; above the first such vertex all marks lie below these constant reductions, so induction gives constant polynomials mod5 all the way to the roots. There is no claim that every vertex satisfies the shielding condition. Since M is a multiple of 4, 2^M=1 mod5; f(1)=1 or2 is nonzero mod5. Therefore (G) applies with p=5. The binary forest norm gives
 **M <=24 I [U+W log2 5+B log2(N_f+1)+1+log2 A_f].**   (4)
This is an all-composite-radical local binary analogue, not an assumption that arbitrary marks are shielded. In the bounded-X, bounded-radical-rank regime, if B and the number of marked vertices are bounded and the unmarked dyadic charge is o(m^(1/s0)), (4) excludes m->infinity: W<=X, N_f<=sum h<=m+2 by cancellation, and log A_f=O_s0(log m). The old pure high ancestors above the first five-charged vertex can carry a large unmarked U; this obstruction remains, so fixed-e unbounded-a is not excluded in general. No extension claimed to b=1,2 by this argument. Prior reverse-charge-coefficient work protected gaps for full/odd quotient sources; here the modulus-5 proof uses an explicit marked-subtree shielding condition and the reciprocal cyclotomic core, rather than assuming all gap prefixes are nonzero.

## 7. Verification and limits

The deterministic check.py uses exact integers and SymPy 1.14 for cyclotomic polynomial/factorization inputs. The independent divisor-product construction checks the quotient identity; prefix evaluation tests the predicted protected positions and gap divisibility, forest ideal enumeration and exact norms verify the active-path majorant and shielding on small synthetic and actual locally admissible complete forests. No inference of a universal statement by testing and no new H2 witness. The code ran twice with byte-identical output (check.log). Lean/lake absent. No official checker or submission. Exact official R2 statement re-read, earlier merged reduction only; full current PR/lease/notes/tree status not audited. Public https://www.erdosproblems.com/1052 and Formal Conjectures still open. Classical sources Subbarao–Warren DOI 10.4153/CMB-1966-018-4, Graham 1989 https://www.fq.math.ca/Scanned/27-5/graham.pdf. Neither a universal leaf bound, a uniform internal exception bound, nor full Erdős 1052 proved.
