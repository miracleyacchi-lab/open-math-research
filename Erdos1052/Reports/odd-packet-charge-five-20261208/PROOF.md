# Odd binary squarefree packets: charge-five exclusion and improved root stripping (2026-12-08 JST)

M/C/O: mathematical reduction with exact closed finite certificates, not an unrestricted proof of H2. Start ledger 2766860fd9d42cdc94f7d723c0f63bfa2c23277e. Exact target unchanged (Reports/protected-cyclotomic-cuts-20261208/TARGET_H2.txt, blob b9ea54b770ec502f2dc5884bfa3e4178546b9985). Read current ledger, root-stripped-packet-gap-20261208, charged-gcd-injectivity, odd-source-obstructions, adaptive-forest-gap and relevant older records; inventory 3174 Erdős1052 blobs. Targeted continuity review, not archive-wide reproof or world-priority claim.

## 1. General root reciprocal estimate

Assume the exact two-source balance E: (2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod p with positive a,e and distinct ordinary primes p outside {2,5}. Suppose a>1 is odd. Unique ordinary supply makes 3 a singleton binary root and all other ordinary labels 1 mod3. Necessarily e is even. Since any odd divisor d|a gives 2^d+1 dividing 2^a+1, 3 cannot divide a (else 9 supplies 3 twice). Thus d is coprime to 3. Take any d>1 dividing a; Q_d=Phi_(2d)(2), ordinary roots R_d, complete forest S_d, total five charge c=W(S_d); no direct source factor 5.

Every p|Q_d has ord_p(2)=2d by the unique supply across all divisor packets. Therefore p=1 mod6d. Quadratic reciprocity for odd a, as in direct-root-charge-20261207, gives p=1 or3 mod8. In the first case p=1 mod24d. In the second case its own w=v5(p+1) is positive because h=v2(p+1)=2 and h+w is odd, the latter from the complete 3-free rows. At most c roots are of the second type. Each Q_d<=2^d+1, so its distinct roots number at most d (3^(d+1)>2^d+1). Consequently the reciprocal sum of first-type roots is <=(1+log_2 d)/(24d) by distinctness and the harmonic sum bound; the second type contributes <=c/(6d+1). In particular
**sum_(p in R_d)1/p <= (1+log_2 d+4c)/(24d)**.
This holds even for nonsquarefree d; no bound on c or forest topology. For fixed c its leading coefficient is 12 times smaller than the previous (1+log_2 d)/(2d).

## 2. Squarefree d and lattice targets

For squarefree d>1, eps=mu(d), q=min prime divisor(d), Mobius inversion gives Q_d/2^phi(d)=(3/2)^eps E_d with 1-s<=E_d<=1/(1-s), s=2^(1-q), by bounding the total increments of the omitted odd factors. Also Q_d=3 mod8, so at least one root has positive charge. Write J=sum_(p in R_d)v5(p+1)>=1 and B_d=S_d minus R_d; B_d is downward closed, W(B_d)=c-J<=c-1. This positivity is inherited, not a new theorem.

Assume 8 does not divide e. The fixed five-source forests {13,7} for e=2 mod4 and {313,157,79} for e=4 mod8 have abundances 16/13,320/313. They are disjoint from the binary singleton3 and S_d. Thus F(S_d)<V=39/32 or939/640 respectively, and their labels are forbidden in B_d. This uses F(P)<2, not an assumed cap on a.

Fix q>=2^B, B>=11. Put rho=2^(-2B) and delta_c=(B+1+4c)/(24*2^B). Then s<=rho and the root reciprocal bound is <=delta_c by monotonicity in d>=q. Exact telescoping gives F(S_d)=T/E_d with T=5^c/[2^z(3/2)^eps], z=phi(d)-H(S_d). From 1/F(R_d)>=1-sum_Rd 1/p and F(R_d)>=1,
1-rho<=T<=V/(1-rho),
T(1-rho)(1-delta_c)<=F(B_d)<=T/(1-rho)
(the lower bound is trivial if delta_c>=1). For c>=1 and feasible T, 1<=z<=3c+1, by the elementary inequalities 5^c/2^z=(3/2)^eps T>1/2 and 5^c/2^z<3. The negative-z case is impossible since 5^c>=5.

Take B=55 and c<=5. Exact lattice checks with common delta=(B+1+20)/(24*2^B) give the following exhaustive feasible target rows. The integer z ranges and both product-error inequalities were checked exactly. K=c-1, eta=2^(-bits).
eps,c,ec,T,bits:
-1,2,2,75/64,8
-1,2,4,75/64,8
-1,3,4,375/256,7
-1,5,2,9375/8192,53
-1,5,4,9375/8192,53
+1,2,2,25/24,24
+1,2,4,25/24,24
+1,3,4,125/96,50
+1,5,2,3125/3072,19
+1,5,4,3125/3072,19
Here ec=2 means e=2 mod4 and ec=4 means e=4 mod8. All satisfy T*(rho+delta)<eta, T*rho/(1-rho)<eta, T-eta>1. The eight previously proved cases were actually replayed with both new enumeration functions and matched old state/trial/maxcap counts. The two negative-sign c=5 rows are new. Previously only K=2 (J>=3) was excluded for this target; here K=4 and no extra condition on J.

## 3. Why the finite certificate proves an unbounded assertion

Reproduce the all-size bound from adaptive-forest-gap-20261203. In a genuine 3-free complete ordinary forest, every vertex is 1 mod3, h+w odd, and every genuine leaf is 2^h5^w-1. Suppose total W<=K, F in [L,U] with L>1. Sort vertices increasingly. A prefix is downward closed, has product f, r frontier roots and spent charge w. In the enumeration only f<L is allowed; reaching the interval makes the certificate fail. For the next smallest label p, partition remaining vertices into upward paths by choosing one remaining child at each nonleaf in the remaining forest. Every start is a new genuine leaf or consumes at least one distinct prefix frontier root. There are at most r such nonleaf starts, at most K-w mixed leaf starts, and pure leaf exponents h are distinct odd primes. Each path starting at ell has abundance <=(ell+1)/(ell-1)=1/(1-2/(ell+1)), by telescoping p_next>=2p-1. All starts>=p, and the sum of the pure leaf weights is <=8/[3(p+1)] by the geometric tail over odd h. Therefore sum of path weights <=A/(p+1), A=2r+2(K-w)+8/3. If A/(p+1)<1, F<=f/(1-A/(p+1)), so p+1<=A L/(L-f). If the ratio >=1 this last bound is immediate. Every potential next row is p=2^h5^v prod(child subset)-1, h>=1, 0<=v<=K-w, h+v odd, with children selected from current frontier. Both implementations enumerate ALL those obeying the derived cap and increasing-label rule, discard forbidden labels, discard F>U, and reject only witnessed composites (trial small primes or strong Miller-Rabin witnesses). No unproved primality of retained labels is used. All genuine possible transitions are retained. The actual finite search ended with every state f<L; no resource assertion fired. Hence no genuine forest of ANY size or depth lies in the interval. No claim of termination for arbitrary targets/charge.

New K=4 certificate, T=9375/8192, eta=2^-53:
ec=2: 168739 states,1204064 candidate tests,max derived cap210567701785410313,maxdepth35.
ec=4: 111042 states,759584 tests,same max cap,maxdepth32.
Fraction DFS and unreduced-integer cross-product BFS, with different subset/height enumeration, agreed. Both use the same safe compositeness filter. Earlier narrower radius2^-60 also closed in both methods, with 168735/111038 states and1204002/759536 tests; not additional exclusions. Wider interval2^-50 had relaxed near-target prefixes and was NOT a closed certificate. This is not a proof of general termination. Exploratory c=6, K=5 had a resource limit or near-target hit and remains open.

## 4. Main result and consequence

**For ANY squarefree divisor d>1 of an odd binary exponent a in E with 8 not dividing e, if min prime divisor(d)>=2^55, then c_d>=6.**
Proof: the inherited squarefree root charge gives c>=1. If c<=5, the exact target list above is exhaustive and every case has a closed certificate; contradiction. No assumption of bounded charges elsewhere. In particular every prime q>=2^55 dividing a requires c_q>=6, bounding the actual exponent prime whenever its packet charge is <=5. If t>=1 distinct prime divisors of a are >=2^55, their nonempty squarefree products give disjoint packets, hence X>=6(2^t-1). This refines previous sign-dependent 5/6 budget and threshold2^60. These are relative necessary conditions, not an absolute bound for a; q with charge>=6 may remain arbitrarily large. Existing stronger asymptotic divisor-count estimates are not superseded.

## 5. Reproduction and status

python audit.py primary 2; python audit.py independent 2; python audit.py primary 4; python audit.py independent 4.
Actual local script SHA256 4e41584f47f83e96db41a61d1a3611eeb1b30578d7aa636796441e4ef6108f11; independent ec2 output SHA256 378ab4ab653d70d50e52e44d7859de1075c0a7a7dd92f42a852ea9f2f30e0e21; ec4 output SHA256 a78633e1a2f74874535669245ad8c37d80f28d1e9d163604de2b1301dc63aebc. Primary radius53 runs used the same functions called directly, and exact counters match independent command-line runs. For the eight previous rows run primary and independent with each listed T,K,bits and corresponding forbid; they were actually replayed.

Public problem https://www.erdosproblems.com/1052 remains open. Subbarao–Warren (1966), DOI 10.4153/CMB-1966-018-4; Graham (1989), FQ27 pp317–322; Maciejewski arXiv:2605.20475 bounded-box reductions and thinness, expressly no general finiteness. No new Lean run, official checker/submission, target, automation, or role/lease changes. No unrestricted fixed-e proof, no H2 proof and no percentage increase.
