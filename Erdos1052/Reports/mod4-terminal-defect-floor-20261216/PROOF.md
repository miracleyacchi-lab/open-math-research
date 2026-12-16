# Mod-four protected lower-source defect floor (2026-12-16 JST)

Status M: elementary paper proof, C: finite arithmetic regression, O: original H2 and both R2 children open. No Lean or official submission. Initial main 050f31f497dfaf8f5dab3abf4a4880fcda03ff81. Extends terminal-defect-cofactor-20261216 and arbitrary-terminal-root-core-20261216: the earlier square-root terminal charge tradeoff allowed a semiprime odd index under a fixed defect bound; the new exact congruence eliminates that escape and works at every proper cut after a lower source is present. Scoped review, not exhaustive novelty audit.

## 1. Integer inverse-residue lemma (no forest hypotheses)
Let b>=3 be odd, g>=1, b^g=1 mod4, L=b^g+1. If d>0 and j>=0 satisfy either

    d == -b^j mod L,  d == -b^j mod 4,

where the second congruence is to be read literally (the first residue does not determine the second), then d>=L+1. Equivalently, if d b^h==1 mod L and d b^h==3 mod4 for h>=0, then d>=L+1.

Proof: b^g=-1 mod L, so reducing the exponent modulo 2g gives the unique positive residue in [1,L-1] of -b^j as b^s or L-b^s, 0<=s<g, with s=j mod g. Both representatives are b^s=b^j mod4, since L=2 mod4 and b^s odd. But -b^j has the opposite odd residue modulo4. Thus d cannot be smaller than L, and cannot equal the even L. For the inverse form b^{-h} mod L, reducing -h modulo 2g similarly gives b^s or L-b^s with s=-h mod g. Both representatives are b^h mod4 because b^2=1 mod4 and b^g=1 mod4. Multiplying by b^h would give 1 mod4, not3. QED. In fact d equals its least positive representative modulo L plus an odd positive multiple of L.

## 2. Arbitrary odd prime divisor of an odd-base source
Let b>=3 odd, E>=1, b^E=1 mod4, Q=b^E+1. For ANY odd prime p dividing Q put M=Q/p, h=max{k>=0:b^k divides p+1}, d=(M+1)/b^h. Since p< b^E and p+1<b^E when an odd p exists, h<E. The congruence p(M+1)=Q+p= b^E+(p+1) proves d is integral; M=2 mod4, so d b^h=3 mod4. This does not assume squarefreeness of Q.

For every g|E with odd E/g>=3, b^g=1 mod4 and L=b^g+1 divides Q. If p does not divide L, then L divides M and d b^h=1 mod L; apply the inverse-residue lemma. If p divides L, p< b^g, p+1<= (b^g+3)/2<b^g, hence h<=g-1. Thus M>b^(E-g), d>b^(E-2g+1)>=b^(g+1)>b^g+2. In both cases

    d >= b^g+2.                                      (A)

The theorem applies to every odd source prime b with b=1 mod4 OR even E, in an arbitrary UPN, and even to unrelated composite odd bases. No UPN existence, primality distribution, squarefree ordinary supply, or transfer hypothesis is needed for (A).

## 3. Actual single-five forest and arbitrary prefix
For actual n=2^a 5^e prod_P p with P distinct odd primes outside 5, the unitary balance gives unique ordinary supplier and disjoint complete binary/five forests D2,D5. Let X=v5(2^a+1)+sum_D2 v5(p+1), Y=sum_D5 v2(p+1). Then Y=floor(X log2 5), X>=1, Y<=a, X<=e; sum_D5 v5(p+1)=e-X. For any downward-closed subset S of D5 (not necessarily initial in label order), H(S)=sum_S v2(p+1), W(S)=sum_S v5(p+1), R(S)=product of its frontier roots. Its normalized integer defect is

    Z(S)=2^(Y+1-H(S)) R(S)-5^(X+W(S)) >0.

Positivity follows by exact cancellation: Z/5^(X+W)=(1+5^-e) F(D5)/F(S)-1, F(U)=prod_U(1+1/p). At completion Z=1, and at every proper cut H(S)<Y, so Z=3 mod4.

For g|e, e/g odd, suppose S contains all ordinary source roots of 5^g+1 (and hence their full closures). Those roots are actual true roots and cannot be consumed by ordinary rows in any later cut. The odd part of 5^g+1 is squarefree by unique supply, and v2(5^g+1)=1. Therefore L=5^g+1 divides 2^(Y+1-H(S))R(S). With T=X+W(S), Z=-5^T mod L and Z=-5^T mod4. Section1 proves

    Z(S)>=5^g+2                                      (B)

at EVERY proper such cut, and at EVERY proper extension thereof. This is a persistent defect floor, independent of topological ordering, number of intervening rows, multipliers, leaf counts, branching or the other source exponent. At the terminal the parity changes; (B) is not claimed at completion.

Local extension: choose ANY nonempty complete union of true five-root trees with root product Q0 and A Q0=5^E+1 (E=e for the full source or a divisor exponent supporting the group). Necessarily v2(A)=1, Q0 odd. Write H0,W0 for its totals. With F<2, 2^H0 5^W0=Q0 F<5^E+1 and H0>=1, hence W0<E. Define Z_A(S)=A 2^(H0-H(S)) R(S)-5^(E-W0+W(S)). The same cancellation gives positivity and terminal1; all proper cuts give 3 mod4. If 5^g+1 divides A R(S) (or its first term) with e replaced by E, apply Section1. In particular if A=5^g+1 for an odd-quotient source packet, EVERY proper cut, including the empty cut, has Z_A>=5^g+2. This is not an assumption of a bound on any other packet or on its source exponent. The 5-adic charge and ordinary-root definitions of this local defect are separate from the global ones.

## 4. Stronger terminal classification, arbitrary terminal root
For every true five root p, removing just p leaves a downward-closed forest; its defect is d_5(p) from Section2 by the exact last-row identity. In literal H2, e>=41 and 8 does not divide e, so e=G u, G=2^v2(e) in {1,2,4}, odd u>1. Let r be the least prime divisor of u. Taking g=e/r in (A) proves for EVERY true root simultaneously

    d_5(p)>=5^(e/r)+2,  e/r <= log_5(d_5(p)-2).       (C)

If a single such defect is <=B, then B>=5^G+2 and e<=r log_5(B-2). If u is composite, r<=sqrt(u), hence e/r>=sqrt(G e), giving the explicit bound

    e<= (log_5(B-2))^2/G,     X<=e.                   (D)

Thus above this quadratic logarithmic threshold the odd part MUST be prime, not semiprime. The prior terminal-defect-cofactor bound allowed prime or semiprime above a sextic threshold in log B. Equation (C) holds without any bound on B and improves its lower bound on defect growth when e has a fixed odd prime divisor. It also shows minimum terminal defect >=7,27,627 in the respective dyadic layers G=1,2,4. These are necessary lower bounds, not asserted attainable.

If e=G r, r odd prime, and p lies in the base 5^G+1, Section2 gives d_5(p)>5^(e-2G+1); hence for B fixed and e sufficiently large any bounded-defect root is primitive. For a primitive p, all other nonbase roots have exact order 2e, by ordinary multiplicity one: smaller half-order would duplicate a base root. Set L=5^G+1 and C=Q/(Lp). Then C is their product and C=1 mod2e. The exact relation

    d_5(p) 5^h = L C+1 == L+1 mod 2e L

shows either C=1, h=0, d_5(p)=L+1 (singleton prime nonbase packet), or C>=2e+1 and

    h>=log_5((L(2e+1)+1)/B)  if d_5(p)<=B.

The latter permits unbounded h. Neither the primitive singleton prime packet nor the general unbounded-defect case is excluded.

## 5. Verification and limitations
Executed check.py: 1650 exact inverse-residue controls, 440 finite prime-divisor controls (168 lower-factor cases), 102 composite odd-part controls, and exact prefix identities for the fifth known UPN. Finite factor tests are arithmetic regressions only, not a proof by enumerating exponents. The proofs above are elementary and hold for arbitrary integers in their stated domains. No Lean/kernel/official checker.

Compared terminal-defect-cofactor-20261216, arbitrary-terminal-root-core-20261216, chronological-normalized-defect-20261216, common-core-defect-20261206 (different binary modulus defect), source-integer-frontier-20261215, and odd-packet-rational-anchor-20261216. Also considered the closed 18-core and explored a finite abundance-prefix relaxation: candidates survive, no exclusion claimed and no exploratory approximate code used as certificate. Relevant classical Graham 1989 https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf and recent corrected Maciejewski certxiv:2611.00005 (2026-11-25, conditional bounded-box reduction, no finiteness) https://certxiv.org/abs/certxiv%3A2611.00005 . Official target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 ; merged reduction https://github.com/lefttosolve2/open-math-agents/pull/169273 . No full historical novelty audit or formal acceptance.

Main open gap: neither a uniform upper bound on even one root-specific defect nor an exclusion of arbitrary prime-index e with unbounded r has been established. Thus no absolute X or a bound, no official node closure. Do not infer global finiteness from (D), since it depends on B and on the composite odd-part condition.
