# Crystal components: uniform index bounds, near-diagonal finiteness, and the degenerate parameter (2026-12-17 JST)

Status: unconditional partial mathematical proofs, not a proof of the original conjecture. No Lean run, official submission, or priority claim. Prior input: ../2026-12-17-common-unit-rigidity/PROOF.md (commit bb11ceeb83ea46fadbe7f1148d257d6dacb92ab8), ../2026-12-17-transport-matrix/PROOF.md, and original recurrence classification from Abrate et al., https://arxiv.org/abs/1601.03081. The exact R3.H3 definition and R3.H2 proof were inspected in the upstream repository: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1601.03081.crystals_components_unique.R3.lean and https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.1601.03081.crystals_components_unique.R3.H2.lean . The R3.H3 website itself was inaccessible. Prior ledger mentions earlier parameter-dependent logarithmic-form bounds as uncertified; no exhaustive novelty audit.

## 1. Exact normalization and an exponentially small error

Let t_0(x)=0,t_1(x)=1,t_(i+1)(x)=(x-2)t_i(x)-t_(i-1)(x)+1, P_i(x)=2x t_i(x)(2t_i(x)-1)-1. By classification and monotonicity, every nontrivial collision other than the isolated 35 has p>q>=4, j>i>=2, and P_i(p)=P_j(q)=n. For real x>=5 let lambda_x=(x-2+sqrt(x(x-4)))/2, z_x=1/lambda_x. Then 0<z_x<2/5, x=lambda_x(1+z_x)^2 and x-4=lambda_x(1-z_x)^2.

Define M_i(z)=(1-z^i)(1-z^(i+1)), b_i(z)=(1-z)^2(1+z)z^(i-1)/2, A_i(z)=M_i(z)*(M_i(z)-b_i(z)). The preceding common-unit packet's exact formula t_i=lambda_x^(i-1)*M_i/((1+z)*(1-z)^2) gives

(P_i(x)+1)/4 = lambda_x^(2i+1)/(x-4)^2 * A_i(z_x).

For i>=2, M_i>0, M_i<1 and b_i>0; A_i>0 follows from P_i+1>0, and A_i<1. The error is

1-A_i = 1-M_i^2+M_i*b_i < 2(1+z)z^i+(1+z)z^(i-1)/2 < 2z^(i-1).

Thus A_i>1/5. Recall also from the preceding packet that (P_i+1)/4=lambda_x^(2i-1)R_i(z_x), where R_i(z)=T_i(z)(T_i(z)-(1+z)z^(i-1)/2) and T_i=(sum_{r=0}^{i-1}z^r)(sum_{r=0}^i z^r). Positivity of the coefficients and T_(i+1)>T_i, s_(i+1)<s_i give strict monotonicity of R in z and i. In any collision with q>=5,

lambda_p^(2i-1)>lambda_q^(2j-1).    (1)

## 2. Uniform polylogarithmic index bound for q>=5

Theorem 1. Every collision with p>q>=5 and j>i>=2 satisfies

j < B(p) := 4*10^15*(log p)^2 * log(4*10^15*(log p)^2).

All logarithms are natural. No assumption on index parity, polynomial degree gcd, or quadratic square classes.

Proof. Define Lambda=((q-4)/(p-4))^2*lambda_p^(2i+1)*lambda_q^(-2j-1)-1. The exact equality gives Lambda=A_j(z_q)/A_i(z_p)-1. This expression is not zero: otherwise the positive rational ((p-4)/(q-4))^2>1 would be the quotient of algebraic integer units lambda_p^(2i+1),lambda_q^(2j+1); rational algebraic integer units are only +/-1.

The error estimate and A_i>1/5 give |Lambda|<10*(z_p^(i-1)+z_q^(j-1)). By (1), (i-1)log(lambda_p)>(2j-1)log(lambda_q)/3, since (i-1)/(2i-1)>=1/3. Since j>=3, both (2j-1)/3 and j-1 are >=j/2. Thus

0<|Lambda|<20*lambda_q^(-j/2).    (2)

Apply Matveev in the real-number form of Bugeaud--Mignotte--Siksek, Annals 163 (2006), Thm 9.4, p.989, https://doi.org/10.4007/annals.2006.163.969 ; PDF https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf . The field Q(lambda_p,lambda_q) has degree D<=4, each lambda_x has absolute logarithmic height log(lambda_x)/2 since its conjugate is lambda_x^-1, and the third number (q-4)/(p-4) has height <=log(p-4). Use A_1=2log(lambda_p), A_2=2log(lambda_q), A_3=4log p, B=2j+1. These meet every height/log/0.16 requirement; exponents 2i+1,-2j-1,2 are integers. Since
16*1.4*30^6*3^4.5*16*(1+log4)<9*10^13
(using 3^4.5<141, log4<1.4), the theorem yields

log|Lambda| > -9*10^13*log(lambda_p)*log(lambda_q)*log(p)*(1+log(2j+1)).    (3)

Combining (2),(3), dividing by log(lambda_q)>log(5/2)>0.9, and using lambda_p<p and j>=3 gives j<2*10^15*(log p)^2*log j. Indeed 1+log(2j+1)<4log j and 2log20/log(lambda_q)<7. For C=2*10^15*(log p)^2, x/log x increases for x>e and at x=2C log(2C) its value is >=C, since log log(2C)<=log(2C). Thus j<B(p), as stated.

As t_i(p)<=p^(i-1) by its recurrence, n+1<4p^(2i-1). In particular log(n+1)<log4+2B(p)log p in the q>=5 branch.

## 3. Arbitrary parameter gaps and effective near-diagonal finiteness

Theorem 2. For every collision, including q=4, let Delta=p-q>=1. Then

p<3*10^18*Delta*(log p)^2.

For q>=5 put r=j-i. From (1) and the derivative d(log lambda_x)/dx=1/sqrt(x(x-4)) we have the stronger exact necessary inequality

Delta > 2r*sqrt(q(q-4))*log(lambda_q)/(2i-1).    (4)

For p<=2q and q>=5, sqrt(q(q-4))>q/3, lambda_q>sqrt(q) (check q=5 directly, q>=6 from lambda_q>q-3>=sqrt(q)), and q log q>=p log p/4 (q>=p/2 and p>=6). Consequently q log q<6j*Delta/r and p*r<24j*Delta/log p. Substituting theorem 1 gives

p*r < 10^17*Delta*log p*log(4*10^15*(log p)^2).

For p>=6 the final logarithm is less than 25 log p (log(4*10^15)<40, 40<23log6, log log p<log p). Thus the asserted theorem follows with margin. If p>2q then p<2Delta; if q=4 then p=Delta+4<=5Delta, proving the universal bound.

Explicit parameter cap for any Delta: write C_D=3*10^18*Delta, L=log(16C_D). The function x/(log x)^2 increases for x>e^2 and at x0=16C_D*L^2 its value is >C_D because log x0=L+2log L<3L. Hence p<16C_D*(log(16C_D))^2, including trivially p<=e^2.

More generally for every fixed real epsilon>0 the region Delta<=p^(1-epsilon) has an effective parameter bound: theorem 2 gives p^epsilon<3*10^18*(log p)^2; the left-to-right ratio tends monotonically to infinity once log p>2/epsilon. For rational positive epsilon, an integer bound can be computed by doubling beyond that threshold until violation. This covers growing parameter gaps, not only bounded gaps. It does not prove an absolute cap on p when Delta grows nearly linearly.

## 4. Effective bound for the q=4 branch

For q=4, t_j(4)=j(j+1)/2. Put h=j(j+1), k=2t_i(p)-1. Then N=n+1=p*k*(k+1)=4h(h-1), so N+1=(2h-1)^2. For the crystal components of the p-row, the sum S is p(k+1), because S^2=p(N+S) and the unique positive root is p(k+1). The squared difference of the components is S^2-4n. Hence both polynomials

U_p(k)=p*k*(k+1)+1,
V_p(k)=p^2*(k+1)^2-4p*k*(k+1)+4

must be squares. In particular F_p(k)=U_p(k)*V_p(k)=Y^2 for some integer Y. This relaxation is NOT sufficient for collision, and the second recurrence must still be checked.

For p>=5, discr(U_p)=p(p-4)>0 and discr(V_p)=64p>0, so each quadratic has distinct roots. They have no common root: every root of U_p is real, while V_p+4U_p=p^2*(k+1)^2+8>0 on R. Therefore the integral quartic F_p has four distinct roots and its height H (maximum of absolute coefficients) satisfies H<=15p^3 by the product of the sums of the absolute coefficients of the two quadratics.

Apply Berczes--Evertse--Gyory, Effective results for hyper- and superelliptic equations over number fields, Theorem 2.2, arXiv:1301.7168, https://arxiv.org/pdf/1301.7168 p.4 (Q with only its infinite place, degree d=1, s=1, discriminant=1, Q_S=1, polynomial degree 4, b=1, hhat=log H). Then

log k <= C_4(p) := 16^(54272)*(15p^3)^(12800).

The recurrence is strictly increasing and t_(r+1)>=(p-3)t_r for r>=1, so k>=t_i(p)>=(p-3)^(i-1). Hence i<=1+C_4(p)/log(p-3). Also N>=4j^4 and N<=2p*exp(2C_4(p)), giving j<=(p/2)^(1/4)*exp(C_4(p)/2). These enormous bounds are explicit and unconditional, not practical exhaustive checks.

## 5. Consequences for the whole conjecture

For any specified upper bound on p there is now an effective finite algorithm for every potential collision, with no unbounded remaining indices, including q=4. Enumerate 5<=p<=cap and 4<=q<p; for q>=5 use theorem 1 and compare exact recurrence values, while for q=4 use the explicit first-index cap and test N+1 as an odd square, then h=(sqrt(N+1)+1)/2=j(j+1). Strict integer upper bounds can be obtained from the formulas with certified rounding or larger rational caps. In conjunction with theorem 2, this is also an effective finite algorithm for any fixed upper bound on Delta or any fixed positive rational epsilon in the near-diagonal region Delta<=p^(1-epsilon). No finite search up to those enormous bounds was performed. In particular no assertion that even Delta=1 is fully excluded follows solely from these bounds.

Checks performed in this turn: 1326 exact rational diagnostics for normalization and error inequalities at z=r/100, r=1..39, i=2..35; symbolic discriminants and identity V+4U=p^2(k+1)^2+8; rational upper bound for Matveev constant 88414986240000<9*10^13; PASS. Additional exact integer diagnostics for p=5..2000 and i=2..100 (197604 values) found only two with P_i(p)+2 a square: (p,i,y)=(21,2,181),(300,2,10349). Neither produces triangular h=j(j+1), and neither is a collision. This is finite evidence only, not a general square obstruction. The user requested unrestricted parameters; all theorems above are universal necessary bounds, but the remaining unbounded p region (including q=4) has not been eliminated. No Lean verification or official submission.
