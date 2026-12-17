# Crystal components: two parameter gcd constraints and effective reduced-ratio finiteness

Date: 2026-12-17 JST. Status: partial mathematical proof; no full conjecture proof, Lean verification, official submission, or exhaustive priority audit. Previous inputs: ../2026-12-17-common-unit-rigidity/PROOF.md (bb11ceeb83ea46fadbe7f1148d257d6dacb92ab8), ../2026-12-17-uniform-index-gap/PROOF.md (f1bbdbf61eb455aeec186bee3701b48528e6a623), and the exact upstream R3 definition at https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1601.03081.crystals_components_unique.R3.lean . Original problem: Abrate et al., https://arxiv.org/abs/1601.03081. The Matveev bound used in the previous packet was checked directly on page 989 (Theorem 9.4) of Bugeaud--Mignotte--Siksek, Annals 163 (2006), https://doi.org/10.4007/annals.2006.163.969. No official verdict refresh claimed.

## Definitions and previous inputs

Let t_0(x)=0,t_1(x)=1,t_(r+1)(x)=(x-2)t_r(x)-t_(r-1)(x)+1; F_i(x)=t_i(x)(2t_i(x)-1) and P_i(x)=2xF_i(x)-1. All are integer polynomials. Every nontrivial collision is P_i(p)=P_j(q) with p>q>=4, j>i>=2. For x>=5 put lambda_x=(x-2+sqrt(x(x-4)))/2. The preceding unit packet proves lambda_p^(2i-1)>lambda_q^(2j-1) for a collision with q>=5. The preceding index-gap packet establishes j<B(p)=4*10^15*(log p)^2*log(4*10^15*(log p)^2) and p<3*10^18*(p-q)*(log p)^2 for q>=5, and an effective finite search for bounded p even at q=4 via a separable quartic. We use these as prior paper theorems, not as Lean-accepted results. All logs are natural. In particular B(p)<10^17*(log p)^3 for p>=5 because log(4*10^15)<36, log p>1.6, and log log p<log p.

## Theorem 1: common parameter divisor

Set d=gcd(p,q), A=p/d, B=q/d (here B is the reduced denominator, not the bound function B(p)). For every collision,

d | A*i*(i+1)/2-B*j*(j+1)/2.  (1)

Indeed t_(2r)(0)=-r and t_(2r+1)(0)=r+1 by induction. Both parities give F_i(0)=i(i+1)/2. Divide the collision by 2d to get A F_i(p)=B F_j(q), then specialize modulo d.

If q>=16 then p/q>j(j+1)/(i(i+1)). For if not, with r=j-i>0, log(p/q)<=log(j/i)+log((j+1)/(i+1))<2r/i. Integrate (log lambda_x)'=1/sqrt(x(x-4)) <=sqrt(q/(q-4))/x from q to p. The strict unit inequality implies 2r log lambda_q<(2i-1)(log lambda_p-log lambda_q)<4r sqrt(q/(q-4)). This contradicts log lambda_q>log(q-3)>=log 13>2 sqrt(4/3)>=2 sqrt(q/(q-4)). Thus the integer on the right in (1) is positive and strictly below A*i*(i+1)/2. Consequently d^2<p*i*(i+1)/2.

For 4<=q<=15, d<=15 and p>=2d since d is a proper divisor of p. Thus d^2/p<=d/2<=7.5<j^2. Combining the cases gives the universal necessary inequality d<sqrt(p)*j, including q=4.

## Theorem 2: common shifted divisor

Set e=gcd(p-4,q-4), including e=p-4 when q=4. The specialization t_i(4)=i(i+1)/2 follows by induction. Since P_i(p)=P_j(q), specializing modulo e gives

e | 4*(j-i)*(i+j+1)*(i*(i+1)+j*(j+1)-1).  (2)

Indeed the right side is P_j(4)-P_i(4), by factoring the difference of 8F_j(4) and 8F_i(4). All factors are positive, and i<=j-1 implies j-i<j, i+j+1<=2j, i(i+1)+j(j+1)-1<2j^2. Hence e<16j^4, for all q>=4. In the q>=5 branch, combining with the prior index bound gives d<10^17 sqrt(p)*(log p)^3 and e<16*10^68*(log p)^12.

## Theorem 3: effective finiteness for bounded reduced numerators

For A=p/d we have p=A*d<A*sqrt(p)*j, so p<A^2*j^2. If q>=5 then

p<10^34*A^2*(log p)^6. (3)

If q=4, p=A*d<=4A. Thus for every fixed bound on A, all collision parameters are effectively bounded, and every index is effectively bounded by the preceding index-gap packet. This covers any fixed rational ratio p/q (indeed all ratios with bounded reduced numerator), without a prior bound on the common scale d.

For q>=5 let A'=(p-4)/e be the reduced numerator of (p-4)/(q-4). Then p-4=A'e<16A'j^4. Since p<=5(p-4),

p<80*10^68*A'*(log p)^12. (4)

For every fixed bound on A' this also bounds all parameters and indices effectively. To compute an integer cap from x<C(log x)^s, start at an integer beyond exp(s), and double until x/(log x)^s>C, using certified logarithm enclosures or an equivalent larger integer estimate. The quotient is strictly increasing for x>exp(s) and tends to infinity. These are effective finiteness results, not exhaustive exclusions; no bounded-ratio range has been declared completely checked by these arguments.

More generally for any fixed positive rational epsilon, either d>=p^(1/2+epsilon) or e>=p^epsilon forces an effective bound on p in the q>=5 branch, since p^epsilon is then bounded above by a fixed power of log p. The first region also has a bounded p for q=4 because d<=4. The second cannot extend to q=4, where e=p-4.

## Theorem 4: a necessary residual part of the parameter gap

Let Delta=p-q, q>=5, and M=gcd(Delta,p(p-4)). By prime valuations M<=gcd(Delta,p)*gcd(Delta,p-4)=d*e. Equations (1)--(2) imply M<16 sqrt(p) j^5. The previous gap bound Delta>p/(3*10^18*(log p)^2), together with j<10^17*(log p)^3, yields

Delta/M > sqrt(p)/(5*10^104*(log p)^17).  (5)

In particular for any fixed bound on Delta/M, all p and all indices are effectively bounded. This includes Delta|p(p-4) (then Delta/M=1). More generally, for any fixed positive rational epsilon, the region Delta/M<=p^(1/2-epsilon) is effectively finite. No claim that Delta/M is coprime to p(p-4) is made: the quotient removes only the common prime-power part. The result isolates a residual obstruction for generic parameter differences. It does not force such a residual part to be impossible, and the q=4 branch is excluded from this conclusion.

## Verification and remaining gap

The accompanying standard-library verify.py was run: specialization_checks=2002, congruence_pairs=712530, ordering_checks=425369, PASS. The congruence diagnostics test identities for arbitrary pairs, not just collisions; the ordering checks test the relevant implication. These computations are only supplemental, not evidence of exhaustive absence of collisions. Neither a global absolute p bound nor a general exclusion of collisions with small d,e and large residual gap has been proved. No Lean run or official submission. The q=4 case remains open in general.
