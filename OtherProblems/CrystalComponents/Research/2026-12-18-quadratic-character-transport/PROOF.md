# Quadratic-character transport constraints

Partial elementary paper results, not a complete proof or Lean verification. Original problem: https://arxiv.org/abs/1601.03081. Uses the established recurrence classification and component-sum identities recorded in the CrystalComponents ledger.

Let N=p*k*(k+1)=q*l*(l+1) be a hypothetical collision, with p>q>=4, k=2t_i(p)-1, l=2t_j(q)-1, and t_0=0,t_1=1,t_(m+1)(x)=(x-2)t_m(x)-t_(m-1)(x)+1. The component difference B in the q row satisfies B^2=q(q-4)l^2+2q(q-2)l+q^2+4. Thus B^2=q^2+4 mod l.

For any odd prime r dividing N for which the Legendre symbol (q^2+4/r)=-1, r cannot divide l by this congruence and cannot divide q because q^2+4 would then be 4 modulo r. Hence the full r-primary factor of N divides l+1. Define M_x(N) as the product of full odd prime powers in N with (x^2+4/r)=-1. Applying the same reasoning to both rows gives M_p(N)|(k+1)/2, M_q(N)|(l+1)/2. Consequently N>=p*(4M_p^2-2M_p), N>=q*(4M_q^2-2M_q). Also gcd(M_p,M_q) divides H=gcd(k+1,l+1)/2.

More generally if v_r(q^2+4) is odd, v_r(l)<=v_r(q^2+4): otherwise the exact difference identity forces v_r(B^2)=v_r(q^2+4), impossible. The analogous bound holds for k,p. In particular every odd prime dividing gcd(l,q^2+4) is 1 modulo 4, since -1 is a square modulo that prime and q is a unit there.

For q=4, h=j(j+1), W=2j+1, N=4h(h-1), W^2=4(h-1)+5. If 5 divides h-1 then 5 divides W, hence 4(h-1)=-5 modulo 25 and v_5(h-1)=1. Thus if 25 divides N, its full 5-primary factor divides h. Every full odd prime power in N with prime 2 or 3 modulo 5 also divides h, by the general theorem. Their product, including the full 5-primary factor if its exponent is at least two, divides h/2. Calling this product M, N>=16M^2-8M follows from h>=2M.

These conditions do not supply a uniform lower bound for M_x(N) sufficient to contradict the upper bounds. No absolute bound on parameters, new exhaustive computation, full proof, or novelty audit is claimed.
