# Packet-local order-weighted transfer (2026-12-14 JST)

Status M (paper argument), O (original H2 open). Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Start shared ledger blob a517258840227350ff75cb6c997535962a2524c0 (6074 lines); reviewed common-order-spacing-20261214, order-weighted-root-charge-20261214, universal-five-packet-budget-20261209, weighted-packet-gap-20261214, and targeted ledger matches including odd-root-gap-20261203. Exact official parent and its two reductions/four open children reviewed. Maciejewski arXiv:2605.20475v2 abstract checked; bounded enumeration not a proof of finiteness. No exhaustive reproof or priority claim.

## Statement
Exact single-five E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a,e>=1, P distinct odd primes outside 5. Both parities and sibling 8|e allowed. Use X=v5(2^a+1)+sum_F2 v5(p+1), W_N=sum over nonroot F5 of v5(p+1), S=X+W_N, Y=sum_F5 v2(p+1). Write e=b*u, b dyadic, u odd, and Q_d=Phi_(2d)(5^b), N_d=b*d, D_d=b*phi(d), d|u. Packet forests are disjoint and complete. Write V_d=sum v5(p+1), H_d=sum v2(p+1), U_d=sum nonroot v5(p+1), B_d=sum v5(p+1) over true-root leaves of the packet, S_d=D_d-V_d+U_d. Then S_d>=0 and sum S_d=S. NEW uniform packet estimate as N_d->infinity:

S_d >= (1/sqrt(2)-o(1)) D_d sqrt(log_5 N_d/N_d).

Consequently, with A(u)=prod_{q^k||u}(1+(1-q^(-k/2))/sqrt(q)), NEW global

liminf_{e->infinity} S^2/(e log_5(e) A(u)^2) >= 1/2.

No leaf, root, depth, width, or divisor count assumption. All liminf statements mean along any actual solution sequence with the given index tending to infinity, vacuously true if none exists.

## Proof
Unique ordinary supply in E implies every ordinary divisor of Q_d has half-order exactly N_d: if nu=ord_p(5)/2 is a proper divisor of N_d, then N_d/nu odd and nu=b*d' with d'<d dividing d; p divides 5^(b*d')+1, duplicating supply in a lower packet. This exact-order fact is inherited, not claimed new.

Q_d/5^D_d=prod_{j|d}(1+5^(-bj))^mu(d/j) <= exp(sum_{j>=1}5^(-bj)) <2, also d=1. For the complete packet P_d, F_d=prod_{p in P_d}(1+1/p)<2; Q_d F_d=2^(H_d+eps_d)5^V_d with eps_d=1 for d=1, 0 otherwise. Hence V_d<=D_d and H_d log_5 2 <= D_d-V_d+c, c=log_5 4. Valuations give sum V_d=e-X, so sum S_d=S. Let R_d consist of positively 5-charged true roots with a nonempty ordinary child set, r_d=|R_d|, W_d=sum_Rd w_p=D_d-S_d-B_d. For such p, p+1=2*5^w_p*J_p: h>=2 would give p=-1 mod4 and p=-1 mod5, hence 5 a quadratic residue of odd order, contradiction. Inherited local order lemma w_p^2<=N_d log_5(2J_p): write N_d=kw_p+v, 0<=v<w_p; w_p<=N_d by size; p divides 5^v+(2J_p)^k, so (2J_p)^k>=5^w_p. Complete disjoint descendant subtree telescopes give sum_Rd log_5(2J_p)<=H_d log_5 2+U_d<=S_d+c. Also all J_p are pairwise coprime distinct integers >=3. Consequently W_d^2<=N_d r_d(S_d+c), S_d+c>=log_5(r_d!). Summing order-weighted Cauchy separately also gives (sum_d W_d/sqrt(N_d))^2 <= r S, r=sum r_d, using the global strict budget Y log_5 2 + W_N < S.

Inherited effective mixed-leaf bound from common-order-spacing: B_d<4N_d/log_2 N_d for N_d>=16. For q_i the ordered distinct primes of odd d, q_i>=2i+1, so (d/phi(d))^2<=prod_i (2i+1)/(2i-1)=2omega(d)+1=O(log N_d+1). Thus B_d=o(D_d) uniformly, and D_d>=c0*N_d/sqrt(log N_d) for N_d large.

To prove local result, select any potentially violating sequence with N=N_d->infinity and S_d=O(D_d sqrt(l/N)), l=log_5 N (larger S_d already satisfies bound). Then S_d=o(D_d), W_d=(1-o(1))D_d, r_d >> D_d/sqrt(N l) >> sqrt(N)/l. Therefore log_5(r_d!) >= (1/2-o(1))r_d l, by integral estimate log(r!)>=r log r-r. Combine the two local inequalities: (S_d+c)^2 >= (1/2-o(1)) D_d^2*l/N. Since D_d sqrt(l/N)>>sqrt(N), additive c disappears. This contradiction proves local result uniformly, including moving b,d.

The exact divisor weight is sum_d D_d/sqrt(N_d)=sqrt(b) sum_d phi(d)/sqrt(d)=sqrt(e) A(u). Prime-power identity sum_{j=0}^k phi(q^j)/q^(j/2)=q^(k/2)+q^((k-1)/2)-q^(-1/2). For fixed eps>0, packets N_d<e^(1-eps) contribute at most tau(u)e^((1-eps)/2)=o(sqrt(e)) by elementary tau(u)=u^o(1); proof of latter: for any delta>0, (k+1)<=q^(delta*k) for sufficiently large q, and bounded q have finite sup_k (k+1)/q^(delta*k). Remaining packets all have log_5 N_d>=(1-eps)log_5 e. Sum the uniform local bound on these, use A>=1, and send eps->0. QED.

## Consequences and limitations
If sum_{q|u} 1/sqrt(q)->infinity on an escaping sequence, then A(u)->infinity (log A comparable to this sum, since q>=3,k>=1), and S/sqrt(e log_5 e)->infinity. For every packet whose degree grows, either inter-forest deficit D_d-V_d or nonroot charge U_d must meet half the local lower scale. This constrains how charge can be distributed, rather than merely improving a universal constant. It does NOT bound e or a when S is allowed to grow, does not force omega(u) bounded (moving large primes), and does not address unrestricted fixed-e binary escape. Prior exact order, totient inequality, local charge lemma, leaf bound and factorial method credited. New increment is packet-local charge bound and multiplicative divisor weight combination. Earlier 3-sqrt(6) global concentration proof is compatible and rechecked algebraically, but not needed here.

Finite regression executed locally: 2000 exact symbolic radical divisor identities, 2000 totient inequalities, 13 squarefree five-source examples (e<=16), 21 packets, 28 exact ordinary root orders, PASS. These are arithmetic controls, not H2 witnesses or a proof of the asymptotic result. No Lean/kernel/official checker/submission, no absolute a/e/L/K/X cap or official closure. 
