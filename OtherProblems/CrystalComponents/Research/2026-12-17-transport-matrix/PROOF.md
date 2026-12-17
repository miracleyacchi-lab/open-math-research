# Crystal components: exact transport matrix, bounded E and bounded common quotient (2026-12-17 JST)

Status: partial mathematical proofs and complete finite checks for the specified bounds only. The original uniqueness conjecture remains open; no Lean or official-checker verification, no submission or priority claim. Prior packet: ../2026-12-17-gap-transport/PROOF.md (commit 0bd4ca4f92b3b9160d74279fd4a708080b1109e9). Original problem: Abrate et al., The Biharmonic Mean, https://arxiv.org/abs/1601.03081. Targets: https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R3.H3 and https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique.R1.H2.R2.H2. R3.H3 individual page could not be retrieved in this turn. No exhaustive prior-art deduplication. This packet completes the previously interrupted transport-matrix notes and adds common-quotient bounds.

## A. Exact factor transport

Let t_0=0,t_1=1,t_(i+1)(x)=(x-2)t_i-t_(i-1)+1, P_i(x)=2x*t_i*(2t_i-1)-1. By the Vieta classification and monotonicity, any collision not involving the isolated crystal 35 has p>q>=4, 2<=i<j, P_i(p)=P_j(q)=n. Put k=2t_i(p)-1, l=2t_j(q)-1, N=n+1=p*k*(k+1)=q*l*(l+1). Then 0<k<l are odd. Let d=gcd(p,q), P=p/d, Q=q/d; D=gcd(k,l), u=k/D,v=l/D. The reduced-quotient packet proves u>=3: C=q*v^2-p*u^2 is a positive integer satisfying C*(Dv+1)=p*u*(v-u), so C<p*u^2/k<=5*u^2/7 because k>=2p-3 and p>=5.

Let T_(2r)=L_r, T_(2r+1)=L_r+L_(r+1), where L_0=0,L_1=1,L_(r+1)=(x-2)L_r-L_(r-1). The earlier packet proves t_i=T_i*T_(i+1). Consecutive T values are coprime (also directly from gcd(L_r,L_(r+1))=1). Set A=(T_i(p),T_(i+1)(p),k), B=(T_j(q),T_(j+1)(q),l). Each triple is pairwise coprime, since k=2A_1*A_2-1 and l=2B_1*B_2-1. Balance is P*prod(A)=Q*prod(B).

Define m_ab=gcd(A_a,B_b), Q_a=gcd(Q,A_a), P_b=gcd(P,B_b). Then A_a=Q_a*prod_b(m_ab), B_b=P_b*prod_a(m_ab), Q=prod_a(Q_a), P=prod_b(P_b). Proof prime by prime: a prime appears in at most one row and one column; its exponents alpha,beta obey alpha+v(P)=beta+v(Q), with min(v(P),v(Q))=0. The common exponent is min(alpha,beta), the excess on either side belongs exactly to Q or P. The nine m entries are pairwise coprime. An excess factor and its shared entry need not be coprime; no such assumption is used.

Group H=m_11*m_12*m_21*m_22=gcd(t_i(p),t_j(q)), U=m_31*m_32, V=m_13*m_23, D=m_33. Put Q'=Q/Q_3,P'=P/P_3, W=P_3*Q_3, E=D*W. Then u=Q_3*U, v=P_3*V, Du+1=2H*Q'*V, Dv+1=2H*P'*U. In particular 2H divides v-u, since gcd(D,2H)=1. W is odd and gcd(W,H*P'*Q')=1. Define J=4H^2*P'*Q'-D^2*W. Multiplying the last two equations gives

 J*u*v=E*(u+v)+W,
 J*U*V=D*(u+v)+1,
 (J*u-E)*(J*v-E)=E^2+J*W.

Thus J is positive odd; gcd(J,D)=1 by the second identity, and gcd(J,W)=1 by its definition. Therefore gcd(J,E)=1. Also C0=Q*v^2-P*u^2 is divisible by W, because Q_3 divides both Q,u and P_3 divides both P,v and they are coprime. Using D*C0=P*u-Q*v, the first identity yields C0*J=W*(P-Q). In particular J divides P-Q. This is an exact determinant constraint, not a bound on E.

## B. Effective bounded-E theorem and exhaustive check

From J*u=E+(E*u+W)/v and v>=u+2, W<=E, obtain E<J*u<2E. Hence u<2E, k=D*u<2E^2, p<=(k+3)/2<=E^2+1. Since k is odd, k+1<=2E^2; E>=3 is odd by u>=3. Consequently N<4E^4(E^2+1)<5E^6. In particular all indices are bounded for fixed E (t_i(x)>=i*(i+1)/2 for x>=4). No absolute upper bound on E follows.

For a complete finite scan of E<=B, enumerate odd E, all positive divisors W of E (D=E/W), and odd J with 1<=J<2E/3 and gcd(J,E)=1. Put F=E^2+JW. Enumerate positive divisors a=Ju-E of F with a even, a<E and (a+E) divisible by J. Let b=F/a; require b>a and (b+E) divisible by J. Recover u=(a+E)/J,v=(b+E)/J; test coprime odd u>=3,v>u. Then k=Du,l=Dv and the reduced ratio P/Q is obtained exactly by reducing v*(l+1)/(u*(k+1)). Reject if 2P>k+3 or gcd(P,l)*gcd(Q,k) != W. Test the first crystal recurrence by the cubic candidate p=(k+3)/2 and the exhaustive table of sparse candidates p>=5,i>=3 with 2t_i(p)-1=k<2B^2. Retain integral q=p*Q/P>=4 and q<p. Finally verify the exact balance and whether the increasing second recurrence reaches (l+1)/2. No arbitrary index or n cutoff is used. Every genuine collision in the specified E range is included.

Actual rerun: `python3 verify.py --max-E 1001` gave E_values=501, determinant_parameters=136410, quotient_candidates=21861, balanced_ratios=6143, first_crystal_candidates=31, matrix_diagnostics=10000, collisions=0, PASS. The 10,000 synthetic matrices are supplementary diagnostics. Thus any collision has E>=1003.

## C. New unconditional constraints in D=gcd(k,l)

Since u<2DW and W<=P*Q, every collision satisfies

 k<2D^2*W<=2D^2*p*q/d^2.   (1)

**Theorem C1.** If i>=3, D cannot equal 1. In fact for i>=4, t_4(p)=(p-1)^2*(p-3)+1, so k>=2t_4(p)-1>2p(p-1) for p>=5 (because (p-1)*(p-3)>p). This contradicts (1) with D=1. If i=3, k=2(p-1)(p-2)-1. Inequality (1) implies d=1 (otherwise k>p(p-2)>p(p-1)/2) and q>=p-2 (since 2pq>2p^2-6p+3). For q>=6, t_4(q)-(q+2)(q+1)=q^2(q-6)+4q-4>0. Hence q*t_4(q)>(q+2)*t_3(q+2), and t_4(q)>t_3(q+2). It follows that P_j(q)+1>=P_4(q)+1>P_3(q+2)+1>=P_3(p)+1, impossible. For q=4,5 the only candidates have (p,q)=(5,4),(6,4),(6,5),(7,5). Respectively P_3(p)+1 is 2760,9360,9360,24780. The increasing q=4 sequence for j=4,5,6,7,8 is 1520,3480,6888,12320,20448; q=5 has j=4 value 21450 and j=5 value 154000. These values (or direct recurrence) exclude the four candidates. The diagnostic script recomputes the relevant values exactly and checks the crossings. Thus D>=3 for i>=3, including q=4.

**Theorem C2.** Both k and l are composite in every collision, including i=2. First assume D=1. If P_3=1 then k<2Q_3<=2q<=2p-2, forcing k=2p-3, Q_3=q=p-1, which is impossible because Q_3 divides k=2q-1. If Q_3=1 then k<2P_3<=2p, so i=2 (t_3(p)>p), and P_3>=p-1; as P_3 divides p, it must equal p. Thus d=1 and p divides l. The preceding gap-transport packet, section B1, proves this impossible for every cubic-family collision. For clarity, write l=pz, z positive odd; qz(pz+1)=(2p-3)(2p-2)<4p^2, so 4<=qz<2p and qz=6 mod p. Only qz=6,p+6 are possible. In the first case q=6,z=1 forces p=4; in the second (4-z)p=11+6z gives z=1 with 3p=17 or z=3 with p=29 and 3q=35. All impossible. Consequently both P_3,Q_3 exceed 1 when D=1. If k is prime then D=1, because u>=3 rules out D=k. But Q_3 divides k and Q_3<=q<p<k, forcing Q_3=1. If l is prime then D=1 (k<l) and P_3<=p<l, forcing P_3=1. Contradictions prove the claim.

**Theorem C3 (effective bounded D for i>=3).** Every collision with i>=3 satisfies p<128D^7 and N<2^37*D^39. For i>=4, p>=5 gives t_4(p)>=(32/125)*p^3+1, so k>p^3/2. Combining with (1) gives p<4D^2. For i=3, N<4p^5. Also t_j(q)>=t_4(q)>=(9/64)*q^3 for q>=4; N=2q*t_j*(2t_j-1)>=2q*t_j^2, giving (81/2048)*q^7<=N. Hence q<2p^(5/7), since 8192/81<2^7. For p>=6, k>=p^2, so p<2D^2*q<4D^2*p^(5/7), i.e. p<128D^7. The bound is automatic for p=5. Finally k<2D^2*p^2 implies k+1<=2D^2*p^2, hence N<4D^4*p^5<2^37*D^39. For i=3 there is the further necessary congruence (2p-3)^2=3 modulo D, since 2k=(2p-3)^2-3. In particular v_3(D)<=1 (a square divisible by 3 is divisible by 9), and each prime ell|D other than 3 has 3 as a nonzero square modulo ell.

`check_D.py` is a complete bounded-D scan for i>=3. For i=3 use the explicit p bound, omit D only when 3 is not a square modulo D, and impose D|k. For i>=4 enumerate p<4D^2 and all indices until k>=2D^2*p*(p-1), which violates (1). For each first row, enumerate q from max(4,floor(k/(2D^2*p))+1) to p-1, stopping at the first P_(i+1)(q)+1>N by monotonicity. Impose (1) with d and q|N. Determine l from the integer square test on 1+4N/q, impose l>k odd and gcd(k,l)=D, then check the increasing recurrence. Actual run `python3 check_D.py --max-D 9`: D_values=5, i3_residue_excluded_D=3, first_rows=93440, q_candidates=15841, divisible_candidates=527, balanced_candidates=0, inequality_diagnostics=1997, collisions=0, PASS. Thus i>=3 implies D>=11. This is not a global bound or exclusion for i=2.

## D. Bounded D in the cubic branch

**Theorem D1.** For i=2, p<210D^10*q^5. Indeed let B=P/P_3. From k<2D^2*P_3*Q_3 and p/k<=5/7 obtain B<(10/7)*D^2*Q_3/d. Section B1 of the prior gap-transport packet establishes p<34d^3*B^5 without extra assumptions. Therefore p<34*(10/7)^5*D^10*Q_3^5/d^2<210D^10*q^5.

If i=2 and j>=9, then q<2^21*D^15 and p<2^113*D^85. For q>=6, the recurrence gives t_j(q)>=(q-3)^(j-1)>=(q/2)^8, so N>=q^17/2^15. The cubic value satisfies N<4p^3<4*210^3*D^30*q^15. Thus q^2<2^17*210^3*D^30<2^41*D^30, giving the stated bound on q. For q=4,5 it is automatic. Substitution into D1 (210<256) gives the p bound. In particular N<2^341*D^255. This proves effective bounded-D finiteness in the cubic branch except the six fixed pairs (2,j), j=3..8. Previous effective-degree packet already excludes j=5,8; the remaining j=3,4,6,7 are not resolved here. For each of these fixed pairs, the earlier Bilu--Tichy packet proves finiteness, but not an explicit bound. Combining C3 and D1 with that fixed-pair finiteness gives finiteness of ALL collisions for every fixed bound on D, without fixing W, E, parameters or indices. This last conclusion is not fully effective due to the four small coprime-degree pairs. No upper bound on D itself is proved.

## E. Remaining obstacle

The two bounded scans and the prime-quotient exclusion are strict partial results. Neither an absolute upper bound on D nor exclusion of all large D follows from them. The new constraints should be combined with the four-block structure of n, and with valuations of k and l at common primes; no claim of a full proof. No Lean run, submission, or complete novelty audit.
