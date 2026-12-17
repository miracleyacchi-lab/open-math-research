# Crystal components: prime-power square lifts, reduced gap factorization, and bounded common recurrence gcd

Date: 2026-12-17 JST. Status: unconditional partial paper theorems and an exact complete bounded-H exclusion in the sparse first-index branch. Not a solution of the original conjecture; no Lean run, official submission, or priority claim. Original problem: Abrate, Barbero, Cerruti, Murru, The Biharmonic mean, https://arxiv.org/abs/1601.03081. The parent https://lefttosolve.com/p/Arxiv.1601.03081.crystals_components_unique was retrieved in this turn and lists R3.H1 and R3.H2 proved, R3.H3 open. Prior notes: ../2026-12-17-cross-gap/PROOF.md (b2a8e7abd1548ac4d89da28c1c3c02d9e28366e2), ../2026-12-17-transport-matrix/PROOF.md, and the fixed-index finiteness theorem in ../2026-12-17-bilu-tichy-gcd/PROOF.md (also a geometric proof in ../2026-12-17-2adic-genus/PROOF.md). No exhaustive literature-deduplication claim.

## 1. Setup and exact common divisor

Let t_0=0,t_1=1,t_(i+1)(p)=(p-2)t_i-t_(i-1)+1, P_i(p)=2p*t_i*(2t_i-1)-1. By the Vieta classification and strict monotonicity, a distinct collision has p>q>=4, j>i>=2, n=P_i(p)=P_j(q). The isolated crystal 35 has no collision. Write k=2t_i(p)-1, l=2t_j(q)-1, N=n+1, S=p(k+1), U=q(l+1); then N=kS=lU=p*k*(k+1)=q*l*(l+1). Let D=gcd(k,l), u=k/D,v=l/D, G=gcd(S,U), H=gcd(t_i(p),t_j(q))=gcd(k+1,l+1)/2, d=gcd(p,q). Thus u,v are coprime odd positive integers, v>u, S=Gv,U=Gu. Since both sums divide N, the two components of each pair are coprime. The preceding four-block proof gives (a,b)=(xy,XY), (c,e)=(xY,Xy), with x,X,y,Y positive pairwise coprime odd integers, X>x,Y>y. Exchanging the second pair does not affect its sum or shifted product. Define w=X-x,z=Y-y.

Put K=(k+1)/(2H), L=(l+1)/(2H), gcd(K,L)=1. Then G=2Hr with r=gcd(pK,qL), hence d|r and r|lcm(p,q). The latter follows prime by prime because at least one of K,L is a unit at each prime.

Let M=gcd((a+1)(b+1),(c+1)(e+1)). Each shifted product is N plus its sum, so
M=G*gcd(v(k+1),u(l+1))=G*gcd(k+1,l+1)=2GH=4H^2*r.
For the middle equality, the gcd on the left is coprime to u and v: u|k, v|l, gcd(u,v)=1. Thus a prime dividing that gcd contributes the minimum of its valuations in k+1 and l+1; conversely every divisor common to k+1 and l+1 divides both products.

## 2. Exact sign factorization and prime-power lift

Set A0=(X+x)/2,B0=(X-x)/2,C0=(Y+y)/2,E0=(Y-y)/2. The pairs A0,B0 and C0,E0 are coprime. Write g1=gcd(B0,C0), g2=gcd(A0,E0). They are coprime and gcd(A0*C0,B0*E0)=g1*g2 by prime valuations. Since S=2(A0*C0+B0*E0), U=2(A0*C0-B0*E0), it follows that G=2*g1*g2 or 4*g1*g2; the latter occurs precisely if A0*C0 and B0*E0 divided by their gcd are both odd, in which case the two resulting sums have unequal 2-adic valuations. For genuine collision data, v_2(S)=v_2(U)=v_2(N), since k,l are odd. Therefore G=2*g1*g2. In particular H|g1*g2. Set h1=gcd(H,g1), h2=gcd(H,g2), r1=g1/h1,r2=g2/h2. Then H=h1*h2, r=r1*r2.

**Theorem A.** 2*h1^2*r1 divides w, and 2*h2^2*r2 divides z.

Proof for odd prime powers: an odd prime ell dividing G is prime to n. Since S|N and U|N, in each pair exactly one component is -1 modulo ell and the other is +1: their sum is 0 and their product is -1 modulo ell. If ell|g1 then X=x and Y=-y modulo ell; the negative components in the two pairs share a y-coordinate (either a,e or b,c). Their shifts by 1 are both divisible by ell^v_ell(M), since the other shift in each pair is a unit. Subtract these two shifted components and cancel the common odd-factor coordinate, a unit modulo ell, to see ell^v_ell(M)|X-x. If ell|g2 the same argument gives ell^v_ell(M)|Y-y. The exact formula M=4H^2*r and disjointness of g1,g2 give the required odd prime powers.

For 2, if v_2(G)=1, g1,g2,h1,h2,r1,r2 are all odd; both gaps are even. Otherwise v_2(G)>=2. Since n=N-1=3 modulo 4, each pair has precisely one component equal to -1 modulo 4, and the other shifted component has 2-adic valuation 1. The former shifts are both divisible by 2^(v_2(M)-1). Exactly one of g1,g2 is even; if g1 is even then X=x and Y=-y modulo 4, so the two high-valuation shifts share the y-coordinate and their difference is the gap w times an odd integer. Hence v_2(w)>=v_2(M)-1=1+2v_2(h1)+v_2(r1). The case g2 even gives the same bound on z. This proves the theorem including the 2-adic part.

Consequently w=2*h1^2*r1*A, z=2*h2^2*r2*B for positive integers A,B. In particular 4H^2|wz, and if R(s) denotes the square root of the largest square divisor of positive integer s, H|R(w)*R(z).

## 3. Exact factorization of the reduced parameter gap

J=G^2-pqD^2=pq*(D(u+v)+1)/(uv)>0 by multiplying Gv=p(Du+1), Gu=q(Dv+1). These equations also give Jv=p(G+qD), Ju=q(G+pD), and J(v-u)=(p-q)G.

Since d|r|lcm(p,q), both G^2/r=4H^2*r and pqD^2/r are integers divisible by d. Thus J=d*r*J0 for a positive integer J0. Now S-U=wz=M*A*B and S-U=G*(v-u)=G^2*(p-q)/J. Dividing gives the exact identity

 A*B*J0=(p-q)/d.     (1)

This refines the determinant constraint by resolving the residual factor into the two cross-block gaps. All statements hold even for q=4 and for unit cross blocks.

Also S/U>sqrt(p/q), because p/q=(S/U)^2*(N+U)/(N+S). Hence
 S-U>S*(1-sqrt(q/p))=S*(p-q)/(p+sqrt(pq)).
Using (1), S-U=4H^2*r*A*B<=4H^2*r*(p-q)/(d*J0). Cancel the positive difference p-q to obtain

 k+1 < 4H^2*(r/d)*(1+sqrt(q/p))/J0 < 8H^2*p*q/d^2.    (2)

Thus H^2 > d^2*(k+1)/(8pq). No absolute upper bound on H is inferred.

## 4. Effective bounded-H theorem for i>=3, including q=4

The recurrence gives (p-3)^(i-1)<=t_i(p)<=p^(i-1), and t_i(p)>=i(i+1)/2 for p>=4, by the difference recurrence and induction.

If i>=4 and p>=6, k+1>=t_i(p)>=(p/2)^3. By (2) and q<p, p<64H^2. This bound is automatic for p=5.

If i=3, then k+1=2(p-1)(p-2) and N<4p^5. Since j>=4, N=2q*t_j(q)*(2t_j(q)-1)>=2q*(q-3)^6>=2(q-3)^7, so q<3+2^(1/7)*p^(5/7). For p>=32, p^(5/7)>10 and 2^(1/7)<6/5; hence q<(3/2)*p^(5/7). Also k+1>=(9/5)*p^2 since (31/32)*(30/32)>9/10. Combining with (2) gives p^(2/7)<(20/3)*H^2<7H^2, or p^2<(7H^2)^7.

Therefore for any specified H<=B every i>=3 collision has p<=max(31,64B^2-1,isqrt((7B^2)^7-1)). All indices are effectively bounded by (2), the exponential recurrence lower bound for i, and t_j(q)>=j(j+1)/2 for j once N is bounded.

### Complete scan

The attached scan_H.py enumerates every p in this cap and each i>=3 until k+1>=8B^2*p*(p-1); for i>=4 use p<64B^2. A necessary lower q is max(4,floor((k+1)/(8B^2*p))+1). The upper q is determined exactly by monotonicity and N>=P_(i+1)(q)+1. For every such q, test q|N and the stronger inequality with d=gcd(p,q); the discriminant 1+4N/q must be a square and recover an odd l>k. Check H and the second recurrence to its first crossing. There is no arbitrary n/index/q cutoff.

Actual local run: python scan_H.py --max-H 2
{'max_H': 2, 'pcap': 116159, 'first_rows': 116173, 'nonempty_intervals': 16449, 'q_candidates': 1422858, 'divisible': 27238, 'balanced': 0, 'H_candidates': 0, 'hits': 0}
Hence every collision with i>=3 satisfies H>=3. In particular, two squarefree cross-gap halves (w/2 and z/2) are impossible for i>=3; indeed they force H=1. More generally H|R(w/2)*R(z/2) by Theorem A.

## 5. Cubic branch: a second factor-transport inequality

Assume i=2, k=2p-3, t_2(p)=p-1. Let a0=(p-1)/H, b0=t_j(q)/H, so gcd(a0,b0)=1. From p*a0*k=q*b0*l follows a0|q*l. Put g=gcd(a0,q), c0=H*g, V=a0/g. Then V|l, p=c0*V+1, and c0<=H*q/d (since a0 is coprime to p, g divides q/d). Write l=V*z0, with z0 positive odd. The balance gives

 2c0(c0*V+1)(2c0*V-1)=q*z0*(V*z0+1).

Expanding and reducing modulo V yields the positive integer h=(q*z0+2c0)/V and q*z0^2=4c0^3*V+2c0^2-h. Set C=h*z0-4c0^3, so
 C*V=2c0^2+2c0*z0-h.     (3)

If C=0 then h=2c0^2+2c0*z0, hence z0(c0+z0)=2c0^2, giving z0=c0 and q=4c0*V-2=4p-6>p, a contradiction.
If C<0 then V<h<=h*z0<4c0^3.
If C>0 then V<2c0^2+2c0*z0 and q>=4 implies z0^2<(3/2)*c0^3*V. Thus V<2c0^2+4c0^(5/2)*sqrt(V). For V>=4c0^2 this gives V<64c0^5; for smaller V it is automatic. Consequently in all cases

 p<65c0^6<=65H^6*(q/d)^6.     (4)

In particular bounded H and bounded reduced denominator q/d imply effective parameter bounds in the cubic case. Moreover for i=2,j>=10,q>=6, N>=q^19/2^17 from t_j(q)>=(q/2)^9; also N<4p^3<4*65^3*H^18*q^18 by (4). Thus q<2^19*65^3*H^18, also automatic for q=4,5. Substituting into (4) gives an effective p bound, then all indices are bounded. For i=2 and j=3..9 this argument alone does not give an effective bound. The preceding fixed-index Bilu--Tichy finiteness theorem proves finiteness for each of those seven pairs. Combining it with the present results, every bounded-H region has finitely many collisions (not a fully effective result for the seven fixed pairs). A hypothetical infinite family of distinct collisions must have H tending to infinity in the sense that each bounded-H subset is finite, and the product R(w/2)*R(z/2) must likewise tend to infinity.

## 6. Executed diagnostics and limitations

Actual local executions in this turn:
- check.py: four_block_cases=595278, equal_v2=493530, weaker_balanced_cases=16, lift_checks=10, max_H=3, crystal_hits=0; arbitrary integer balanced quotient cases=148384, nontrivial_defect_cases=137819, PASS. The first part verifies sign decomposition on arbitrary small pairwise-coprime blocks, then M on data with S|N,U|N and odd k,l; the square-lift tests further require 2H|G, which follows from integral crystal parameters but not from the weaker sum-divisibility alone. An initial diagnostic failed precisely because that last assumption was omitted from the weaker test, and was corrected. The second part verifies the determinant identity on synthetic exact balanced quotient data, not actual crystal counterexamples.
- check_cubic.py: max_p=20000, balanced_cases=61, positive C cases=61, PASS. This is a finite diagnostic of (3),(4) on balanced quotient data; not a general exclusion.
- scan_H.py --max-H 2: complete exclusion for i>=3 as in section 4.

All results are paper proofs and exact finite checks, not Lean verification. The i=2 small fixed-index cases are not declared solved by finiteness; the general unbounded-H region remains open. The square lift is useful structural information but does not itself provide an upper bound on H. No official submission or complete priority audit.
