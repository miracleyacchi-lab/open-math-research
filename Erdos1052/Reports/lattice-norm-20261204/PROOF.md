# Lattice-scale coefficient norm and effective source caps (2026-12-04)

Target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. Original H2 OPEN. Start ledger 8f3726e0ada58c24b669610cc33ef3c4b0a77155; saved exact H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623 checked. Simultaneous compression, adaptive alphabet and parallel concentration/recurrent path reports consulted. Paper proof, not official submission. This is a condensed version of the local full PROOF.md.

## Whole-source polynomial

Let beta=2 or5, gamma the other base. Complete disjoint ordinary-prime trees obey p_v+1=beta^h_v gamma^w_v prod(child labels), h_v,w_v>=0, h_v+w_v>=1, with full source equality c prod roots=beta^n+1, c>=1, sum h_v<=n. N vertices,L leaves. Any scale 1<=H<=n, represent h_v=j_v H+delta_v, j_v>=0, signed delta_v. R=sum|delta|+3sum w, E=sum max(0,-delta). Define f_v=beta^delta gamma^w X^j prod f_child-1, evaluated at beta^H equal to p_v. Degree is sum j in subtree, positive leading coefficient (constant subtree is the actual positive label). Deepest positive j vertex has constant -1, hence positive real root; ancestors of such a root take value -1 there and tend to positive infinity. Every nonconstant root polynomial therefore has positive real root. P=beta^E c prod f_root is integral: recursively E_v=max(0,-delta_v)+sum_child E_c, P_v=beta^max(0,delta_v) gamma^w X^j prod P_child-beta^E_v.

Choose one child at every internal vertex, partitioning forest into L paths of lengths l_i with sum N. Let G=prod(l_i+1), empty product1. Majorants u_v=beta^max(0,delta_v) gamma^w_v prod u_child+1 bound norm_1(f_v). Write A_v=u_v-1>=1. Exact cancellation gives prod u_root=(prod beta^max(0,delta) gamma^w) prod_v(1+1/A_v). Along each chosen path upwards A_parent>=A_child+1, so correction product<=l_i+1 by telescoping. Hence norm_1(P)<=c beta^R G, G<=(1+N/L)^L<=(N+1)^L for nonempty forest. This bounds long unary paths without paying factor2 at every vertex.

Write n=qH+r with nearest q>=1 and 2|r|<=H. Z=beta^max(0,-r)P-beta^(E+max(0,r))X^q-beta^(E+max(0,-r)) is an integral polynomial vanishing at beta^H. Nonzero: if any j>0 P has positive root and the other polynomial is positive there; otherwise P constant and q>=1. Every nonzero integral polynomial vanishing at integer x>=2 has l1 norm>=x+1, since sum of absolute lower coefficients>=x times absolute leading coefficient by evaluation. Therefore beta^H+1<=norm_1(Z)<=beta^(|r|+R)(cG+2). With ell_2(m)=floor(log2 m)+1, D=L ell_2(N+1)+ell_2(c+2), conclude strictly **H<2(R+D)**. No degree, root count or number of marked vertices cap; no resultant or irreducibility assumption. Requires full source equality, not just roots dividing source. Singleton Mersenne prime 2^31-1 at H=n=31,R=0,c=1 fails the equality and violates the bound if equality is dropped.

## Exact E and large lattice

Under exact E=(2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p, distinct ordinary primes outside2,5, both complete source forests obey sum own-base h<=n, N<=n+R/3. Direct c=2 for five source; binary c=5^v<=25, because 125|2^a+1 would force a=50 mod100 (ord_125(2)=100,2^50=-1,2^20!=1); both 41 and101 then divide source and 3 divides both successors, impossible unique ordinary supply. For H>=2 choose nearest j, R(H)=sum dist(h,HZ)+3sum w. Any leaf with w=delta=0 is beta^(jH)-1, j>=1. Binary primality forces jH prime, hence j=1, at most one such leaf; five-base case even impossible. All other leaves cost >=1 unit R. Thus L<=R+1 (five case L<=R/3). With c<=25 obtain

**H < 2R+2(R+1)ell_2(n+R+1)+10.**

For fixed 0<=theta<alpha<=1 and R<=C n^theta,H>=n^alpha, C nonnegative integer, j=floor(log2 n), this implies 2^((alpha-theta)j)<2(C+1)(j+8+ell_2(C+2)). Exponential eventually dominates; effective cap below. The class permits arbitrarily many lattice marks.

## Arbitrarily many lattice marks plus k independent exceptions

Choose 2<=B<=n, k exception vertices; all others h=j_v B+delta_v signed, j_v>=0. R0=sum_unexceptional |delta|+3sum_all w, N<=n+R0/3, L<=R0+k+1. Q=8(k+1),M=Q^k,D=L ell_2(N+1)+ell_2(c+2),U=1+R0+D. Then

**B<8MU OR B^2<8M^2(n+R0).**

B<2M trivial. Otherwise residue-box pigeonhole on h_i/B at exception vertices gives 1<=q<=M,J_i>=0, |q h_i/B-J_i|<1/Q. Write B=qH+s,0<=s<q,H>=2. Change unexceptional j'=qj,delta'=delta+j s; exception j'=J_i,delta'=h_i-J_i H. Since sum_unexceptional j +sum_exception J_i/q <=(n+R0)/B+k/(qQ), new residual obeys qR'<=M R0+kB/Q+M^2(n+R0)/B+Mk/Q. Apply H<2(R'+D) retaining OLD L. Then B-s<2q(R'+D), 2k/Q<1/4,s<M, hence (3/4)B<(5/4)M+2M(R0+D)+2M^2(n+R0)/B. In particular B<4MU+4M^2(n+R0)/B, yielding claimed split. If q|B, s=0 removes square term, B<4MU. k=0 uses stronger direct bound.

Fixed k>=1,R0<=C n^theta,B>=n^alpha, alpha>max(theta,1/2) gives n<2^j0. For j=floor(log2 n), U<=(C+k+1)n^theta(j+8+ell_2(C+2)), so either 2^((alpha-theta)j)<8M(C+k+1)(j+8+ell_2(C+2)) or 2^((2alpha-1)j)<8M^2(C+1). Delta=alpha-theta=p/b rational>0. Choose smallest integer j0>=ceil(2/Delta) with 2^(p j0)>=[A(j0+8+ell_2(C+2))]^b, A=8M(C+k+1) if k>0, A=2(C+1) if k=0. If k>0 also require 2^(u j0)>=[8M^2(C+1)]^v with u/v=2alpha-1>0. First condition persists because 2^Delta>1+Delta/2>=1+1/(j+8+ell_2(C+2)); second monotone. Thus n<2^j0. Growing k<=lambda log n/loglog n also bounded when alpha>max(theta,1/2)+lambda since M<=n^(lambda+o(1)),U<=n^(theta+o(1)). k0 only alpha>theta. No universal favorable lattice proved.

## Scope

Binary opposite charge sum w=X-v5(2^a+1); five source sum w=Y. Bounded X controls opposite charges but diffuse binary costs need not lie near a large lattice; unbounded X may have linear R0. Original H2 remains open. No unconditional a/e/X bound. Complementary modular theorem in MODULAR.md applies even when mixed heights unbounded. See verify.py, independent.py and regression records; first full verify run completed, second timed out, independent symbolic controls completed. Local Lean unavailable; arithmetic-only module not a proof of forest theorem. No official submission/assignment change.
