# Actual all-ranks global families for rational row ratio q+p/L
2027-01-02 JST. Both literal adjacent critical ranks, and arbitrary-A perfect family. Uses actual local theorem RATIONAL-FRACTION-MIXED-BLOCK.md SHA 4c3f714b18046f7326e79357d77e7ced501d9a4bdd1c5f1a9ce07a4947800c6a (q>=p(L−p)); for endpoint fractions min(p,L−p)=1 also RECIPROCAL-END-FRACTION-UNRESTRICTED.md SHA 5851b694e4ff20a337bcf58bcc889013b035c6fa74f90609df17c538279273a3. Peer pending except reciprocal base independently accepted. No universal all-aspect claim.

Let q>=1,L>=2,1<=p<L,gcd(p,L)=1, m=qL+p, assume q>=p(L−p), or min(p,L−p)=1 by endpoint extension. Local usable rank statement: m physical selected ordinary labels over L actual last coordinates, source augmented owner width s=a+1>=L, target row r, maximal rank min(ms,Lr) (witness row count floor/ceil<=b), using actual intrinsic owner chart relabel and physical last movement. For any smaller last block size l<L, choose p'=floor(p l/L) for independent-side capacity, ceil(p l/L) for spanning-side capacity. Then p'<=p, l−p'<=L−p. If 0<p'<l, local theorem also applies to q+p'/l (either q>=p'(l−p') or original endpoint implies new endpoint). If p'=0 or l, use ordinary coordinate groups q or q+1 owners per axis. Each local block may use its own rank witness, all nonempty opens intersect common original row tuples/owner rates (last projections fixed per block after choosing its pattern). An independent larger local list can omit owner labels; witness for retained subset can temporarily designate other physical source labels as dummy omitted owners, not used in subset columns, then fix actual projection patterns of all genuine retained labels; row subkernel rank doesn't depend on dummy last projections. Hence no need to add extra physical owners globally.

## Nonperfect (2,2) both critical ranks including m even
Choose integer u>=2 in an arithmetic progression as follows. For m odd solve 2L u≡3 mod m (gcd(2L,m)=1). For m even, L odd, solve 2L^2 u≡3L+1 mod m (gcd=2, RHS even). Define
 a=Lu−1, b=(m+L)u−2, t=(m+2L)u−3=b+a,
 K=floor(L t/m), c=t+K, delta=L t−m K.
By construction delta=0 for m odd, 1 for m even. All chosen populations t or t−1 satisfy actual core hypotheses: a−1>=0,a<b,b<t<=min(c,2b); all local witness row counts at most (q+1)Lu<=b because p u>=2; selected owner block size<=b; s'≥L. Target last quotient K or K+1 positive.

Affine tangent width S=b+c+1, N=4bc. At balanced upper split row r=b−a=m u−1, s=Lu. Identity
 N−2tS=2(rK−ts)=−2(u delta+K)<0.
Also 2(u delta+K)<S since equivalently 2u delta+K<b+t+1 and K<=t, b>2u. Thus literal critical ranks R_-=2t−1,R_+=2t.

Upper use both populations t. Target r/s=(m u−1)/(Lu)<m/L. Partition K actual last axes into groups of L and possible final l<L. Allocate m owners per full group, ql+ceil(p l/L) per last group. Total owner count ceil(mK/L)<=t. Each local group actually spans because its owner/last ratio>=m/L>r/s. Any unused owners get arbitrary projections in existing axes; all K axes span, actual source last lifts independent as t<=c. Both directional augmented lists full. Actual source core-kernel derivative subspaces surject true opposite split cokernels, finite split Schur yields upper.

Lower use populations t and t−1. High→low row r'=mu,s'=Lu,K'=K+1, source t labels. Partition K' axes as earlier, use m owners per full block and ql+floor(p l/L) per last; independent local lists by owner/last ratio<=m/L=r'/s'. Capacity floor(m(K+1)/L)>=t since m−delta>=L. Omit surplus labels to leave exactly t. True source last projection rank at least1 (some assigned nonzero axis) suffices for independent lifts because target last-span dimension t−1. Reverse low→high row r'=mu−1,s'=Lu−1,K'=K, source t−1. Here r'/s'>=m/L (since m>=L), and same floor capacity floor(mK/L)=t if delta0, t−1 if delta1. Omit at most1 label. True source last lifts possible since target last-span dim t. Both actual augmented lists independent, full split kernel exactly own core kernels, induced physical derivative globally injective. Finite Schur yields lower. Terracini/subset/append all ranks.

Aspect fixed q,p,L as u→∞ is 1+2/(q+p/L)=1+2L/m. This includes m even and both critical ranks, not just perfect shapes.

## Perfect arbitrary A (including A=2)
Choose integer A>=2 and u sufficiently large satisfying congruence 2L u≡2(A−1) modm (solvable gcd(2L,m)<=2), and ensuring a>=L−1 and (q+1)(a+1)<=b. Define
 a=Lu−A+1, r=mu, b=r+a=(m+L)u−A+1,
 t=b+a=(m+2L)u−2A+2, K=L t/m, c=t+K.
Here t multiple m, K multiple L, and s=a+1=Lu−A+2<=Lu gives r/s>=m/L. Actual perfect tangent width S=A+b+c−1, ambient N=2A bc; identity rK=t(a+A−1) gives tS=2bc, perfect R=A t.

Split literal A-axis into A actual coordinate slots, t points in each. For each prescribed cyclic source→target edge, target core quotient dimension rK and source augmented t(a+1) columns. Partition K axes into K/L local blocks m owners each, all independent by r/s>=m/L, true source last lifts possible. Remaining A−2 slots supply disjoint physical pure radial marks, choose them successively to fill missing quotient complement since t(a+1)+(A−2)t=rK. All actual incoming radial columns independent; true source kernel derivative is iso onto target split coker modulo all incoming. Nonempty intrinsic directional rank opens intersect same original core tuples and physical per-owner cyclic rates. Each original owner moves split coordinate only into its unique cyclic successor. Actual derivative from full split kernel to full split coker cyclic permutation of isos; finite Schur perfect. Terracini and subset/append all ranks.

This covers arbitrary A and every local supported rational aspect, m even included. No assertion for unsupported q<p(L-p) interior fractions p,h>1, or arbitrary widths not meeting arithmetic. No Lean.
