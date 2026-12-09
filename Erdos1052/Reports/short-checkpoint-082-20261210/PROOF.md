# Short-checkpoint effective finiteness at exponent 41/500

2026-12-10 JST. Paper-level mathematical conditional theorem, exact finite arithmetic regression; original H2 OPEN. Start main d42559f32591d91a4ac2bdc6ca3fe4dbbb540198; latest observed before publication ae9153e45788ae26af7e6153843307763c607558. Starting ledger SHA 34aa64fc96a44b1b44f0dacb3213cc4c06495be1. Both e parities and all original H2 premises retained. No assumption added to the original target.

## 1. Statement and inherited framework

Use exact E, binary and five forests, X,Y, prefix k,Q=2^k+d, positive odd d, g=d/2^k in (0,1), and bottom-up ordering as in ../short-checkpoint-04-20261210/PROOF.md and ../exceptional-defect-checkpoints-20261209/PROOF.md. A binary row consumes old divisor B of Q, inserts p=2^h B-1, and updates d to 2^h d-Q/B. Pure unary means B is a single existing prime root and no odd charge is spent; pure leaf means B=1. All inserted labels are distinct ordinary primes. Terminal k=a,d=1. Set alpha=41/500=.082; GOOD means d<=D*2^(alpha*k), D>=1 integer, equivalently d^500<=D^500*2^(41*k). J_adj counts adjacent pairs of bad prefixes, including the empty prefix if bad, counting overlapping pairs. For every D,J0 fixed there is a computable A(D,J0) with a<=A(D,J0) for every exact E admitting an order with J_adj<=J0. No upper bound on number or height of isolated bad prefixes, or on X, e, leaves, forest width or prime sizes is imposed. The only additional premise relative to E is bounded J_adj at this envelope; its universal truth is NOT proved. This strengthens the .04 result.

Use K=10^7*(1+ceil(log2 D)), d0=ceil(log2(2D)), rho=1-alpha=459/500, b=.082001, l=.396614. Terminating decimals are exact rational numbers. At k>=K we have log2 D,d0<=k/10^7. Inherited finite-jump lemma for at most two rows between good endpoints k,k' gives rho*k'<=4k+9+d0, so k'<4.36k and d'<2^(.358k). At any good checkpoint z=log2 d<=bk. Any new label p within the block satisfies p>2^k/d since g_next>0 and g-g_next=(1+g)/(p+1), g decreasing. Thus if p=2^h B-1, h+log2 B>k-z. Independent rows may be reordered: positivity at intermediate states follows from the endpoint and the multiplicative factors p/(p+1), and availability and distinctness are unchanged.

No pure leaf occurs in a late block of at most two rows. This follows already from the .04 report's proof with b=.082001 and generic endpoint exponent .358 (not from monotonicity of its .04 theorem). For clarity: a surviving leaf ell=2^h-1 has h>(1-b)k and d'>=2^(h-1)-1 by reduction modulo ell, impossible. If first leaf is consumed by second row, write H=2^h,J=2^j and further old consumption c|Q. Then d1=Hd-Q, d2=Jd1-Q/c. The positive d1+d is divisible by 2^min(h,k), so d1>=2^((1-b)k-1)>d2. Consequently Jc<2Q/d1<2^(bk+3). The positive c*d2+(Jc+1)d=HJcd-(Jc+1)2^k is divisible by 2^min(h+j,k) and smaller than 2^((b+.358)k+6), contradiction.

## 2. Independent two-row block: new all-cofactor elimination

Q=Cqr=2^k+d, H=2^h,J=2^j, inserted p=Hq-1,s=Jr-1. Take q,r distinct old prime roots. Write x=log2 q,y=log2 r,z=log2 d,t=log2 d2, k'=k+h+j. The two orders give the same d2. In the q-first order,
 d1=Hd-Cr, d2=HJd-C(Hq+Jr-1).
 E=Jd-Cq satisfies E*d1=C*2^k+d*d2, hence E>0.
 q*d2+E=0 mod 2^min(h,k);
 qr*d2-d=0 mod 2^min(h,j,k);
 d2=C mod min(H,J).
Here x+y<k+1, h>k-x-z, j>k-y-z.

Inherit sorted-endpoint estimate R from .04 §3.1, with rho=.918:
 if p<=s, k'<=4k-2x-y+8; if s<=p, interchange x,y.
Indeed, if g2>g0/2 then rho*k'<k+d0 and the claim follows from x+y<k+1. Otherwise the sum of the two decrements is <=4/(p+1), giving h+x<=k+3 in p<=s order. If g2<=g1/2, the second decrement gives j+y<=k+h+2. Else rho*k'<k+h+d0<=2k-x+3+d0 and 4k-2x-y+8>3k-x+7; rho*(3k-x+7)>2k-x+3+d0 for k>=K. Thus R holds. Throughout, t<=b*k'. We now show d2<min(H,J) without needing a lower bound on x,y.

Rename old roots so x<=y. Then R gives t<=b*(4k-2x-y+8) in EITHER sorted order.

Cancellation lemma for m=min(h,k): if z<m-1 and x+t<m-1, positivity and congruence q*d1+d=0 mod 2^m imply d1>=2^(m-x-1), and q*d2+E>=2^m implies E>2^(m-1). Since d*d2<2^k (use z<=bk,t<=4bk+8b), E=(C*2^k+d*d2)/d1<2^(2k-y-m+3). Hence
 2m<2k-y+4, y<2x+2z+4,
using m>=k-x-z. Also E<2^(k+x+z-y+3), so Jd=E+Cq<2^(k+x+z-y+4), giving j<k+x-y+4.

Case I: y<=.66k, x>=.1k.
 min(h,j)>(1-b)k-y. Its lower bound minus R upper bound for t is >= [1-5b+.2b-(1-b)*.66]*k-8b, positive by exact margin .00051586.

Case II: x<.1k, y<=.5k.
 The difference is >=(1-5b-.5)k-8b>0.

Case III: x<.1k, .5k<y<=.66k.
 Here m>=(1-b)k-x, and x+t<=.1k+4bk+8b < m-1. Also z<m-1. The cancellation lemma implies y<.2k+2bk+4<.5k, contradiction.

Case IV: y>.66k.
 Since x<k+1-y, m>=y-z-1 and
 x+t<=(1+2b)k-(1-b)y+1+6b.
 The gap m-(x+t)>=[(2-b)*.66-1-3b]*k-2-6b>1, and z<m-1. Cancellation gives y<2x+2z+4 and therefore y<Y*k+2 where Y=2*(1+b)/3=.721334. Also j<k+x-y+4.
 If p<=s sorted, then when g2<=g0/2 we have h+x<=k+3, hence k'<3k-y+7. When g2>g0/2 the same bound follows directly from rho*k'<k+d0 and y<k+1. If s<=p sorted, R gives k'<=4k-2y-x+8.
 In first case subtract upper t<=b*(3k-y+7) from (1-b)k-y: gap >=[1-4b-(1-b)*Y]*k-2*(1-b)-7b.
 In second case use x>y/2-z-2 to bound gap >[1-5b-b^2-(1-2.5b)*Y]*k-2*(1-2.5b)-10b.
 Both coefficients are exactly .009812109334. Thus d2<min(H,J) in every case.

NEW large cofactor case: d2=C mod min(H,J). If C>=min(H,J), relabel so J=min(H,J) (no requirement x<=y in this step). Write C=d2+uJ, u>=1. Positive q*d2+E=J(d-uq) is divisible by 2^m, m=min(h,k). Thus q<d, x<z, and m<=j+z. As j<=log2 C<k+1-x-y, m>=k-x-z, we get y<2z+1. Consequently x+y+t<7bk+1+8b and min(h,j,k)>=k-z-max(x,y)>k-3bk-1. Because 1-10b>0 with the indicated constants, |qr*d2-d|<2^min(h,j,k). Congruence forces qr*d2=d, contradicting gcd(Q,d)=1 and qr|Q.

If C<min(H,J), congruence gives C=d2; since C divides Q'=2^k'+d2 and is odd, C=d2=1. Above cases show max(x,y)<Y*k+2 (or <=.66k); hence h,j>2 at k>=K. Both actual inserted primes are >3 and 3 mod4. Their product would be 2^k'+1. Odd k' forces a factor 3, even k' forces every odd prime divisor to be 1 mod4 by the square root of -1, contradiction. Thus ALL independent pure-unary pairs are impossible between late .082-good endpoints, regardless of root balance, cofactor size, width and intermediate defect.

## 3. New sharper same-root eligibility

One or two consecutive pure unary rows on one root q: write A0=Q/q, x=log2 q,z=log2 d, h first height, j second height (j=0 for one row), S=h+j,U=2^S, B=1 for one row or B=2^j+1 otherwise. Then
 q'=Uq-B, d'=Ud-BA0,
 q*d'+Bd=Uqd-B*2^k>0.
Suppose x<=l*k, l=.396614. A0>2^(k-x) and d'<2^(.358k)<A0. Intermediate d1=2^h d-A0 (equal to d' for one row) satisfies d1<A0: in two-row case 2^j d1=A0+d'<2A0. Thus 2^h d=A0+d1<2A0<2^(k+2-x), giving h+z<k+2-x.

If S<=k, the positive displayed expression is divisible by U, so Q<=q*d^2+q^2*d*d'/B. Crucial improvement: log2 B>=j and log2 d'<=b*(k+h+j), giving log2(d'/B)<=b*(k+h). The second term has log2 at most
 2x+z+b*(k+h)<(2-b)x+(1-b)z+2bk+2b
 <=[(2-b)*l+3b-b^2]*k+2b.
This coefficient is 1-3181723/200000000000, strictly below 1. First term <=2^((l+2b)k). Their sum is <2^k at k>=K, contradiction.

If S>k, q*d'+Bd is a positive multiple of 2^k. For one row its bound 2^((l+.358)k)+2^(bk) is too small. For two rows m=min(h,k)>=k-x-z>z+1; q*d1+d is a positive multiple of 2^m, so d1>=2^(k-2x-z-1). From 2^j d1=A0+d'<2A0 we get j<x+z+3; therefore Bd<2^(x+2z+4). Again q*d'+Bd<2^((l+.358)k)+2^((l+2b)k+4)<2^k. This proves x>l*k in both cases without bounding the intermediate defect.

No switching: take consecutive late pure good-to-good blocks of <=2 rows updating different roots q,r. The first block has x>l*k and end k'>=k+h>(2-b)k-x. The unchanged second root has y>l*k'. Hence
 x+y>l*(3-b-l)*k=(1+1659039/100000000000)*k>k+1,
contradicting qr|Q. This excludes arbitrary switching, not only bounded defect or balanced two-root patterns.

## 4. Explicit global cap

Inherit counting and one-ray interval proofs from .04 report §§5-6, now with rho=459/500. For every D,J0 fixed, first .082-good is also .15-good and occurs within J0+1 rows; inherited first-good Matveev bound with J=J0+1 gives X<X_* = max(2D,4A_M^2), Y<3X_* where A_M is the explicit function in .04 §6 / exceptional-defect-checkpoints §3. Long blocks (>=3 rows) count <=J0, total rows <=3J0. Early short blocks count <=K and total rows <=2K. Late short blocks introduce no pure leaf by §1. Other leaves spend at least one X charge. Hence L2<=L_*=4J0+1+2K+X_*. Mark all long or early blocks and blocks containing nonpure rows or merges: their number <=B_*=J0+K+X_*+L_*, each length <=J0+2. Nonexceptional blocks pure unary on a single root, and no switching between consecutive such blocks by §§2-3.

With C0=ceil(log2(4 max(1,J0+2))), set
 V(s)=ceil((2^(J0+2)*(s+C0)-C0+d0)/rho).
 P(s)=s+(s+2)*2^(s+1)*(2^(s+1)+2).
 U(s)=ceil((P(s)+s+4+d0)/rho).
The inherited finite-jump lemma bounds each exceptional block by V; the inherited single-ray interval bound applies to an arbitrary finite pure stretch from exponent s to a good endpoint, with no intermediate envelope. Its proof uses the unique predecessor of positive odd defect states <= cofactor, affine permutation modulo the first prime to bound repeated cycles, and monotone growth of d-cofactor after crossing. All those arguments hold unchanged for arbitrary 0<alpha<1, replacing the final division by rho. These monotone functions dominate identity. Explicit cap:
 a<= U((V composed U) iterated B_* times at V(3X_*)).
Thus along any a-divergent E family, min_order J_adj(D,.082)->infinity for every fixed integer D>=1. The .075 and .08 criteria follow by monotonicity. No claim the universal J_adj bound is proved. The strengthened local elimination includes arbitrary odd charge and works with fixed finite repeated-base alphabets when the inherited Matveev bound is applied; no global bound on the repeated-base alphabet. No solution of unrestricted bounded-X, unbounded-X, or original H2.

## 5. Exact arithmetic verification and limitations

24 rational margins (minimum 3181723/200000000000), 51568 independent-update identity controls, 48909 positive independent profiles, 425 genuine distinct-prime local independent fixtures, 78 low-final-defect modulus fixtures including 77 large-cofactor cases, 1 cancellation-gap fixture, 16000 same-root identity controls, 9151 cofactor inequality checks, 44979 same-root height controls, 96 plus-power parity controls. Counts overlap; not full E or H2 witnesses. Python standard-library checker executed twice, byte-identical stdout. Source SHA256 9ccd288047ea28c56b3c11cae8bc618123488ca241744fa82d72de602b8c8335; log SHA256 b0536250c06f51207ec2917c2f5e433d2ffd64c0e75a9a318e69ec81b7a50b77. The all-size result is mathematical §§1-4, not an inference from finite tests. The Matveev and finite-jump dependencies are inherited, not newly certified. No Lean module added; no new kernel check, axiom result or official checker verdict; no official submission, lease or old-fork change. No worldwide novelty claim, no completion percentage.

Dependencies: ../short-checkpoint-04-20261210/PROOF.md (setup, sorted-endpoint lemma, exact cancellation identity, counting, one-ray cap); ../exceptional-defect-checkpoints-20261209/PROOF.md (finite jump and first-good bounds); ../adjacent-bad-checkpoints-20261209/PROOF.md; merged official PR169273 is a reduction only. Classical Matveev DOI 10.1070/IM2000v064n06ABEH000314. All new arguments are given above.
