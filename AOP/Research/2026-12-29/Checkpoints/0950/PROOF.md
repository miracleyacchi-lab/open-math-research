# Complete actual generic marked-rank classification for vector formats (3,3,C), ALL ordinary/auxiliary counts

This is an integrated mathematical exact-rank terminal **for all C>=1 and all nonnegative counts** t ordinary tangent points; u,v,w A/B/C auxiliary full fibers, actual freely generic labelled physical marks. It consumes the independently proved and audited exact sources for t=0…4 all-aux, t≥5, and exact binary/matrix leaves. No arbitrary-dimensional or all-AOP assertion, no Lean proof. A companion exact arithmetic function rank33C.py transcribes the complete partition of count space with no unknown branch, and explicit_defective returns exact raw expected classification, NOT a failure of proof search.

All ranks are affine tangent/fiber span dimensions. Raw parameter/ambient upper E=min(9C,t(C+4)+3(u+v)+Cw). Write x_+=max(0,x), a=u+v, U=max(u,v), V=min(u,v). For C>=4 define raw expected corank E0=((9−t−w)C−4t−3a)_+. Actual rank is 9C minus the exact conormal dimension stated below.

## 1. Complete corank formulas

### C=1,2,3 (exact smaller formats)
C=1: collapse its width-one factor. Matrix marked (3,3) corank (3−t−v)_+(3−t−u)_+; the w fibers from the collapsed factor are independent pure rank-one padding points (pure rank-one points span ambient and can extend until full). Thus actual corank=[(3−t−v)_+(3−t−u)_+−w]_+.

C=2: permute to vector (2,3,3), same t and actual auxiliary counts (w,u,v) in that order. Use exact complete binary-factor evaluator B(3,3;t,w,u,v) defined in §2. Corank 18−B.

C=3: exact all marked ternary cube classification: actual rank equals E except the following ten sorted-aux tuples (permutation of all equal factors allowed), with exact actual ranks:
|t|sorted aux|rank|
|--:|:--|--:|
|0|0,1,7|23|
|1|0,0,5|21|
|2|0,0,4|24|
|3|0,1,1|26|
|4|0,0,0|26|
|0|1,1,7|25|
|0|0,2,7|25|
|0|0,1,8|25|
|1|0,0,6|23|
|1|0,1,5|24|
Here primary AOP Proposition3.17(iv) (arXiv:math/0607191v3 projective (2,2,2)) states all unlisted marked inputs are expected; exact exception ranks separately certified by existing high-owner formulas/splits (complete exact marked-333 leaf PROOF SHA3f1f0c815e44f34bf6aa236929ad89aeed974d43023d017604142a24b9200284, GF0). Thus this branch is exact for all nonnegative counts, not just ten sampled inputs.

### C>=4, high scalar t+w>=5
Set r=(9−t−w)_+. Then actual corank is
  (r*(C−t)_+ − min(3,r)*a)_+.
This is exactly the independently proved arbitrary-order high-scalar theorem for 3×3 core (Segre projective dimension4), and also matches all previously audited high-w and t>=5 sources. For t+w=5, r4, the corank equals E0; if t+w>=6 then r<=3, formula simplifies r*(C−t−a)_+. All C<=t fill automatically.

### C>=4, low scalar t+w<=4
Unless one of the explicit cases below applies, actual corank equals E0. The exact branches are:
- t0,w0: if V<=2, D=(3−V)(3C−U)_+ + V(3(C−1)−U)_+; otherwise D=E0.
- t0,w1 or2: if U<2C, D=E0. Otherwise w1 D=6C−B(3,C;0,U,V,0); w2 D=(3(C−V)_+−U)_+.
- t1,w0 or1: if U<2C−2, D=E0. Otherwise D=6C−B(3,C;0,U+1,V,w).
- t2,w0: if U<2C−3, D=E0. Otherwise D=(3(C−V)_+−U−2)_+.
- t4,w0,C4: D=(4−2a)_+.
- t4,w0,C5: D=9−3a if a<=1; else (7−2a)_+.
All remaining low scalar branches exact raw (e.g. t0w3/4; t1w2/3; t2w1/2; t3w0/1; t4w0,C≥6). If both A/B high, symmetry permits choosing U as either high type with proper V and the exact result agrees. These branches come from complete audited t=0,…,4 all-aux classification, not an unproved general pattern.

## 2. Exact binary evaluator B(B,C;t,u,v,w) in vector format (2,B,C)
For C=2 or smaller binary reductions above B,C>=2. Let m=t+w,n=t+v, ambient N=2BC.
- If m>B, r=(2B−m)_+, q=(C−n)_+, rank N−r q+min(min(2,r)*u,r q).
- Else if n>C, r=(2C−n)_+, q=(B−m)_+, same formula.
- Otherwise if neither m nor n equals1, rank min(N,t(B+C)+vB+wC+2u).
- If m,n<=1 and t=1, rank 2min(BC,1+u)+min((BC−1−u)_+,B+C−2).
- If m,n<=1 and t=0, H=(BC−u)_+, rank 2min(BC,u)+v min(H,B)+w min(H,C).
- Remaining singleton strip: swap B,C and v,w if necessary to make m=1,n>=2. Set p=B−1,q=C−n,F=pq,A0=q+t p,P0=(n−t)p,D0=2F+A0+P0. Rank C+nB+min(2u,D0,u+F+P0).
These are exactly CP0883 binary all-count formulas, no expected-rank assumption on any reduced marked input (known true defects allowed).

## 3. Explicit exception classification for C>=4

Define a true defect as actual rank strictly below E. The following list is **necessary and sufficient** (every condition below is a real defect; all others expected):
1. t+w>=5: write r=(9−t−w)_+. Defect iff 1<=r<=3, C>t+a, and (4−r)t+(3−r)a>0.
2. t0,w0: V∈{1,2} and U∈{3C−2,3C−1}.
3. t0,w1: U>2C and either (V=1,U<3C) or (V≠1,2U+3V<6C).
4. t0,w2: U>2C and U+3V<3C.
5. t1,w0: U>2C−2 and either (V=1,U+1<3C) or (V≠1,2(U+1)+3V<6C).
6. t1,w1: U>2C−2 and U+1+3V<3C.
7. t2,w0: U>2C−3 and U+2+3V<3C.
8. t4,w0: C=4,a=1 OR C=5,a=3.
No other defects. For C3 use exact ten-entry list above. For C1/2 their exact matrix/binary formulas compared to E give necessary and sufficient exception test; these known smaller-order formats are not claimed nondefective generically.

Proof of explicit list (pure algebra on already exact formulas): high scalar r=4 has no width loss (G=4,p_j=3); r=0 fills. For 1<=r<=3 actual D=r(C−t−a)_+, and its signed expression differs from raw signed corank rC−4t−3a by L=(4−r)t+(3−r)a≥0. Exact defect min(D,L) gives 1. t0w0 with V<=2, for U<=3C−3 actual D=9C−3(U+V) and expected; U>=3C full. For U=3C−k,k=1,2, actual D=(3−V)k, raw D0=3(k−V)_+; difference positive iff V1/2. V0 and V>=3 expected. This gives 2.

For the high t0w1/t1w0 binary branch, put W=U for t0 or U+1 for t1. W≥2C or ≥2C−1 respectively. Binary B(3,C;0,W,V,0) corank D:
- if V<=C and V≠1, D=(6C−2W−3V)_+ (includes V0); if V>C full, because high-owner q=3,r=(2C−V)_+, and W≥2C−1≥3, 2W≥3r when r≥2, also W≥3 when r=1. So the same truncated formula D works.
- V=1: H=(3C−W)_+, D=2H−min(H,3).
Compare when V≠1: signed loss D_signed−E0_signed=U−2C (t0) or U−(2C−2) (t1), nonnegative on high branch, hence positive defect iff strict high threshold and D>0. If V=1,H≥3, same signed loss calculation using D=2H−3; if H=1/2, E0=0 by direct substitution (C>=4), true positive D and strict high threshold; H=0 full. This proves 3/5. Balanced branches already equal E0.

For t0w2/t2w0 high smaller matrix, D=(3(C−V)_+−U)_+ or D=(3(C−V)_+−U−2)_+. When V>=C, full. Otherwise signed loss over raw is 2(U−2C) or 2(U−(2C−3)). This gives 4/7.

For t1w1 high binary, write W=U+1≥2C−1. At equality U=2C−2, W=2C−1; binary case formulas give D=(C+2−3V)_+, exactly raw. Check V0/1 from few-owner formula with H=C+1 (C>=4), V2..C from singleton strip (q=C−V,p=2), V>C high fill. For strict high U>2C−2, W≥2C, actual D=(3C−3V−W)_+ across all V:
- V0/1: few-owner formula gives 2H−min(H,C)−indicator(V1)*min(H,3) with H=(3C−W)+≤C, equals truncated H−3V.
- 2<=V<=C: singleton strip D=max(0,5C−3V−2W,3C−3V−W); W≥2C makes second dominate.
- V>C: binary high full, same truncated D zero (r=(2C−V)+,q=2, W≥2C; effective radial width r or2 fills).
Actual signed loss over raw = 2U−4C+3 =2(U−(2C−2))−1>0, so strict iff U+1+3V<3C. This proves 6.
t4,C4 compares (4−2a)_+ to (4−3a)_+, defect only a1. C5 compares ordinary 9−3a for a<=1 and (7−2a)+ for a>=2 to (9−3a)+: a2 equal, a3 defect, a>=4 full. Other branches exactly raw by theorem. This gives 8 and exhausts all t+w<5 cases.

## 4. Dependencies, audit locks and replay scope
Each source below has individual accepted independent proof or peer audit. Complete total formula uses these exact ranks; no unconsumed diagnostic evidence or unsupported branch.
- CP0883 all binary counts PROOF SHA1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a and singleton supplement c9d7ba1529c8939761a93b5d59aec7b0619f8df2b42a7ed426bf7965e9658c26; matrix leaf 053c69bc8618e6fc821d7d6183c1def5c1deb4d8329c6501207293c2b4d3b600.
- Exact marked ternary cube PROOF3f1f0c815e44f34bf6aa236929ad89aeed974d43023d017604142a24b9200284, primary AOP 3.17(iv) and CP0886 high-owner exact. 
- t0w0 dependency exact two-aux PROOF203c79dab294c6a72731b06575f389ce50ff76f9d95fe9053b206e39e729670a included unchanged under dependencies/t0w0 (original manifest and actual independent REPLAY raw747811436d7d2247b77decc6191f2ddb4e822b5f47d6122377e6606a66e2ad64). One fixed 4A+5B literal full 27×27 determinant gives every needed mixed type by subset/transpose (not multiple new kernels). Low V<=2 uses CP0887 independent-column exact proof f76fcd06f30bf90f7fc5c572c833a872f25109330c54bfef5f3a37f7e87267f3; both>=3 pure groups and mixed residue block. Exact arithmetic of pure groups and residue threshold validated in prior audit and re-read. No assumption of expected rank when low V.
- t0 ALL aux PROOF19ca6b24feae09d7844b7819c17e89f4955908e339c46505d8304a697f6c2117, t1 ALL aux aae3cb2714435a318094e085d86e9afd88b040556d4e9ed4df334db15a0d72a9, t2 ALL aux eea7f7fc56702534b4d3c55e225d607b796db6ae688d05cecd85b5a8c690f2a3. Independent common audit fb1212accba131670c4cd38d91b7d8f4685661e03aeaf2bc2b03959131400f64, 293 exact fixed kernels (121+94+78), root CP0944. 
- t1/2 w0 PROOF8e1f7ea0170b31e90ee4e468e634a076e430bb7f9ea1574864e65f3f477edb1a, audit7124562522da39a1ac5f6a82607574c177300c90a4af8e037d2a35d042cba5f5.
- t3 w0 PROOFb688baddc0efd7b027c7b690dd2b600c04ae0f13d800977d30da2b68d6deb7e0, audit757c9070f3ee38ef451f1ebf481e0753f619f7e8494346335d7a202b0db739df. t4 w0 aa6381c82baf8de7ae333c0f8d8095bb1da61cd6decb57cb5f70bf9e0c06b3ef, auditf82a8b7357f8f31d2a87b0e66d6cb2d8b5e6d2cc38e916c3e5b0d5122a1f30c4.
- t3 ALL aux PROOFee46db64ad8cb27174424596b57104924cd2386d28eb1b715b8527c63edcec54, audit380332ed893a9e5ebb5b1b1ae507f31a349369a53bf02ffa432a82201c388827. t4 ALL aux 6696c871946bbf53b7ec6029229a1ec0e1a1ef68d4c28a0baeab04446ad023db, audit5f1c692e8ba94de380fb3af9033d832948197c92dc853cfb650d8f9191eab82d.
- t≥5 ALL aux PROOFf1535f54baf2458cbe21fdc702d63f9fe9852b707bcbe84e48076f26a9909b2b, independent min audit e7e0b4e72ee91a3c265b4d43013b7610c45ca6407173ae3193157f970ff6db9a. Stronger arbitrary-order high-scalar formula PROOF7274eb9905416b278b5b1a918f7e1772b013428215e8514abdef414599abdb74 independently accepted audit55aa1445e3d647745d3d5416b1ef531d5931b3b32745298462887b92a9fa9f20; exact defect comparison CF409aaf... independent audit cf2ca0e32c93fa8b698d764ff0f00c69b8e77663ea68b34db209b84d85707e50.

Replay integration: rank33C.py performs only arithmetic evaluation of proved exact formulas and explicit-defect predicates, comparing them over 1361568 small combinations (no physical rank evaluation or finite tensor scan). The mathematical proof of the exception predicate is §3, not the sanity check. All prior source contents preserved. t0w0 previously missing archive dependency included literally, with independent replay. No claims about three arbitrary dimensions outside this equal pair, four-factor marked ranks, or general AOP.
