# Order-weighted charge bounds for arbitrary internal marked rows
2026-12-15 JST. Exact single-five odd-a H2. Main increment: extend root-only order-weighted square budget to arbitrary marked internal vertices, one in each disjoint true-root tree. Explicit quadratic bounds on e and odd a under a bound on residual charge after removing these arbitrary marks. No periodicity, synchronized paths, fixed root labels, bounded branch degrees, bounded depths or external transcendence theorem. No unconditional absolute X/a/e or full H2 proof.

## 1. An elementary affine divisor lemma
Let B=5, N,w positive integers, K>D>=1 integers, and r=K B^w-D a positive divisor of B^N+1. For the base-2 variant take B=2, N>=3, K>=2, 1<=D<2K (allowing D>=K). Then:

 Five: w<=N/2 and
      w^2/N < log_5(KD) + log_5(5/2).                    (1)

 Two: w< N, w<= (N+1)/2, and the uniform convenient bound
      w^2/N < 2 log_2 K + 4.                            (2)

Proof. For B=5, if w>=N then r>=K(5^w-1)+1>=2(5^N-1)+1>5^N+1, impossible. Write N=kw+t, 0<=t<w, k>=1. Reduction of K^k*(B^N+1) modulo r gives
 r | D^k B^t + K^k.
Multiplying this by K B^(w-t) and reducing gives
 r | D^(k+1)+K^(k+1) B^(w-t).                         (3)
Both integers are strictly positive. For B=5 if k=1 the first is <= K(5^(w-1)+1)<=2K5^(w-1)< K(5^w-1)<r. Thus k>=2, proving w<=N/2.

For B=2,N>=3,K>=2,D<2K, if w>=N, then r>K(2^w-2)>=2(2^N-2)>2^N+1. If w=1, (2) and w<=(N+1)/2 are immediate. For w>=2, if k=1 and t<=w-2 the first quantity in (3) is <K(2^(w-1)+1)<=K(2^w-2)<r for w>=3. For w=2,t=0 gives N=2 excluded. Consequently if k=1 then t=w-1 and N=2w-1, proving w<=(N+1)/2, hence w/N<=2/3; if k>=2 then w/N<=1/2.

Both bases in the remaining cases satisfy r>c K B^w with c=4/5 for B=5, and c=1/2 for B=2 (w>=2). Put lambda=log_B(2/c), L=log_B K, M=log_B D. At least one of the two terms in each positive multiple (3) is > (c/2) K B^w. Therefore:
- if K^k is such a term, w<(k-1)L+lambda;
- if D^(k+1) is such a term, w<(k+1)M-L+lambda;
- otherwise D^k B^t and K^(k+1) B^(w-t) give w-t<k M-L+lambda and t<k L+lambda, hence w<k(L+M)-L+2lambda.
In base 5 M<L, so in all cases w<k(L+M)+2lambda. Multiply by w/N and use kw<=N, w/N<=1/2 to prove (1). In base 2 M<L+1 and lambda=2, so again w<k(L+M)+4 (in second case M-L<1), giving w^2/N<L+M+4w/N<2L+1+8/3<2L+4. The proof does not rely on factor primality beyond the existence of the divisor; valid even for composite r. The exact root-only case D=1 has a sharper inherited lemma w^2<=N log_B K; we do not replace it.

## 2. Application to any vertex in a complete true-root tree
Original balance (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p, p distinct ordinary primes outside 2,5. Each ordinary row p+1=2^h 5^w J, h>=1,w>=0; J product of its immediate ordinary child labels. Forests of all true roots are complete and disjoint. In odd-a assigned case 3 is isolated binary root, all other labels 1 mod3. Exact ordinary sums:
 H5=Y=floor(X log_2 5), W5=e-X;
 H2=a-Y-2 after deleting 3, W2=X.
X>=1, Y log_5 2<X, Y<= (7/3)X (5^3<2^7).
For a selected vertex v in a true-root tree T of root r, write its strict ancestor path map r=A p_v-C with A>=1,0<=C<A. A is product of ancestor smooth multipliers and immediate side child labels along the path. D=A+C. Set B=5, mark own exponent u=w_v>0 and K=A 2^h J; or B=2, mark u=h_v and K=A 5^w J. Then r=K B^u-D. For five K>=2A>D. For binary K>=A, D<2K; K>=2 unless v is a true root and pure binary leaf. That is impossible for a nonbase root of 2^a+1: such p=2^h-1>3, p=1 mod3 forces h odd, so ord_p(2) odd contradicts source order. All nonbase binary r have half-order N>=3 since a odd and r|2^a+1, r!=3. For a five root N=ord_r(5)/2 divides e; for binary N=ord_r(2)/2 divides a. Thus apply (1),(2) regardless of where in the tree the mark occurs.

Crucial disjoint tree telescope:
    K <= 2^{H(T)}5^{W(T)-w_v}      (five),
    K <= 2^{H(T)-h_v}5^{W(T)}      (binary).             (4)
Indeed A consists the strict ancestor multipliers and products of side child labels; J consists immediate child labels of v. These child subtrees and side subtrees are mutually disjoint. Each root label is <= the product of its complete subtree multipliers by telescope p*F=2^H5^W, with F>1. The only missing marked factor in K is the relevant own power B^u. D<2A and additionally D<K in five. Inequality (4) is why internal marks can be aggregated without counting the huge chosen own charge twice.

## 3. Five-source global arbitrary-internal-mark budget
Select at most one positive-w vertex v_i from EACH true-root tree of five source; let r denote number of selected trees, N_i their roots' half-orders, u_i=w_{v_i}, U=sum u_i. Define E0=e-X-U>=0, the residual five charge anywhere (including unselected trees and all unselected rows in selected trees). The marks need not be roots, need not share shapes, and one may take the largest positive charge in each tree to minimize E0. By (4), disjointness yields
 sum log_5 K_i <= Y log_5 2 + E0.
From (1) and D_i<K_i:
 sum u_i^2/N_i < 2Y log_5 2+2E0+r log_5(5/2)
                 <= Y(1+log_5 2)+2E0
                 < X+Y+2E0.                            (5)
Here r<=#five rows<=Y. If no marks U=0 the non-strict version also holds and bounds below are trivial. By Cauchy, U^2 <= (sum N_i)(sum u_i^2/N_i) and sum N_i<=e r<=e Y. Hence
      (e-X-E0)^2 < e r (X+Y+2E0) <= eY(X+Y+2E0),       (6)
including U=0 because X,Y>0 if using the Y bound. Dividing by e and expanding the square gives
      e < r(X+Y+2E0)+2(X+E0)
        <= Y(X+Y+2E0)+2(X+E0).                         (7)
For no marks use the Y bound, since e=X+E0. Consequences:
- If E0=0 (all five-source charge lies at at most one arbitrary positive row per tree), e < (70/9)X^2+2X. This is stronger than an exponential envelope in this shape, and DOES NOT require charged vertices to be true roots.
- More generally E0<=cX, c fixed >=0, yields e < (7/3)(10/3+2c)X^2+2(1+c)X.
- For ANY actual solution, taking largest charge per tree:
      E0 > [e-Y(X+Y)-2X]/[2(Y+1)].
Thus any sequence with e/X^2 -> infinity must have residual charge outside one maximal row per tree of order at least e/[2(Y+1)] (the displayed exact bound). Large charge hidden below roots cannot be paid by the marked row itself; competing charge must appear elsewhere.
- Since u_i<=N_i/2 and in particular u_i<=e/2, a five row of charge >=eta*e must belong to a root with N_i>=2eta*e, i.e. e/N_i<=1/(2eta). This applies to deep internal vertices, not only root rows.
These are conditional polynomial upper bounds on e, and unconditional dispersion inequalities, but not an absolute X bound. The residual E0 may be arbitrarily large.

## 4. Odd binary source global marks, including pure leaves
Delete the isolated root 3. In each true-root tree choose ONE arbitrary row (all h>=1). Set U=sum its h and H0=a-Y-2-U >=0, r=#nonbase true-root trees. The root-only pure binary leaf K=D=1 exception cannot occur, as shown above; pure leaves at internal vertices are allowed by the base-2 lemma even though D>=K. From (2),(4):
 sum u_i^2/N_i < 2(H0+X log_2 5)+4r.
Cauchy with sum N_i<=ar gives
 (a-Y-2-H0)^2 < ar[2(H0+X log_2 5)+4r].
Thus
 a < r[2(H0+X log_2 5)+4r]+2(Y+2+H0).                 (8)
Every singleton tree must have positive five charge (otherwise it would be a forbidden pure binary root leaf). Every nonsingleton tree contains an unmarked row consuming at least one unit of H0. Disjointness gives r<=X+H0. Since log_2 5<3,
      a < (X+H0)(6H0+10X)+2(Y+2+H0).                  (9)
This holds for arbitrary odd a and no bound on labels, depth, branching, root count, period, or word lengths. Choose one maximum dyadic row per true-root tree. If H0<=cX, then a=O_c(X^2). If a/X^2->infinity, the residual own height H0 must be unbounded relative to X, indeed (9) forces H0=Omega(sqrt(a)) along such sequences. Therefore single-row concentration on arbitrary internal binary vertices cannot handle a superquadratic escape. In contrast to compressed-critical/affine-repetition theorems, no word or root-size bounds are assumed. In the odd source, u_i<= (N_i+1)/2 also gives a half-order restriction for deep dyadic rows.

The proof uses the original pair of balances, not only one tree. (7) and (9) are valid simultaneously but even both quadratic caps relative to X do not give an absolute X. For arbitrary forests the residual E0,H0 may grow without bound; this is a remaining difficulty, not eliminated here.

## 5. Sources and scope
- Earlier root-only square budget (and prior Dec3 lemma acknowledged there): https://github.com/miracleyacchi-lab/open-math-research/blob/11c3007b4099c8b1a0c8411a59a215724f371fea/Erdos1052/Reports/common-order-spacing-20261214/PROOF.md
- Prior incomparable singleton/period mass, affine setup: https://github.com/miracleyacchi-lab/open-math-research/blob/8913f88db8c8850eb11d2969cac2aef10555689d/Erdos1052/Reports/incomparable-repeat-cancellation-20261215/PROOF.md
- Prior protected odd-a source setup: https://github.com/miracleyacchi-lab/open-math-research/tree/567cd44acdfa45671f824ebc83c72b24e71fa45e/Erdos1052/Reports/odd-transfer-coloring-20261215
- Prior side-tree/cancellation work: https://github.com/miracleyacchi-lab/open-math-research/blob/41d2be0834805d7be9ae5fc4a5b15ce5be50b61e/Erdos1052/Reports/cancellation-coset-side-packing-20261215/PROOF.md
Targeted ledger check, not exhaustive history reproof or priority claim. The new proof extends the old square-root bound to arbitrary affine offsets and internal marked rows, then pools only the unmarked charge rather than all nonroot charge. No actual H2 witness, no Lean/kernel/official submission and no absolute X/a/e cap. Exact finite arithmetic regressions below test divisibility, strict logarithmic inequalities after integer clearing, affine paths and tree mass. They do not prove the universal result by sampling.
