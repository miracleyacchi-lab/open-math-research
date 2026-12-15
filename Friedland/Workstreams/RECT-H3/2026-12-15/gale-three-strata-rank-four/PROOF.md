# Uniform Gale incidence: three rank strata and exclusion of rank four for a >= 8

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Status: new necessary conditions on a hypothetical generic defect, not a solution of H3. No Lean or official submission.

Sources: https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 (exact statement and checked reduction, H1 proved/H2 open); https://github.com/lefttosolve2/open-math-agents/pull/186426 (merged 2026-12-11T09:43:12Z, merge 2bebd586f54a0a8c17f33664078a15ab4026038f); Friedland arXiv:0805.3777; Abo–Ottaviani–Peterson arXiv:math/0607191.
Research baseline 10c728b7c2950e607d99a294681412bb68be3935, compared with main (50 commits ahead at read). Read parallel uniform-gale-low-rank-reduction/PROOF.md (blob 855727b7992a1e3dc6aa92a18462d53051e6f824), RANK_THREE.md (4a10c8ce63b797bc32b08fa3f2768881fcac0072), SECOND_ORDER.md (fbb1158b422983ab1438d464799b0939506420ec), dense-unequal-no-parity/PROOF.md and all-axis-budget-and-uneven-benchmark/PROOF.md. The proof below rederives the required incidence setup; it does not depend on the preceding rank-three theorem or H2.

## 1. Setup and statement

Work over C. Let 4<=a<=b<c<(a-1)(b-1), S=a+b, L=S-2, r=ceil(abc/(L+c)), h=r-c, E=ab-r. In strict H3, h>0. Choose general pairs (x_i,y_i) and independently a general h-by-r matrix Gamma. Let U be the bilinear forms annihilating all r radial tensors x_i tensor y_i and K_i the subspace of U annihilating x_i on the left and y_i on the right. These have generic dimensions E and d=max(0,E-L): the radial conditions are independent by successive choice of rank-one tensors; on the (a-1)-by-(b-1) quotient after fixing pair i the remaining r-1 generic rank-one evaluations are independent up to its dimension. The target over C is equivalent to injectivity of G: direct sum K_i -> U^h, (F_i) -> Gamma(F_i), since a general c-by-r third-factor matrix Z is surjective, and the array F_i is the evaluation of a map C^c -> U at z_i iff it annihilates ker Z, represented by the rows of Gamma.

Suppose there is a generic defect. On the invariant nonempty open of maximal rank the projectivized right kernel is an irreducible bundle. At its general point let p=dim P, P=span F_i, and k=rank F_i, independent of i. All F_i nonzero and every p labels independent by permutation symmetry and finitely many nonempty open conditions. We have p<=c, 1<=k<=a-1, k(L-k)>=r by the incidence of a rank-k form in the (a-1)-by-(b-1) quotient with the r-1 other radial pairs (one scalar condition per fixed nonzero form). In particular k>=2 since r>c>b and r>=a+b-1 by the earlier bound (or the elementary proof below for a>=8; for all a>=4 the bound follows from f(b+1)>a+b-2, verified by concavity in a: ab(b+1)-(a+b-2)(a+2b-1)>0 at a=4 and a=b). If p=1 all F_i proportional and all x_i in a fixed proper kernel, impossible.

Also p<=E-1: hE-rd=rL-cE>=0 when d>0. Thus a nonzero right kernel entails a nonzero left kernel B=(b_alpha). For fixed generic pairs, locally constant rank in Gamma gives <B, deltaG F>=0 for every variation deltaGamma. Single-entry variations imply b_alpha(F_i)=0. Some b_alpha nonzero, so P is proper in U.

Set m=k(S-k), v=p(m+c-p)-2rk. Define
s0=m-max { k^2+u(b-u)+w(a-w)-uw :
 1<=u<=min(k,b-k), 1<=w<=min(k,a-k), u+w<=k },
s1=(k-1)(a-k)+b-k.
Then every hypothetical generic defect satisfies at least one of the following strict inequalities:
(A) v>2r-p;
(B) v>r-p+(p-1)s0;
(C) v>(p-1)s1.
The three alternatives cover all configurations, not arbitrary special kernel vectors. In particular this excludes generic span rank four whenever a>=8, for every permitted b,c.

## 2. Proof of the three alternatives

Baseline incidence: choose labelled independent F_1,...,F_p of rank k (at most pm parameters), then the coefficients of each remaining form (p(r-p) parameters). Common projectivization removes one. Given the forms, their own marked pairs lie in ker F_i^t times ker F_i, costing 2kr parameters, and Gamma F=0 costs hp parameters since the tuple has span p. Ignoring further radial equations gives relative incidence dimension <=v-1. We refine by cases, without double-counting the independent choices.

For each i, let the restriction of P to ker F_i^t times ker F_i be denoted by R_i. By symmetry, at a general bundle point either all R_i nonzero or all zero.

(A) If nonzero, the radial condition of at least one form in P on the marked pair of each label gives one extra nontrivial scalar equation on that product of kernels. Thus save r parameters. Moreover P cannot consist entirely of matrices of rank <=k, since after normalizing F_i to an identity k-block, differentiating the (k+1)-minors forces the complementary block of every member of such a P to vanish. So some (k+1)-minor is nonzero on P. For each of the r-p coefficient vectors it gives a nonzero polynomial equation, saving r-p independently. The relative dimension <=v-1-2r+p must be nonnegative for dominance.

(B) All R_i zero but P not bounded in rank by k. Normalize F_1 to diag(I_k,0) by invertible basis changes. Every other basis matrix has block form G=[A Q; R 0]. At the general bundle point both Q and R are nonzero for every ordered pair of distinct labels: if Q=0 generically, permutation symmetry gives the same for all pairs, so the rank-k matrices have a common row space, forcing all y_i into a proper fixed kernel; similarly for R and x_i. Since r>b, generic pairs preclude either. Let u=rank Q and w=rank R. Row/column elimination yields rank G=u+w+rank(ker R -> C^k/im Q), with the last map induced by A. The affine dimensions of Q and R are u(b-u), w(a-w). The induced A block has dimensions (k-u) by (k-w) and rank at most k-u-w, hence codimension uw; the map from A onto this block is surjective. Thus G has dimension at most k^2+u(b-u)+w(a-w)-uw. This calculation is uniform, including zero residual rank. Each of p-1 basis matrices saves at least s0 relative to m; the same nonzero minor argument as A saves r-p on the other coefficients. Dominance requires B. (The displayed maximum is also the dimension of the rank-at-most-k tangent-block locus with both off-diagonal blocks nonzero, before excluding lower rank, because the fibers over Q,R are determinantal varieties of exactly that dimension.)

(C) P consists of rank <=k matrices. For G as in B, rank(F_1+tG)<=k yields R A^j Q=0 for every j>=0 by the Schur complement, as a formal power series in t around zero. Put J=span_{j>=0} im A^j Q. Its dimension u is between 1 and k-1, A preserves J, R kills J. Counting J, A preserving it, Q with image in it and R killing it gives
u(k-u)+(k^2-u(k-u))+u(b-k)+(a-k)(k-u)
=ak+u(b-a)<=a+(k-1)b.
Thus each p-1 labelled basis matrix saves at least s1. Ignoring additional coefficient restrictions still requires C. This exhausts cases.

## 3. All c: exclusion of p=4 for a>=8

Write f(c)=abc/(L+c), r=ceil f(c). For a>=8, r>=2a+3b-14: at c=b+1 the numerator
N=ab(b+1)-(2a+3b-15)(a+2b-1)
is concave in a on [8,b]; at a=8 and a=b, writing t=b-8>=0, it equals 2t^2+17t+1 and t^3+10t^2+18t+1 respectively. Hence f(c)>2a+3b-15, and r>=26, r>=2(S-3), forcing k>=3.

For each k allowed by k(L-k)>=r, put R*=k(L-k), c*=L R*/(ab-R*). Since R*<= (a-1)(b-1)=ab-L-1, c*<R*. Any allowed c lies in [b+1,c*]. The real function
V(c)=4[k(S-k)+c-4]-2k f(c)
is convex there, and v<=V(c). At the left endpoint, using f(b+1)>2a+3b-15,
V(b+1)<4k(3-k)+(4-2k)b+18k-12<=4k(3-k)+2k+20.
For k=3 this is 26, k=4 gives 12, k>=5 negative.

At the other endpoint f(c*)=R*, hence
V(c*)=-2k(k-2)(L-k)+8k-16+4c*.
If k=3 then ab-R*>=2L because ab-R*-2L=(a-5)(b-5)-6>=3. So c*<=3(L-3)/2, and V(c*)<=8. If k=4, c*<R* implies V(c*)<16. If k>=5 the same bound yields V(c*)<-2k(k-4)(L-k)+8k-16<0 (L-k>=b-1>=7).
Thus v<=26 for k=3, v<=16 for k=4, v<0 otherwise.

For k=3, s0>=2a+b-11>=13 (enumerate (u,w)=(1,1),(1,2),(2,1)), and s1>=15. So all of 2r-4, r-4+3s0, 3s1 exceed 26. For k=4, s0>=0 and s1>=b-1>=7, hence all three thresholds exceed 16. For k>=5, all thresholds nonnegative. The three alternatives are impossible. This proves the rank-four exclusion for every c when a>=8, not by finite testing.

## 4. Verification and ledger

An exact arithmetic regression (not used in the proof) over 4<=a<=20, a<=b<=50, b<c<(a-1)(b-1) counted 191250 triples. With both old and new tests imposing p<=min(c,E-1) and k(L-k)>=r, the baseline v>0 permits rank four on 3233 triples; the three new alternatives on 2285. In the a>=8 subrange (174603 triples), counts are 17 and 0. The 948 eliminated triples are hypothetical rank-four obstruction candidates, NOT newly proved H3 instances. Higher-rank generic defects remain possible. In a<=7 the new inequalities are not sufficient to exclude all rank four.

Reproduce:
```python
old=new=total=old8=new8=total8=0
for a in range(4,21):
 for b in range(a,51):
  L=a+b-2
  for c in range(b+1,(a-1)*(b-1)):
   r=(a*b*c+L+c-1)//(L+c); E=a*b-r
   total+=1; total8+=a>=8
   o=n=False
   if 4<=min(c,E-1):
    for k in range(2,a):
     if k*(L-k)<r: continue
     m=k*(a+b-k); v=4*(m+c-4)-2*r*k
     s0=m-max(k*k+u*(b-u)+w*(a-w)-u*w
         for u in range(1,min(k,b-k)+1)
         for w in range(1,min(k,a-k)+1) if u+w<=k)
     s1=(k-1)*(a-k)+b-k
     o|=v>0
     n|=v>2*r-4 or v>r-4+3*s0 or v>3*s1
   old+=o; new+=n; old8+=o and a>=8; new8+=n and a>=8
print(total,old,new,total8,old8,new8)
# observed: 191250 3233 2285 174603 17 0
```

Next: exploit all pairwise tangent constraints simultaneously in B/C, rather than fixing only F_1. The remaining higher span ranks are not proved; the inequalities are not claimed sufficient for actual defect. Independent mathematical review, literature novelty check, and formal verification pending. No modifications to H2 or to official repo.
