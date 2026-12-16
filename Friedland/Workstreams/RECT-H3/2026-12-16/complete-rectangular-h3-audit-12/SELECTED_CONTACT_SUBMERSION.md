# Selected-contact refinement of DUAL_SUBMERSION (audit 12)

Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.
Status: unconditional auxiliary submersion theorem; application conditional on existing symmetric-incidence lemma. Not a new complete proof or official acceptance.

Frozen dependencies: integrated PROOF.md and DEPENDENCIES.md at 406860f29b06ae98dba887dbedf753496ea0803d; DUAL_SUBMERSION.md at e4a9da0519249347ba7059daf27d2121e06b2634 (2026-12-15/non-equality-routing-and-bounded-obstructions); previous audit 8e73eb00b6783072ed945e64de8da7d97911b38d.

## Theorem
Let 3 <= a <= b, N=ab, L=a+b-2, 1 <= e <= min(a-2,R), R<N. Put K=min{k in [1,a]: k(a+b-k)>R}. For generic R pair products p_i=x_i tensor y_i and every full-spark tuple u_i in C^e (every e columns independent), the differential of sum_i u_i tensor p_i is surjective if K=a, or if

    (R-e)(2K-e+1) > e(N-L-e-1).                 (S)

The generic open in pair parameters is uniform in u.

## Proof
Every nonzero bilinear form vanishing on all R generic pair points has rank at least K: the projective rank <=k locus has dimension k(a+b-k)-1 and the zero set of a nonzero form on the pair variety P^{a-1} x P^{b-1} has codimension one. For k(a+b-k)<=R the incidence dimension is at most RL-1, so its projection has proper closure. Work on the complement.

If the differential fails, a nonzero F:C^e -> (C^a tensor C^b)^* annihilates it. Varying each u_i implies every value of F annihilates every p_i; varying x_i,y_i implies G_i=F(u_i) annihilates the entire affine pair tangent at p_i. Put f=rank F and U=im F. Full spark implies at most e-f indices have G_i=0 (otherwise e-f+1 columns, an independent subset of size at most e, lie in a space of dimension e-f). Since the u_i span, select f indices with independent G_i. If K=a every nonzero G_i has no left kernel and cannot be singular at a projective pair; impossible.

Fix the selected indices. For generic selected pairs, the affine tangent at each selected index together with the f-1 other selected radial products spans dimension L+f. Quotient by that tangent: the quotient is the tensor product of the two factor quotients, dimension (a-1)(b-1). The other generic rank-one products have independent images, as rank-one products span the quotient and f-1 is within that dimension. All finitely many tests hold simultaneously on an open. Each selected [G_i] is therefore in a projective space of dimension N-L-f-1. Independently parametrizing these f forms costs at most f(N-L-f-1) dimensions; their span U is determined. Restrict to independent forms whose span contains no nonzero rank <K; this is open by projective incidence, and every obstruction belongs to it.

At least R-e remaining indices have nonzero G_j. For a fixed U their pair points belong to the union over [G] in P(U) of products of projective kernels, of dimension at most L-2K+f-1 (or empty). Each of these R-e pairs costs at least 2K-f+1 dimensions. The remaining e-f pairs lie in the common zero set of U, of codimension at least one. Count over the finitely many choices of both selected and marked indices. The bad locus dimension is at most RL minus

    M(f)=(R-e)(2K-f+1)+(e-f)-f(N-L-f-1).

Under (S), 2K-e+1>0 since R>=e and N-L-e-1>0. The difference M(f+1)-M(f)=2f+1-(R-e+N-L) is negative for f<e since N-L=(a-1)(b-1)+1>=2e. Thus M(f)>=M(e)>0. The finite union of projected incidence closures is proper. Its complement is an open independent of u; no obstruction exists there. QED.

## Comparison and application
The previous margin was R(2K-e+1)-e(N-e). The new margin exceeds it by e(L+e-2K), strictly positive for K<a; K=a is automatic. In DUAL_SUBMERSION take R=r-t, e=t-q, 1<=q<t<a. Under (S) its existing symmetric-incidence argument yields t(L-1)>=(t-q)(E-q). This retains the existing equivariance, irreducibility and full-spark hypotheses; they are not assumed for arbitrary incidence components.

Example (a,b,c)=(13,13,25), r=87, E=82, t=4,q=1,e=3,R=83,K=4: previous margin 0, new margin 57, while 92>=243 is false. This excludes the indicated hypothetical support dimension only, not all support cases.

## Exact arithmetic replay
Sample a=3..40, b=a..a+20, R in {max(1,floor(ab*j/20)):1<=j<=19} union {ab-1}, e=1..min(a-2,R). The following independent arithmetic code checked 311045 parameter sets, including 3103 with old margin <=0 and new margin >0. No Jacobian rank computation is claimed.

```python
count=strong=0
for a in range(3,41):
    for b in range(a,a+21):
        N=a*b; L=a+b-2
        for R in sorted({max(1,N*j//20) for j in range(1,20)} | {N-1}):
            K=next(k for k in range(1,a+1) if k*(a+b-k)>R)
            for e in range(1,min(a-2,R)+1):
                old=R*(2*K-e+1)-e*(N-e)
                new=(R-e)*(2*K-e+1)-e*(N-L-e-1)
                assert new-old==e*(L+e-2*K)
                assert K==a or new>=old
                if new>0:
                    assert 2*K-e+1>0
                    assert all((R-e)*(2*K-f+1)+(e-f)-f*(N-L-f-1)>0 for f in range(1,e+1))
                count+=1
                strong+=old<=0<new
print(count,strong)
```

Initial test incorrectly required nondecreasing margins when K=a; corrected to handle the automatic K=a branch. No new LOWER34/UPPER35 rank replay; no H2 changes, no Lean changes, no official submission. Remaining: audit the symmetric incidence hypotheses downstream, DEEP_CLUSTER, NEGATIVE_BEYOND, and the historically reported remaining 2757 auxiliary ranks.

Official page checked 2026-12-16: strict domain 4<=a<=b<c<(a-1)(b-1), literal grid D=2abc+1 and full affine tangent span; child R1.H1 proved, R1.H2 open. Reduction PR #186426 reported merged 2026-12-11. This lemma is not claimed to replace the integrated coverage proof.
