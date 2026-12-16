# Audit 02: four-row ordinary branch and asymmetric polynomial-bin budget

2026-12-16 JST. Target: Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3. Candidate 406860f29b06ae98dba887dbedf753496ea0803d. Reviewed full EVEN_FOUR.md and odd-four.md at 58927f725f961e631b70391e5c009c50cb93fe14 (blobs addb37f1367d04032197159269b435f84294619b and 50b82054c0e270f111cf9e0fc078f954bb8ab08c), and paper/FOUR_ORDINARY.md (blob 5cc07c36828d234e80de1ce22e13e585f4857ad9). Local audit, not certification of the whole graph.

## 1. Independent proof of the two even zero-marker edges

Let a=4, b>=4, c=b+1 or b+2, r=2b. Split A into planes G,H with b labels each. In either group the first factors have distinct projective directions and the middle factors span B. A conormal's G component vanishes identically at every G third vector: for i!=j the B-arm of i and C-arm of j evaluated at the other label's middle/third factor give two scalar equations at y_j,z_i with independent plane factors x_i,x_j; for i=j use the A-arm. Span of the y_j finishes the assertion. Likewise for H. Hence F_H is a map C/span(H third factors) -> K_H, where K_H annihilates the b H pair products; the dimensions are l=c-b in {1,2} and b.

For one directional test choose the quotient P:H tensor B -> C^b with P_1=I and P_2=S, the cyclic shift of b basis vectors. S has b distinct nonzero eigenvalues over C; for each eigenvector v of eigenvalue lambda the rank-one product (-lambda,1) tensor v lies in ker P. These b products are independent and span the kernel. They realize actual H labels with distinct first directions and middle factors spanning B. Choose independent H thirds. For G choose middle vectors e_i; the third projections zeta_i into the residual l-space can be arbitrary. With X_i the row functionals of F_H in quotient coordinates, the actual A-arms require X_i(zeta_i)=X_(i+1)(zeta_i)=0, cyclically. For l=2 choose adjacent zeta vectors independent; for l=1 choose all nonzero. Thus every X_i=0. This gives a nonempty full-rank open for this directional test. Exchange G,H to get another nonempty open on the SAME irreducible split-label space. Intersect the opens and rank/distinctness conditions. The undeformed actual tangent map is onto. Both edges follow without a marker, finite certificate, or imported boundary theorem. Apply the standard determinant grid bridge.

For the odd unpaired D=0 F_H direction, use k=b-1 and P_1=[I_k 0], P_2=[S_k 0]. The k eigenvector products and two independent products on the extra middle axis span the (b+1)-dimensional kernel; the two extra first directions can be chosen distinct from the existing ones. This realizes the rectangular pencil, and the first k ordinary G labels suffice to kill the residual l=2 rows by the same cyclic argument. This is only one direction of the odd case; its other direction uses the following lemma.

## 2. Uniform asymmetric bin-budget lemma

Take K unknown columns of length l, d>=3 bins, K>=d, D=d-2 markers, B>=K+d-3 retained middle coordinates, n=B+D labels. Assume nd>=Kl. Write M=ceil(Kl/d)<=n and M=q*l+v, 0<=v<l, q>=1. If v=0 or q>=ceil(K/d), partition K into d positive balanced widths <=q. Sum of widths K. Otherwise K>=qd+1 and M<(q+1)l. The number ceil(Kl/M) of nonempty consecutive bins is >=3 because Kl/M>(qd+1)/(q+1)>=2. The first two bins are complete and have widths >=2. Total incidences <=K+d-1 (each cut adds at most one). Reserve the first two complete bins for ordinary rows and pad the derivative bins by zeros. For reserved widths N1,N2 the initial block has e=B-sum(derivative widths)>=N1+N2-2>=max(N1,N2). In the balanced case e>=N1+N2+d-3>=max(N1,N2). At least one derivative width is positive. The first reserved width <=ceil(n/l), so the optional rank restriction in odd-four section 4 is also respected.

This is sufficient for actual row realization even at B=K+d-3. Reorder derivative widths decreasingly, put u=1+max(width), and put initial e exponents before the retained derivative blocks, each followed by a marker. Exponent count B+D=n. The first marker a_1=e+max(width)>=u-1. For distinct nonzero t_i, H(T)=product(T-t_i), P_s=polynomial part of H(T)/T^(n-s), the P_s are monic of degree s and form an interpolation basis. Let w_a extract the P_a coefficient and y_i consist of P_s(t_i) at retained exponents. Then w_a form a kernel basis of Y. Modulo H, T P_s=P_(s+1)+constant, with P_n=H; induction gives a correction of degree <j to T^j P_s (omit the leading term if s+j>=n). For j<=u-1<=a_1 this gives sum_i w_(a,i)t_i^j P_s(t_i)=1_(s+j=a). Use perturbation x'_i=t_i^u h_1; completing the divided-difference row with its own A-arm derivative gives successive powers on its preceding block, with a common nonzero t_i factor. There are no later-block or initial-block entries. Scale the P_1 images of derivative block j by epsilon^(D-j+1) and divide its row by that scale and common t_i power. Earlier-block contamination and derivative-block contributions to the ordinary rows vanish. The initial block has enough monic basis elements for both ordinary polynomials by separate P_1,P_2 projections. Ignore empty derivative bins. Thus all requested ordinary bin polynomials are obtained in a limit of genuine rows, and the polynomial endpoint argument of EVEN_FOUR section 3 applies without changing dimensions. This explicitly verifies the one-coordinate-short ordinary budget. It does not replace the paired-label realization.

## 3. Odd paired arithmetic

For r=2m+1, n=m+1, D=m-b, d=D+2, k=b-D-1, l=c-n, delta=kl-md, sigma=r(b+c+2)-4bc, algebra gives sigma=3D+3-l-2delta and second surplus=sigma+delta. If delta<=0 then l<=md/k<=3D+3 since k>=d and m=k+2D+1; second surplus is nonnegative. If delta>0 then l>d, so l>=D+3 and delta<=D by sigma>=0. k=d would force l>m, contrary to r>c. Thus k>=D+3 and delta<l. For m=q*l+v, v!=0 since otherwise l divides delta. If q=1, v=m-l>=3D+4-l>=2delta. If q=2, k<3d+1 because m<3l and delta<l, hence k<=3d, giving l>d+(2D+1)/3>(3D+3)/2 and 2delta<=3D+3-l<l. If q>=3, (q-1)floor(l/2)>=l-1>=delta. These are the exact multiplicity budgets for the factorized polynomial module. For a0=ceil(n/(l+1)), if k>=D+4 then n/(l+1)<=(k+2D+2)/(D+4)<=k-D-1. If k=D+3 then l>3D+1, so n/(l+1)<=2=k-D-1. Consequently k+1-a0>=d and b-a0>=delta. This independently verifies the arithmetic, not all paired geometry.

## 4. Independent regression (not a proof assumption)

The following Python regression was run for b=4..200, all strict c.
```python
from collections import Counter
def cd(x,y): return (x+y-1)//y
def bins(K,l,d,B,n):
    assert K>=d>=3 and B>=K+d-3 and n==B+d-2
    M=cd(K*l,d); q,v=divmod(M,l)
    assert M<=n and q>=1
    if v==0 or q>=cd(K,d):
        base,rem=divmod(K,d)
        widths=[base+1]*rem+[base]*(d-rem)
        assert 1<=min(widths)<=max(widths)<=q
        res=widths[:2]; der=widths[2:]
    else:
        widths=[cd(min(j+M,K*l),l)-j//l for j in range(0,K*l,M)]
        assert 3<=len(widths)<=d and sum(widths)<=K+d-1
        assert min(widths[:2])>=2
        res=widths[:2]; der=widths[2:]+[0]*(d-len(widths))
        assert res[0]<=cd(n,l)
    assert B-sum(der)>=max(res) and len(der)==d-2 and max(der)>0
counts=Counter()
for b in range(4,201):
    for c in range(b+1,3*(b-1)):
        r=cd(4*b*c,b+c+2)
        assert 2*b<=r<=3*b-2 and c<r<=b+c
        m=r//2; D=m-b; d=D+2
        if r%2==0:
            k=2*b-m; l=c-m
            assert D>=0 and k>=d and l>=1 and m*d>=k*l
            if D==0:
                assert c in (b+1,b+2); counts['even D=0']+=1
            else:
                bins(k,l,d,b,m); counts['even D>0']+=1
        else:
            n=m+1;k=b-D-1;l=c-n;delta=k*l-m*d
            sigma=r*(b+c+2)-4*b*c
            assert c>b+2 and k>=d and 0<l<m
            assert sigma==3*D+3-l-2*delta>=0
            assert n*(d+1)-(k+1)*(l+1)==sigma+delta>=0
            if delta<=0:
                if D==0:
                    assert c==b+3 and l==2; counts['odd ordinary D=0']+=1
                else:
                    bins(k,l,d,b,m); counts['odd ordinary D>0']+=1
                bins(k+1,l+1,d+1,b,n)
            else:
                assert 1<=delta<=D and k>=d+1 and l>d
                q,v=divmod(m,l)
                assert q>=1 and v>0 and delta<l
                if q==1: assert v>=2*delta
                elif q==2: assert l>2*delta
                else: assert (q-1)*(l//2)>=delta
                a0=cd(n,l+1)
                assert k+1-a0>=d and b-a0>=delta
                bins(k+1,l+1,d+1,b,n)
                counts['odd paired']+=1
                counts['paired q='+str(min(q,3))+' (3 means >=3)']+=1
print(counts)
```

Observed: even D=0 394; even D>0 19605; odd ordinary D=0 197; odd ordinary D>0 17812; odd paired 1392 (q=1 538; q=2 338; q>=3 516). Total 39400. Initial b<=1200 attempt timed out, no result claimed there. No rank tests claimed in this run. Universal arguments above do not depend on enumeration. The remaining 3031 LOWER34 component tests, complete paired geometry, and other infinite-range branches are not certified by this audit. No Lean/H2 or official-repo changes. The 5-commit diff since the preceding audit adds paper and partial Lean files; this run did not test those Lean files. Official H3 R1.H1 proved; R1.H2 open at time of check.