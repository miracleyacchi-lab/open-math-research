# Central binary Hamming-neighbor frame with fixed centers, a≥5 (and a=3)

2027-01-01. New exact actual finite-base plus uniform symbolic induction. This is CENTRAL geometry for future a≥3 baseline owner groups. It is not yet a full mixed residual/Gale theorem. Fix coordinate centers at the a neighbors of a common binary word (not generic free centers); their actual projected tangent planes retain full width and common intersection only one literal base radial class. We prove for a=3 directly and ALL a≥5. a=4 deliberately excluded (small modular tests did not give rank4, not a claimed proof of general obstruction). 

## 1. Actual setup and equivalent edge linear algebra

Take core of a actual binary vector factors, each basis e0,e1. Binary coordinate pure words indexed subsets of [a]. Fix a ordinary center labels at singleton words {i}. Their true affine tangent T_i consists of coordinates {i}, empty word v, and all two-element words {i,j}, j≠i. Literal coordinate pure radials: all words of weight≥3, and all a singleton center words. Remaining quotient before additional radials has basis v and e_{ij}=coordinate word {i,j}, 1≤i<j≤a. Put e=binom(a,2). Any actual pure mark
    p(x)=⊗_{i=1}^a(e0+x_i e1)
has projected vector v+Σ_{i<j} x_i x_j e_{ij}. 

We seek r=e−a such actual additional radials, with their edge coefficient rows x_i x_j independent. Then total S dimension 2^a−a−1, quotient dim a+1, base class v nonzero (independent edge rows prevent v alone from radial span). A normal annihilating T_i has zero v coefficient and zero coefficients of edges incident i. The edge component F is an off-diagonal quadratic form F(x)=Σ f_{jk}x_j x_k annihilating all r rows, lies in a-dimensional E. If for each i the space of F∈E with all edges incident i zero is exactly a line <F_i>, and these a lines have independent representatives, then true selected projected tangent widths a and common intersection exactly span(v). Correct: annihilator of their sum in (a+1)-dim W has codim a, and v in all. All radials and tangent arms actual. At a=3 r=0, each normal is complementary opposite edge, independent, result immediate. For a≥5 prove induction.

## 2. Induction invariant and exact base a=5

Let E dim a with basis normals F_i as above. Distinguish vertex a and two indices j,l distinct among 1..a−1. Define the (a−1)×(a−1) matrix
    M_{ki}=F_i(e_k−e_a)=−f_{i,ka},  k,i=1..a−1,
where f_{i,ka} coefficient of edge {k,a}. M invertible because old normal basis and line F_a annihilating all star-a edges. Require also
    (M^{-1})_{jj}≠0, f_{a,jl}≠0, f_{j,la}≠0.          (I)
These are maintained explicitly, not inferred generically.

Actual base a=5, e=10,r=5, these fixed five integer pure products x:
    [1,2,3,4,5]
    [2,1,4,3,6]
    [3,5,2,7,1]
    [1,3,5,2,8]
    [4,2,1,6,3]
At GF1009, edge column order (12,13,14,15,23,24,25,34,35,45), actual row rank5. Each normal line dimension1; normalized modular representatives:
    F1: [0,0,0,0,853,999,264,439,750,1]
    F2: [0,1007,161,802,0,0,0,658,575,1]
    F3: [126,0,904,728,0,126,559,0,0,1]
    F4: [980,257,0,8,902,0,391,0,1,0]
    F5: [168,467,23,0,72,851,0,1,0,0]
Rank5. M modulo1009:
    [0,207,281,1001]
    [745,0,450,618]
    [259,434,0,1008]
    [1008,1008,1008,0]
rank4. For distinguished a=5, j=1,l=2, diagonal cofactor rank3, f_{5,12}=168, f_{1,25}=264 nonzero. Use ordinary rational kernel charts of each 5×6 complement-edge constraint matrix; modular nonzero pivot and normalization coefficient1 guarantee rational normals lifting the displayed modular normalized lines (denominators invertible mod1009). Thus all rank and (I) nonzeros over C; no probabilistic extrapolation. Exact independent replay data below.

## 3. Symbolic actual induction a→a+1

Append one actual binary center factor. Retain old r pure radial labels with new coordinate x_{a+1}=0 (e0), plus all prescribed coordinate radials for the new a+1 setup. Need add exactly a−1 non-coordinate pure labels because e'−(a+1)−(e−a)=a−1. Choose actual labels with new coordinate x_{a+1}=1, old-coordinate vector u_k for k=1..a−1. Start u_k^0=e_k−e_a and perturb only one:
    u_j=u_j^0+τ u_l^0, all other u_k=u_k^0.
For every τ these a−1 vectors are independent and span hyperplane w^⊥, w=(1,...,1). New edge coefficient rows of these added radials equal u_k in the new-edge columns. Old rows have zero in those columns, so all new+old edge coefficient rows independent. E_new dimension a+1. An element of E_new is pair (F,g) with F∈E old edge form, g∈C^a coefficients of edges {i,a+1}, subject to
    F(u_k)+g·u_k=0 for every k.
For each F there is unique solution g0(F) with g_a=0 (independent u on w^⊥, restriction to g_a=0 iso); all other solutions g0(F)+λw. For unperturbed k≠j, g0(F)_k=f_{ka}(F). Perturbed row:
    g0(F)_j=−F(u_j^0+τu_l^0)+τ F(u_l^0).
Each OLD owner i has new normal line represented by
    \hat F_i=(F_i, g0(F_i)−g0(F_i)_i w).
Indeed old incident-edge vanishing forces old F multiple of F_i, new incident edge requires g_i=0; if F=0 then g=λw and g_i=0 ⇒ zero. Thus exact lines. For i≠j, g0(F_i)_i=0 (including i=a); for i=j use F_j ignores variable x_j, so F_j(u_j^0+τu_l^0)=−τ(1+τ) f_{j,la}, F_j(u_l^0)=−f_{j,la}, giving exact
    g0(F_j)_j = τ² f_{j,la}.                         (1)

New owner a+1 normal line has all g=0, hence F_new∈E annihilating all u_k. Old M invertible at τ0, so a−1 new evaluation rows independent for finite sufficiently small τ. Unique normalized F_new=F_a+Σ_{i<a} β_i(τ) F_i. Let M(τ) rows F_i(u_k), columns i<a. The only nonzero eval of F_a in these rows is row j, τ f_{a,jl}, because F_a ignores x_a. Thus exactly
    β=−τ f_{a,jl} M(τ)^{-1} e_j,
and by (I) β_j nonzero for all sufficiently small nonzero τ. 
The combination of the a old extended normals with coefficients 1 at a and β_i at i<a has F-part F_new. Its g-part equals 
    g0(F_new)−Σ_i β_i g0(F_i)_i w
    = −β_j τ² f_{j,la} w ≠ 0,
where β_a convention 1, g0(F_new)=0 from its eval zero, and (1). Therefore (F_new,0) does not belong to span of the old extended normals. All a+1 actual true normal lines independent. This is actual nonzero rational leading Schur expression, no approximate rank arithmetic. 

## 4. Induction invariant propagates exactly

Use new distinguished vertex a+1, new j'=a, new l'=old j. The new evaluation matrix M' of previous a extended normals on edges to a+1 (negated coefficients g) is invertible because all a+1 normals independent and new owner's normal is exactly its kernel line on that star. At τ=0, its submatrix excluding index a is, up to overall sign, previous invertible M (g0(F_i)_k=f_{i,ka}, no diagonal corrections at τ0). Thus finite-small τ the diagonal cofactor (M'^{-1})_{a,a}≠0.

New F_new coefficient on old edge {a,j} is nonzero: for unchanged rows k≠j, F_new(u_k^0)=0 implies f_new,ka=0. Changed eval at j:
    0=F_new(u_j^0+τu_l^0)
      = τ f_new,jl−(1+τ)f_new,ja−τ(1+τ)f_new,la
      = τ f_new,jl−(1+τ)f_new,ja.
As τ→0, f_new,jl→f_{a,jl}≠0. Hence f_new,aj=τ f_new,jl/(1+τ)≠0 finite small nonzero. And old distinguished normal extended \hat F_a has coefficient on edge {j,a+1} equal g0(F_a)_j=−τ f_{a,jl}≠0 (since g_a chosen0 and no correction for i=a). Thus all conditions (I) for next a+1 with (distinguished new, pivot old a, auxiliary old j) hold simultaneously for sufficiently small finite nonzero τ. Every addition is actual pure product p(u_k,1); old products extended x_new=0 are actual; all outside-coordinate radials valid. This finishes uniform induction for ALL a≥5, not a scan.

## 5. Exact base replay (fixed integer data, no random generation)

The following Python integer-modular code independently reconstructs base normal lines and all stated pivots. Output expected as given. It uses no external libraries.

```python
from itertools import combinations
p=1009
a=5
xx=[[1,2,3,4,5],[2,1,4,3,6],[3,5,2,7,1],[1,3,5,2,8],[4,2,1,6,3]]
ed=list(combinations(range(a),2))
A=[[x[i]*x[j]%p for i,j in ed] for x in xx]
def ker(M,n):
    M=[[v%p for v in row] for row in M]
    r=0; piv=[]
    for c in range(n):
        z=next((k for k in range(r,len(M)) if M[k][c]),None)
        if z is None: continue
        M[r],M[z]=M[z],M[r]
        d=pow(M[r][c],-1,p)
        M[r]=[v*d%p for v in M[r]]
        for k in range(len(M)):
            if k!=r:
                d=M[k][c]
                M[k]=[(u-d*v)%p for u,v in zip(M[k],M[r])]
        piv.append(c);r+=1
        if r==len(M):break
    basis=[]
    for c in range(n):
        if c in piv:continue
        v=[0]*n;v[c]=1
        for k,j in enumerate(piv):v[j]=-M[k][c]%p
        basis.append(v)
    return r,basis
assert ker(A,10)[0]==5
F=[]
for i in range(a):
    cols=[j for j,e in enumerate(ed) if i not in e]
    rk,N=ker([[row[j] for j in cols] for row in A],len(cols))
    assert rk==5 and len(N)==1
    f=[0]*10
    for j,v in zip(cols,N[0]):f[j]=v
    F.append(f)
assert ker(F,10)[0]==5
M=[[-f[ed.index((k,4))]%p for f in F[:4]] for k in range(4)]
assert ker(M,4)[0]==4
assert ker([row[1:] for row in M[1:]],3)[0]==3
assert F[4][ed.index((0,1))]==168
assert F[0][ed.index((1,4))]==264
print("base rank 5, each normal dim1, normal rank5, star rank4, diagonal cofactor rank3, coefficients168/264: PASS")
```

This base independently certifies a5. Mod4 diagnostic samples elsewhere not proof of failure; theorem excludes a4. Result central frame with genuinely fixed Hamming-neighbor centers for all a≥5 and a3. Remaining future work: exploit this central quotient in full a-owner compound with noncenter graph relations and prove simultaneous extra residual visibility, whole marked rank not claimed by this source.
