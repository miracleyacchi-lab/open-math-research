# Exact cyclic-graph rank model for genuine nonconic a3 tensors

This is an exact specialized tangent dimension for three-factor tensors, not a generic-rank formula outside verified witnesses. It enables combinatorial searches without arbitrary normal planes. All factors below are actual Segre parameters.

Let dimensions (3,b,c) and r≥max(b,c). Choose subsets E,F of Z/r of sizes b,c, and integer d in 1..r−1. Let the marked t_i be all r distinct complex r-th roots of unity. Put actual A-points x_i=(1,t_i,t_i^d), B-points y_i=(t_i^e)_{e∈E}, C-points z_i=(t_i^f)_{f∈F}. The B,C column-evaluation matrices Y,Z have full rank by Fourier Vandermonde (notice E,F need not be consecutive).

Let H=(H_0,H_1,H_2) be a dual triple of b×c matrices, and M_j=Y H_j Z^T. Matrices M_j belong to U⊗V, where U,V are the column spaces of Y,Z. Their diagonals vanish by the actual full A-arm conditions. The B/C-arm vanishing conditions are exactly
    M_0+D_t M_1+D_{t^d} M_2=0,
    M_0+M_1D_t+M_2D_{t^d}=0.
For i≠j subtraction gives M_1=−K⊙M_2, with K the entrywise divided difference (t_i^d−t_j^d)/(t_i−t_j)=Σ_{k=0}^{d−1} t_i^k t_j^{d−1−k}. At the diagonal the same matrix equality holds since both M_1,M_2 diagonals vanish, irrespective of the diagonal K. Conversely take any M=M_2∈U⊗V with zero diagonal and K⊙M∈U⊗V, and set M_1=−K⊙M. The common value M_0 from the two displayed expressions exists. Its first expression puts row space inside V; its second sets column space inside U. Therefore M_0∈U⊗V, has zero diagonal, and the original H_j are uniquely recovered by full rank of Y and Z. Hence these conditions characterize the true affine conormal.

Fourier expand M as coefficients of P(T,S) supported in E×F, modulo T^r−1 and S^r−1. Its diagonal vanishing is P(T,T)=0 mod T^r−1. For every total residue n∈Z_r, let p_i be coefficient of T^i S^(n−i); its support is
    I_n={i∈E:n−i∈F}.
The diagonal condition is Σ_i p_i=0. Multiplication by K maps this residue to n+d−1, with coefficient q_i=Σ_{k=0}^{d−1}p_{i−k}, cyclic indices. Its support must be
    J_n={i∈E:n+d−1−i∈F}.
Since p has zero sum, choose a cyclic antiderivative g modulo constants, p_i=g_i−g_{i−1}. Then q_i=g_i−g_{i−d}. Thus the required equations are precisely equality constraints on g along the edges of a finite graph with r vertices:
    i↔i−1 for i∉I_n;
    i↔i−d for i∉J_n.
The dimension for this residue is the number of connected components minus one (quotient by constant g). Total AFFINE conormal dimension of the specified actual Segre tuple is exactly the sum over n. Therefore whenever this integer sum equals max(0,3bc−r(b+c+1)), the general secant has expected dimension at that rank. If it is larger, it is a limitation of this specialization, not a generalized AOP defect.

Example: b=c=2N even, r=3N, E=F={0,1 mod3}, choose d=3q+2. For n≡0, the graph components reduce to cyclic connectivity of shifts q on N blocks: step1 edges link each group of 3, step d connects it to another at shift q. For n≡1 the group consists of one 2-vertex step1 pair and an isolated vertex; step d routes between the pairs with shift 2q+1. For n≡2 step1 groups are {1_k,2_k,0_(k+1)} and step d connects via q+1. Thus all graphs connected iff gcd(q,N)=gcd(2q+1,N)=gcd(q+1,N)=1; if gcd(N,6)=1 an admissible q exists by CRT (for each p|N avoid 0,−1,−1/2). This agrees with the known even-square true ceiling; it is an illustration, not claimed novelty. Contiguous E,F were tested arithmetically for 3≤b≤25,b≤c≤2b−2; only 23 of 299 formats had both critical ranks certified by some single d at each rank; unbalanced-edge overlap significant. Thus contiguous one-monomial specialization alone is insufficient in the central region; arbitrary support and/or multiple monomials remain meaningful routes.

Executable component-count helper (Python):
~~~python
def cyclic_loss(b,c,r,d,E=None,F=None):
    E=set(range(b)) if E is None else set(E)
    F=set(range(c)) if F is None else set(F)
    assert len(E)==b and len(F)==c and 1<=d<r
    assert all(0<=i<r for i in E|F)
    answer=0
    for n in range(r):
        p=list(range(r))
        def find(i):
            while p[i]!=i:
                p[i]=p[p[i]]; i=p[i]
            return i
        def union(i,j): p[find(i)]=find(j)
        for i in range(r):
            if i not in E or (n-i)%r not in F:
                union(i,(i-1)%r)
            if i not in E or (n+d-1-i)%r not in F:
                union(i,(i-d)%r)
        answer+=len({find(i) for i in range(r)})-1
    return answer
~~~

## Multi-monomial arbitrary first-coordinate values: exact integer matrix witness

Replace t_i^d by f(t_i)=Σ_{d=0}^{r−1} α_d t_i^d with arbitrary integer α. The same true quotient proof gives M_1=−K⊙M_2 with K(T,S)=Σ_{d≥1}α_d Σ_{k<d}T^k S^{d−1−k}. Work modulo T^r−1,S^r−1. For each total residue n, list S_n={(i,j)∈E×F:i+j≡n}; the diagonal equation is the sum of its coefficients zero. Use independent unknowns given by the difference between each other coordinate of S_n and one fixed anchor coordinate of S_n. Every S_n is nonempty when b+c>r. To enforce support of K P in E×F, impose the coefficient outside E×F at each output pair (u,v). Multiplication coefficient from input (i,j) equals α_{x+y+1} if x=(u−i mod r), y=(v−j mod r), and x+y≤r−2, else zero. Subtract the coefficient of the anchor. The resulting integer matrix has r²−bc rows and bc−r columns. The affine conormal dimension of the **actual complex tuple** is nullity of this matrix. An exact full-expected lower rank over any finite field lifts by nonzero integer minors to this complex system and hence to a true complex rank-one tangent witness. No existence of r-th roots in the verifying finite field is required; the invertible Fourier change of coordinates was over C and this matrix is integer.

The sibling AOP-2-A3-MultiMonomial-Fourier-Exact-Certificates.json stores eight actual successful integer support/α certificates: (b,c;r)=(6,9;10) corank2, (10,10;15) 0, (10,13;17) 0, (18,21;28) 14, (20,23;31) 16, (20,23;32) 0, (20,25;32) 28, (20,25;33) 0. In each case this is exactly the expected affine conormal. All were executed over GF1009 exact pivots (literal arrays retained). The single-monomial support scout was merely a way to choose candidate E,F; these successes require no hypothesis that its graph rank was optimal. In particular the (20,23) even gap3 and (20,25) gap5 examples have both critical ranks exactly witnessed (the first one's ceiling independently known by the gap3 strip proof). No general even gap3 or gap5 claim follows from these finite witnesses. The true a3 odd-square case b=c=15 was not certified by this scout and the corank observed there is not asserted generic.

Standalone raw replay:
~~~python
import json,sys
from pathlib import Path
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name(
    "AOP-2-A3-MultiMonomial-Fourier-Exact-Certificates.json")
D=json.loads(path.read_text(encoding="utf-8"))
p=D["prime"]
inv=[0]+[pow(v,-1,p) for v in range(1,p)]
def pivots(M,n):
    h=0; cols=[]
    for j in range(n):
        k=next((k for k in range(h,len(M)) if M[k][j]),None)
        if k is None: continue
        M[h],M[k]=M[k],M[h]
        w=inv[M[h][j]]
        for s in range(j,n): M[h][s]=M[h][s]*w%p
        for k in range(h+1,len(M)):
            if M[k][j]:
                w=M[k][j]
                for s in range(j,n): M[k][s]=(M[k][s]-w*M[h][s])%p
        h+=1; cols.append(j)
        if h==len(M): break
    return cols
for C in D["certs"]:
    b,c,r=C["b"],C["c"],C["r"]
    E,F=set(C["E"]),set(C["F"])
    alpha=C["coeff"]
    G=[[] for _ in range(r)]; out=[]
    for i in range(r):
        for j in range(r):
            if i in E and j in F: G[(i+j)%r].append((i,j))
            else: out.append((i,j))
    assert all(G)
    cols=[(L[0],q) for L in G for q in L[1:]]
    def coeff(u,v,q):
        x=(u-q[0])%r; y=(v-q[1])%r
        return alpha[x+y+1] if x+y<=r-2 else 0
    M=[[(coeff(u,v,q)-coeff(u,v,h))%p for h,q in cols] for u,v in out]
    assert len(M)==C["rows"] and len(cols)==C["cols"]
    found=pivots(M,len(cols))
    assert found==C["pivots"]
    corank=len(cols)-len(found)
    assert corank==C["corank"]==max(0,3*b*c-r*(b+c+1))
    print(3,b,c,r,corank)
~~~
This compact matrix is the exact original tangent conormal through the Fourier model, not a surrogate independent subspace assignment.
