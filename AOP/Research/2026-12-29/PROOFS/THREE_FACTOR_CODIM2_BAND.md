# Three-factor codimension-two tangent band

Mathematical proof + finite modular certificates; no Lean check or priority claim. Uses the 4-tail/two-owner argument from the parallel four-factor codimension-two lane, adapted to two-factor prefixes via independent 4×4 and 3×6 cores. Integer rank calculations below actually executed by modular elimination in JavaScript; a Python reproducer is included for independent replay. No facts from unfinished H3 are imported.

## Theorem and how the upper critical rank is supplied

For sorted vector dimensions a≤b≤c, put M=ab, L=a+b−2, R=M−L−1, r=R−1, q=L+2, g=ceil(q/2). For a≥4, or a=3 and b≥6, if

    r−floor(r/g) ≤ c ≤ r,

then every secant of the Segre product has expected dimension. It is to be combined with the previously proved codimension-one band R−floor(R/(L+1))≤c≤R and the exact determinant/boundary results for c≥R. In this statement c>b automatically: if a≥4 then r≥3b−4 and g≥4, so c≥3(3b−4)/4>b for b≥4. If a=3,b≥6 then r=2b−3,g≥5 and c≥4(2b−3)/5>b. Thus these are balanced and avoid the known sporadic and odd-square three-factor exceptions. The small shape (3,5,6) is also all-rank nondefective via the explicit two witnesses below. (3,4,4) genuinely fails.

Let V=A⊗B and S span r independent rank-one points. Then Q=V/S has dimension q. The quotient of every restricted tangent U_i=(S+T_i)/S has dimension L, generically and simultaneously: fix p_i, and select the other r−1 pure points with independent images in V/T_i using spanning by pure tensors. This generic proof applies separately from the special seeds below. The special core/cluster construction proves that, in an open set of general r-tuples, any g of the conormal 2-planes U_i^⊥ span Q*. It suffices to exhibit the claim for one g-subset and permute/intersect the opens. On pivot charts the rank conditions are nonzero minors of rational functions, equivalently open polynomial conditions after denominators are cleared. The other marks of the special tuple need not realize generic local tangent rank. 

Write k=r−c. If k=0 take independent last vectors. If k>0, partition the r points into k groups of size at least g (k g≤r). For group I of size |I| place its last vectors in a disjoint (|I|−1)-dimensional block as basis plus basis sum. The sum over I of U_i⊗w_i has kernel identified with ∩_{i∈I} U_i, zero since the associated conormal planes include a spanning g-subset. The last-factor product rule independently supplies S⊗C^c. It follows that affine secant dimension at r is r(c+L), the expected dimension since Mc−r(c+L)=2r−k(L+2)≥0.

To finish all ranks, use the already proved codimension-one theorem if R≥(k+1)(L+1) (equivalent to c lying in that band). Otherwise r is the floor, unless perfect, and R=r+1 is the ceil, because R(c+L)−Mc=(k+1)(L+1)−R>0. At R take the preceding codimension-one general tuple with quotient dimension L+1 and any L+1 conormal lines independent. Partition the R points into k+1 blocks of sizes 2 through L+1, possible since R≤(k+1)(L+1) and 2(k+1)≤R (indeed k≤r/g, g≥4, r≥8). Give each block its basis plus sum last vectors again. If t is its size, its t normals are independent since any L+1 are independent; hence kernel dimension L+1−t and image dimension tL−(L+1−t)=(L+1)(t−1), full on the block. Thus R fills. Passing to smaller ranks from the direct sum at floor and larger ranks from a fill witness proves all ranks, including equality cases. This is pure tangent-rank arithmetic and characteristic-zero Terracini; it does not treat a loop of failed configurations as a counterexample.

## Core and quotient formula

Choose core a0×b0 =4×4 if a≥4; choose 3×6 if a=3,b≥6. Then M0=a0 b0=2q0 with L0=a0+b0−2 and q0=L0+2. Use chart coordinates A=(1,A_1,…,A_(a0−1),x_A) and B=(1,B_1,…,B_(b0−1),x_B). Keep the entire core rectangle, plus a pair of coordinates for each tail e in either axis where the other axis uses its first two basis coordinates. The retained chart is F(v,x)=(p(v),(x_e,x_e s_type(e))_e) with pure core p(v), s_A=B_1 and s_B=A_1. The omitted M−2q coordinate pure tensors give independent extra marks. In retained coordinates take q0 core marks with all tails zero, and one mark per tail with own x_e=1 and all other tails zero. There are q=q0+h seeds; combined with the extras the count is M−q=r. Core vectors are independent by the residue certificates, and tail vectors add independent pair blocks, so S has dimension r.

As in the 3×4 codim-one proof, the quotient dual can uniquely be written as core covector ℓ annihilating all core marks, and one scalar ρ_e for each tail. Its evaluation in the projected chart is
    ℓ(p(v)) + Σ_e x_e [−ℓ(p(v_e))+ρ_e(s_type(e)(v)−s_type(e)(v_e))].
For a base mark with tails zero one imposes all core derivative conditions on ℓ; for a tail owner f one imposes ℓ(p(v_f))=0 and the core derivative conditions in ker ds_type(f), then gets ρ_f uniquely from the remaining derivative. For other tail slots e its normal coefficients are given by
    ρ_e = ℓ(p(v_e))/(s_type(e)(v_f)−s_type(e)(v_e))
whenever noncolliding. These equations prove the conormal planes and all pole coefficients without implicit physical assumptions.

## Four-tail clusters and D-independent finite work

Reserve the number of tails of each type modulo 4. For each such residue use the corresponding fixed small configuration below. It has q_res=q0+h_res points and Q_res dimension q_res; its first g_res=ceil(q_res/2) base marks are selected, and their 2D conormals span Q_res*. The modular check also proves S rank and all residue normal dimensions. Each remaining type is split into disjoint clusters of 4 tails. At a cluster choose four core tuples with shared s_type, and choose the first two owners as selected. These two yield 4 rows; their core admissible covector spaces have dimension 2 at the limiting tuples, as witnessed in the finite check. Perturb the common scalar at cluster position i by iε. For selected owner j and target column i the scaled residue is zero if i=j (its own coefficient is regular), otherwise ℓ_j(p(v_i))/(j−i). The 4×4 residue block is invertible for the stated rational sample; both row bases at the sample are fixed by Gaussian pivot charts. Nonzero pivot and residue conditions therefore define a nonempty rational open on each cluster parameter space. Own scalar coordinate is one free common variable; other coordinates of the four points are independent, so all unintended scalar equalities are proper and can be excluded simultaneously, across all cluster and residue points. The same tuple spaces furnish all necessary generic configurations. 

Take 4 extra rows per cluster (two complete conormal planes) beyond a square nonzero minor of the residue selected conormals. Multiply each cluster row by ε and evaluate at ε=0. The rows at the residue points are regular; the scaled cluster rows vanish outside their own four positions, and in those positions they yield the invertible residue blocks. A block triangular nonzero minor results. Thus the selected conormals span dimension q=q_res+4 per cluster, using exactly g_res+2 per cluster=ceil(q/2) points, as required. This is the same rational specialization proof as the four-factor lane. Modular nonzero pivots lift: all ranks examined have the stated analytic upper bound, and choose the same nonzero pivots over rationals (not merely an unrelated generic pivot), so compatible nullspace bases reduce to the modular witnesses.

## Exact finite parameters and checker

Coordinates in every core tuple are (A_1,…,A_(a0−1),B_1,…,B_(b0−1)). Type zero is A and type one is B; A tails use B_1, B tails A_1. In residue configurations attach initial prefixes of reserved points of each type. Group conormal bases are taken by left-to-right first nonzero column/row pivot and then free variables in increasing order. Both cores' residue results satisfy S rank=q_res, each nullspace dim 2, the first floor(q_res/2) normal planes jointly independent, and the first ceil(q_res/2) normal planes spanning rank=q_res. The same four-tail induction preserves both conditions: use the corresponding independent starting rows and all newly selected cluster rows, which occupy independent scaled pivot blocks. After permuting and intersecting opens, any t selected normal planes then have span dimension min(q,2t). The independence check at floor was also executed in exact JavaScript modulo 251. For 4×4 the 16 residues are all pairs (i,j)∈{0,1,2,3}² for reserved A/B counts; for 3×6 the 4 residues are (0,j). Four-tail determinant anchors mod251 are 209 (4×4, type A), 72 (4×4, type B), 94 (3×6, type B).


~~~python
P=251
CORES=[{"a":4,"b":4,"base":[[91,24,50,4,109,108],[3,94,56,34,35,117],[102,33,37,108,1,38],[116,105,63,115,32,43],[49,7,46,38,98,105],[30,98,70,110,74,17],[26,54,58,83,90,4],[110,54,113,35,68,56]],"single":[[[117,63,69,69,125,39],[70,7,69,89,51,17],[81,69,16,95,64,71]],[[36,25,37,57,49,21],[95,60,88,49,109,100],[22,73,119,20,21,69]]],"clusters":[{"t":0,"v":[[27,73,51,99,63,125],[66,111,46,99,91,42],[79,93,33,99,97,15],[52,3,92,99,85,73]],"d":209},{"t":1,"v":[[29,30,8,108,22,100],[29,86,118,71,13,43],[29,102,72,24,83,106],[29,19,75,54,38,85]],"d":72}]},{"a":3,"b":6,"base":[[2,57,64,15,16,59,48],[67,42,45,28,21,42,63],[60,63,70,37,30,45,32],[47,66,9,24,59,4,67],[12,55,60,19,28,17,12],[31,50,23,44,43,44,41],[4,63,8,11,20,19,22],[53,2,15,56,23,40,9],[34,39,58,11,32,1,66]],"single":[[],[[65,54,35,44,31,64,43],[6,17,30,45,44,11,48],[39,50,55,30,1,36,57]]],"clusters":[{"t":1,"v":[[54,29,60,25,58,29,10],[54,8,23,10,35,2,7],[54,61,10,3,14,47,68],[54,46,15,18,25,48,61]],"d":94}]}]
CASE356=[[[8,21,16],[14,8,2,3,5],[7,2,22,15,9,25]],[[23,3,15],[19,15,12,21,19],[14,16,20,5,18,13]],[[22,1,14],[22,16,15,8,3],[24,8,8,9,4,10]],[[11,14,22],[10,25,9,11,22],[24,2,13,7,12,16]],[[20,4,17],[21,8,5,19,5],[7,19,1,16,16,22]],[[3,12,4],[14,6,15,11,21],[11,14,18,25,24,1]],[[21,24,19],[25,17,9,20,17],[23,15,20,24,8,18]],[[23,24,19],[15,11,20,2,5],[1,7,13,21,12,22]]]

def rref(rows,n):
    E=[[v % P for v in row] for row in rows]
    piv=[]; determinant=1; r=0
    for c in range(n):
        i=next((i for i in range(r,len(E)) if E[i][c]),None)
        if i is None:
            continue
        if i!=r:
            E[i],E[r]=E[r],E[i]
            determinant=-determinant
        a=E[r][c]
        determinant=determinant*a%P
        inv=pow(a,-1,P)
        for j in range(c,n):
            E[r][j]=E[r][j]*inv%P
        for k in range(len(E)):
            if k!=r and E[k][c]:
                t=E[k][c]
                for j in range(c,n):
                    E[k][j]=(E[k][j]-t*E[r][j])%P
        piv.append(c); r+=1
    return E,piv,determinant if len(piv)==n else 0

def ns(rows,n):
    E,piv,_=rref(rows,n)
    out=[]
    for c in range(n):
        if c in piv:
            continue
        v=[0]*n
        v[c]=1
        for i,j in enumerate(piv):
            v[j]=(-E[i][c])%P
        out.append(v)
    return out

def jet(u,a,b,types):
    ell=a+b-2
    A=[1]+u[:a-1]; B=[1]+u[a-1:ell]
    f=[x*y%P for x in A for y in B]
    d=[[ (B[j] if i==k+1 else 0) if k<a-1 else
         (A[i] if k<ell and j==k-a+2 else 0)
         for i in range(a) for j in range(b)] for k in range(len(u))]
    for e,t in enumerate(types):
        k=(a-1) if t==0 else 0
        x,s=u[ell+e],u[k]
        f.extend([x,x*s%P])
        for j,row in enumerate(d):
            row.extend([int(j==ell+e),s if j==ell+e else (x if j==k else 0)])
    return f,d

def verify(core):
    a,b=core["a"],core["b"]; ell=a+b-2; q0=ell+2; w0=a*b
    B=core["base"]; A,C=core["single"]
    for k in [0,a-1]:
        assert len({x[k] for x in B+A+C})==len(B)+len(A)+len(C)
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h=s+t; types=[0]*s+[1]*t; q=q0+h; w=w0+2*h; g=(q+1)//2
            us=[x+[0]*h for x in B]
            us += [x+[int(i==j) for j in range(h)] for i,x in enumerate(A[:s]+C[:t])]
            D=[jet(u,a,b,types) for u in us]
            S=[f for f,_ in D]
            assert len(rref(S,w)[1])==q
            normals=[ns(S+d,w) for _,d in D]
            assert all(len(z)==2 for z in normals)
            assert len(rref([v for z in normals[:g] for v in z],w)[1])==q
            assert len(rref([v for z in normals[:q//2] for v in z],w)[1])==2*(q//2)
    base=[jet(u,a,b,[])[0] for u in B]
    for c in core["clusters"]:
        typ,pts,det=c["t"],c["v"],c["d"]
        k=(a-1) if typ==0 else 0
        assert len({x[k] for x in pts})==1
        assert len({x[0 if typ==0 else a-1] for x in pts})==4
        data=[jet(x,a,b,[]) for x in pts]
        normals=[ns(base+[f]+[v for j,v in enumerate(d) if j!=k],w0) for f,d in data]
        assert all(len(v)==2 for v in normals)
        rows=[[0 if i==j else sum(a*b for a,b in zip(z,f))*pow((j-i)%P,-1,P)%P
               for i,(f,_) in enumerate(data)] for j in range(2) for z in normals[j]]
        assert rref(rows,4)[2]==det

def verify_356(r):
    C=[]
    for a,b,c in CASE356[:r]:
        for d,n in enumerate([3,5,6]):
            for e in range(n):
                C.append([(((1 if d==0 else a[i])*(1 if d==1 else b[j])*
                            (1 if d==2 else c[k])) % P) if [i,j,k][d]==e else 0
                          for i in range(3) for j in range(5) for k in range(6)])
    return len(rref(list(zip(*C)),len(C))[1])

for core in CORES:
    verify(core)
assert [verify_356(r) for r in [7,8]] == [84,90]
print("20 residue cores, 3 pole determinants, and the (3,5,6) two ranks verified.")
~~~

The (3,5,6) witnesses are ordered: at r=7 the first 7 points attain 84=7(3+5+6−2); all 8 give full 90. Thus the generic floor/ceil arguments apply. The exact target formula and generic/affine conversion are the same as above. Primary prior and method attribution: AOP, https://arxiv.org/pdf/math/0607191; the simultaneous quotient conormal/four-tail cluster idea is the parallel four-factor team's proof; the two core choices, coordinate projections, and arithmetic data here are newly prepared for the present project, not asserted to supersede unknown prior literature.

Replay erratum: root independently passed the 20 core and 3 pole stages; the original Python explicit finite-shape helper omitted the required column count n in its rref call. This checker now passes len(C), the actual number of Jacobian columns; no witness, matrix shape, or theorem changed.
