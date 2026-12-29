# Three-factor codimension-three near-edge band

Status: mathematics with exact small arithmetic certificates, not yet Lean checked or a literature priority claim. The coordinate projection and pole setup is the same as AOP-2-Three-Factor-Codim2-Band.md; here the quotient conormal is a 3-plane and clusters contain nine tails, with three selected owners. Exact JavaScript modular rank calculations executed for 90 residue cores, three 9×9 cluster determinants, and four finite formats. Equivalent Python replay below reuses the existing codim2 definitions. H3 not used, edited, or reactivated.

## Theorem (after lower bands are combined)

Let 3≤a≤b≤c, M=ab, L=a+b−2, R=M−L−1, r=R−2=M−L−3, q=L+3 and g=ceil(q/3). If a≥4,b≥5 or a=3,b≥8, all secants have expected dimension for

    r−floor(r/g) ≤ c ≤ r.

This adjoins the previously proved codim1 and codim2 bands to give a contiguous near-edge range. Additional small shapes (4,4,5), (3,6,6), (3,6,7), (3,7,8) have explicit finite witnesses here. The earlier (3,4,4), (3,5,5) exceptions are not included. This does not cover c below the new band. No balanced exceptional format can occur in these core domains and band: for a≥4,b≥5, r≥3b−5 and g≥4, so c≥3(3b−5)/4>b; for a=3,b≥8 r=2b−4 and g≥4, so c≥3(2b−4)/4>b. They are balanced because c<R.

At r rank benchmark, the circuit reduction gives independent tangents when r−c groups can each have g members, because any g generic conormal 3-planes span Q*. The precise deficiency room is

    Mc-r(c+L)=3r-(r-c)(L+3)≥0.

Proof details: for a generic r-tuple of rank-one vectors p_i∈V=A⊗B, their span S has dimension r and every quotient tangent U_i=(T_i+S)/S has dimension L, by simultaneous quotient-open selection. The quotient dimension is q. Establish a designated set of g conormal 3-planes spanning Q* (below), then get every subset by permuting/intersecting the opens. Partition into r−c groups of size≥g (if c=r use independent last vectors); give each group's last factor basis plus the basis sum in a disjoint |I|−1-dimensional block. The sole-relation kernel is ∩_{i∈I}U_i=0. Separately the product rule supplies S⊗C^c. Hence exact r(c+L).

To deduce all ranks, one must not call r the floor unless it actually is. Instead use known adjacent fixed-rank facts: r+1=R−1 achieves expected rank for every c in the larger domains by AOP-2-Three-Factor-Codim2-Mixed-Circuits.md; rank R likewise achieves expected rank for every c here (codim1 hyperplane conormals every subset have span min(t,L+1); balanced group sizes are both ≤L+1 or both ≥L+1, so the single-circuit ranks are respectively all surjective or all injective). For very small c the codim1 claim follows by last-axis projection from ceil(R/2) which already fills, and for c≥R choose independent vectors. Finally rank R+1=M−L always fills when c≤R+1 by the quotient-open construction of the preceding notes. Since the floor ≥r and the ceil ≤R+1 for all c in the displayed band, these adjacent validated ranks cover them. Perfect shapes use a single witness; deleting direct-sum summands or adding further points propagates lower and higher ranks. This combines only unconditional adjacent mathematical theorems, not hypotheses of “H3 complete”.

## Core construction and certificates

Choose core dimensions (a0,b0)=(4,5) if a≥4,b≥5, and (3,8) if a=3,b≥8. Let L0=a0+b0−2, q0=L0+3. Core dimensions satisfy a0b0=2q0. As in codim2 keep the entire core rectangle and two coordinates (first two opposite-axis coordinates) per added tail. The kept chart is
    F(v,x)=(p(v),(x_e,x_e s_type(e)(v))_e), s_A=B1, s_B=A1.
There are 2q kept coordinates. Choose every omitted coordinate pure tensor as an extra mark, plus q0 base core points, plus one mark for each tail. This produces (M−2q)+q=r pure marks. Their independence follows from independent base cores and separate pure tail blocks.

Use the exact same quotient conormal elimination formula as in codim2:
    F↦ ℓ(p(v)) + ∑_e x_e[-ℓ(p(v_e))+ρ_e(s_type(e)(v)-s_type(e)(v_e))].
Here ℓ annihilates all base core points. At a tail f, admissible core ℓ annihilate p(v_f) and the derivatives in the scalar level-set (L0−1 independent directions); the own ρ_f follows from the remaining scalar derivative. At each e≠f, ρ_e=ℓ(p(v_e))/(s_type(e)(v_f)-s_type(e)(v_e)). At a base point use all its core derivatives. Thus any 3-dimensional normal spaces with nonzero pivots extend rationally across noncollision charts, and across a cluster collision their core component and own slot stay regular.

Reserve the number 0,…,8 of tails of each type modulo 9. The two cores below have 81 and 9 residue tests. For every residue q_res=q0+h_res, the q_res pure retained marks are independent; all quotient conormal spaces have dimension 3; the first floor(q_res/3) normal 3-planes are collectively independent and the first ceil(q_res/3) normal 3-planes span Q_res*. The computational proof over F251 lifts to Q because quotient dimensions give the relevant rank upper bounds, and the chosen mod251 nonzero pivots define compatible rational bases, not a different unverified numerical rank.

Partition all remaining tails by type into clusters of nine, sharing the indicated scalar inside each cluster at ε=0. Select the first three owners of each cluster, each yielding 3 rows. Give cluster point i slope i, changing its scalar by iε. The nine scaled rows have poles only inside the nine corresponding columns; limiting entries for owner j in target slot i are ℓ_j(p(v_i))/(j−i) if i≠j, zero otherwise. The integer samples below give invertible exact determinant residues: 4×5 type A 11, 4×5 type B 53, 3×8 type B 79 (mod251). Their normal dimensions are 3 by exact pivots, including after permissible specialization. Conditions are rational-open on each cluster's affine parameter space (one scalar shared, other coordinates independent); all unintended cross-cluster/base/residue equalities are proper hyperplanes and can be avoided simultaneously. Choose rational points and perturb by ε. Scaling each chosen cluster row by ε and evaluating at ε=0 yields a block triangular proof: the matching cluster columns are independent invertible 9×9 blocks; old columns in cluster rows are zero; the unchanged residue minor remains. This preserves both independence of the first floor(q_res/3)+3 per cluster 3-planes and spanning of the first ceil(q_res/3)+3 per cluster 3-planes. Thus the generic conormal sum rank actually equals min(q,3t) for any subset of t, by permutation/open intersection. The proof above only needs the spanning half.

## Reproducer (in addition to unchanged definitions from codim2 checker)

Use rref, ns, jet functions from AOP-2-Three-Factor-Codim2-Band.md; the parameters below use the same omitted-tail coordinate convention. Every relevant arithmetic quantity is a small modular determinant/rank, not a numerical exhaustion of formats.

~~~python
D3_CORES=[{"a":4,"b":5,"base":[[25,149,190,21,170,76,21],[15,136,72,25,62,20,44],[11,179,106,11,18,172,196],[5,95,198,2,169,30,93],[19,57,203,4,1,163,189],[22,95,40,20,16,19,6],[24,48,164,16,128,104,204],[20,193,17,18,22,64,30],[2,74,3,3,195,104,41],[6,150,42,22,75,197,62]],"single":[[[12,76,129,7,166,205,199],[17,13,117,17,20,8,61],[23,161,105,5,139,186,64],[4,147,128,13,16,13,187],[1,202,175,9,41,41,159],[9,155,82,15,60,163,48],[7,29,12,23,208,172,10],[8,65,118,19,30,105,95]],[[18,96,118,14,131,199,66],[13,114,140,26,157,155,110],[14,101,46,6,6,163,96],[16,176,188,10,104,92,89],[21,98,90,12,179,14,78],[10,60,132,8,94,62,102],[3,34,132,1,81,30,127],[26,61,169,24,51,141,89]]],"clusters":[{"t":0,"v":[[1,188,171,62,74,136,94],[2,54,190,62,180,98,128],[3,38,38,62,53,133,13],[4,106,30,62,30,47,185],[5,79,50,62,154,50,185],[6,49,147,62,121,44,104],[7,154,65,62,46,66,110],[8,116,150,62,86,93,32],[9,130,154,62,29,141,124]],"d":11},{"t":1,"v":[[10,11,134,1,89,115,202],[10,113,29,2,35,128,74],[10,38,109,3,139,144,194],[10,38,79,4,71,133,124],[10,73,60,5,91,183,30],[10,107,107,6,15,159,198],[10,40,128,7,151,121,29],[10,32,128,8,158,170,113],[10,188,119,9,83,28,59]],"d":53}]},{"a":3,"b":8,"base":[[20,170,10,179,65,159,112,8,43],[4,71,6,74,34,91,111,187,187],[1,132,8,126,8,204,57,41,133],[6,175,13,73,9,204,169,195,61],[14,10,4,194,28,20,157,116,61],[13,44,18,126,95,104,22,102,147],[9,63,14,2,136,148,183,84,130],[11,6,1,69,179,71,99,28,46],[2,58,16,158,170,110,156,18,72],[3,115,15,96,3,18,70,63,132],[5,41,20,5,64,53,130,157,66],[16,161,11,84,103,140,132,148,118]],"single":[[],[[8,202,9,79,63,170,136,38,96],[10,175,5,145,124,66,9,28,170],[17,185,12,64,14,54,153,112,44],[12,42,3,187,126,4,128,191,6],[15,98,2,24,182,69,168,112,126],[7,55,7,22,179,109,76,8,134],[18,159,17,85,206,147,181,184,32],[19,54,19,35,82,50,187,49,63]]],"clusters":[{"t":1,"v":[[202,63,1,203,114,85,188,22,43],[202,70,2,55,44,141,73,42,128],[202,28,3,86,27,101,140,199,181],[202,188,4,133,32,117,164,200,171],[202,42,5,111,150,21,124,26,39],[202,126,6,58,82,23,146,40,183],[202,131,7,181,155,20,160,30,137],[202,151,8,178,160,86,17,12,39],[202,54,9,40,113,95,23,177,161]],"d":79}]}]
D3_FINITE=[{"dims":[4,4,5],"pts":[[[4,21,14,9],[23,27,4,27],[1,7,12,4,14]],[[19,12,21,22],[1,12,21,14],[1,7,21,19,23]],[[25,22,14,10],[13,26,16,13],[13,26,15,10,11]],[[8,7,11,7],[11,5,11,22],[20,19,15,5,28]],[[18,18,19,14],[24,18,9,2],[17,3,12,24,21]],[[26,1,2,18],[14,8,24,1],[16,27,27,16,28]],[[17,14,6,7],[3,16,1,15],[14,10,23,18,14]],[[17,1,2,15],[8,17,11,17],[26,21,27,5,9]]],"routes":[{"r":7,"rank":77,"wanted":77},{"r":8,"rank":80,"wanted":80}]},{"dims":[3,6,6],"pts":[[[4,18,12],[9,25,27,9,14,6],[23,10,22,18,21,10]],[[4,23,9],[26,19,22,8,11,3],[20,18,19,27,18,28]],[[15,19,19],[8,6,4,4,10,13],[6,4,6,4,12,14]],[[20,14,23],[3,9,22,5,17,12],[1,2,21,4,8,4]],[[16,7,20],[14,3,8,10,25,8],[15,11,12,6,18,15]],[[27,15,14],[13,16,9,20,24,8],[12,8,1,20,16,3]],[[28,1,2],[20,9,28,22,22,2],[12,22,10,23,19,23]],[[5,6,28],[26,10,20,28,19,10],[4,11,7,27,21,4]],[[25,26,5],[16,18,17,19,7,16],[7,7,24,1,16,14]]],"routes":[{"r":8,"rank":104,"wanted":104},{"r":9,"rank":108,"wanted":108}]},{"dims":[3,6,7],"pts":[[[21,17,8],[3,20,23,23,2,16],[12,13,25,25,11,13,3]],[[3,28,14],[27,10,3,27,15,28],[6,13,5,12,23,12,6]],[[1,8,17],[12,23,16,12,21,21],[8,22,17,21,13,24,1]],[[19,14,1],[10,16,2,24,19,23],[11,20,3,26,3,24,1]],[[2,25,2],[25,7,21,19,9,28],[7,1,11,21,7,14,1]],[[16,1,22],[9,21,22,4,1,22],[6,7,3,7,10,26,27]],[[5,25,22],[5,8,23,20,6,24],[13,26,14,11,4,26,3]],[[27,12,2],[3,18,2,21,10,16],[13,27,25,1,23,7,19]],[[1,16,6],[23,18,6,4,5,5],[24,9,8,22,4,2,14]]],"routes":[{"r":9,"rank":126,"wanted":126},{"r":9,"rank":126,"wanted":126}]},{"dims":[3,7,8],"pts":[[[7,15,17],[16,12,17,15,13,24,20],[27,18,25,2,28,22,15,3]],[[17,13,16],[16,12,21,25,1,28,11],[6,10,19,20,4,5,14,10]],[[13,2,3],[12,1,2,12,14,26,27],[13,7,22,7,5,21,25,2]],[[1,28,20],[13,13,9,13,20,28,16],[2,3,2,3,5,25,13,23]],[[23,16,23],[2,13,1,20,25,9,25],[5,28,8,10,28,16,1,23]],[[17,17,18],[4,3,19,1,17,28,24],[23,13,28,16,22,25,26,19]],[[27,3,4],[19,24,5,2,21,10,19],[24,12,18,26,10,2,6,5]],[[28,6,5],[23,25,11,15,14,12,7],[19,16,13,13,6,14,6,5]],[[5,2,8],[23,12,13,4,26,23,6],[28,24,22,4,4,2,7,2]],[[5,10,8],[16,24,3,28,23,11,7],[25,16,15,12,5,7,18,26]],[[18,21,25],[10,25,25,6,24,15,6],[9,20,22,8,27,13,16,8]]],"routes":[{"r":10,"rank":160,"wanted":160},{"r":11,"rank":168,"wanted":168}]}]

def check_d3_core(core):
    a,b=core["a"],core["b"]; q0=a+b+1; w0=a*b
    assert w0==2*q0
    B=core["base"]; A,C=core["single"]
    for j in [0,a-1]:
        assert len({x[j] for x in B+A+C})==len(B)+len(A)+len(C)
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h=s+t; types=[0]*s+[1]*t; q=q0+h; w=w0+2*h
            us=[u+[0]*h for u in B]+[
                u+[int(i==j) for j in range(h)] for i,u in enumerate(A[:s]+C[:t])]
            data=[jet(u,a,b,types) for u in us]
            S=[f for f,d in data]
            assert len(rref(S,w)[1])==q
            normals=[ns(S+d,w) for f,d in data]
            assert all(len(z)==3 for z in normals)
            for g in [q//3,(q+2)//3]:
                assert len(rref([v for plane in normals[:g] for v in plane],w)[1])==min(q,3*g)
    fixed=[jet(u,a,b,[])[0] for u in B]
    for cl in core["clusters"]:
        t=cl["t"]; k=0 if t else a-1
        assert len({v[k] for v in cl["v"]})==1
        assert len({v[0 if t==0 else a-1] for v in cl["v"]})==9
        data=[jet(u,a,b,[]) for u in cl["v"]]
        normals=[ns(fixed+[f]+[z for j,z in enumerate(d) if j!=k],w0) for f,d in data]
        assert all(len(z)==3 for z in normals)
        rows=[[0 if j==i else sum(x*y for x,y in zip(v,f))*pow((j-i)%P,-1,P)%P
               for i,(f,d) in enumerate(data)]
              for j in range(3) for v in normals[j]]
        assert rref(rows,9)[2]==cl["d"]

def check_d3_finite(data):
    a,b,c=data["dims"]; N=a*b*c; D=a+b+c-2
    for ret in data["routes"]:
        r=ret["r"]; cols=[]
        for x,y,z in data["pts"][:r]:
            for h,n in enumerate([a,b,c]):
                for t in range(n):
                    cols.append([ (1 if h==0 else x[i])*(1 if h==1 else y[j])*(1 if h==2 else z[k])%P
                                  if (i,j,k)[h]==t else 0
                                  for i in range(a) for j in range(b) for k in range(c)])
        assert len(rref(list(zip(*cols)),len(cols))[1])==min(r*D,N)

for core in D3_CORES:
    check_d3_core(core)
for data in D3_FINITE:
    check_d3_finite(data)
print("90 codim3 residue cores, 3 pole blocks, 4 finite formats verified.")
~~~

The new rank-r criterion uses same-size or larger single-relation groups; it does not assert a full mixed 3-plane circuit theorem. This is a remaining opportunity for improving roundoff/superabundant reach of this method. References and broader mathematical context remain the AOP original https://arxiv.org/pdf/math/0607191 and the directly cited companion proofs.
