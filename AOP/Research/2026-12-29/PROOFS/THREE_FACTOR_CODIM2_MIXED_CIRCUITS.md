# Exact codimension-two grouped rank with mixed pair circuits (three factors)

Status: mathematical proof using unchanged 4×4 and 3×6 integer seed data in AOP-2-Three-Factor-Codim2-Band.md. New modular finite checks independently executed in JS below and reproducible using the literal same core data. Not Lean checked; no priority assertion.

## The result

Let 3≤a≤b and assume a≥4 or (a=3,b≥6); put M=ab, L=a+b−2, R=M−L−1, r=R−1, q=L+2. For any integer c with ceil(r/2)≤c≤r, the affine r-th secant of (a,b,c) has dimension exactly min(Mc,r(c+L)). This statement resolves one rank r, not all ranks for every such c. It removes the arithmetic rounding loss of the previous single-circuit band. In particular, whenever r is a critical floor, it is nondefective, and whenever it is critical ceil it fills. It is reusable when combining with the adjacent codimension-one and codimension-three critical witnesses.

The usual pure point/quotient tangent setup is as in the codim2 proof: r independent rank-one first-two points p_i, S=span(p_i), Q=V/S of dimension q, and each U_i=(T_i+S)/S of dimension L=q−2 on a nonempty open. Let N_i=U_i^⊥⊂Q*. Geometric construction in the main codim2 note proves that generically every subset of t conormal planes spans dimension min(q,2t) (checked at floor(q/2), ceil(q/2), inherited and intersected). When q is odd, an additional open generic property is proved here:

    If q=2h+1 and A,B are disjoint ordered mark groups of sizes h+1,h,
    the unique relation among the 2(h+1) normal rows from A has a
    component z_i∈N_i for some i∈A that is outside the span of the
    h conormal planes from B.

This assertion is basis invariant: write the unique relation as a tuple of components z_i∈N_i with sum zero. The span of the B normals is a hyperplane, and the minimial relation is one-dimensional because A spans Q* and dimensions sum to q+1. Every z_i≠0, as the other h planes are independent, but that alone does not give the stronger outside-span condition. The stronger condition is genuine and checked below.

## Exact finite start and extension of mixed property

Use the exact same cores and tail projections as the companion note. For each odd q_res (10 cases total), split the q_res seeds into the first (q_res+1)/2 as A and the rest B. The finite checks give rank Q_res for A, rank q_res−1 for B, and the owner 0 component of the unique A relation outside the B span. For every four-tail cluster, assign the first two owners to A, last two to B. For each of these owner-pair choices the same residue matrix is invertible; the exact modular determinant pairs are:

    (4×4 core, tail A) 209 / 18;
    (4×4 core, tail B)  72 / 97;
    (3×6 core, tail B)  94 /178.

Choose parameters simultaneously open and avoid unintended scalar equalities as in the companion note. Both A and B cluster row families gain 4 rows per cluster (each gains two owners); at ε=0 after multiplying each paired owner row by ε, each has independent pivot rows in the four corresponding cluster coordinates. Thus every relation on A in this rescaled limit projects to a relation on the original A rows in the residue coordinates. Conversely, every original A relation uniquely extends by choosing the cluster-row coefficients to cancel residual cluster entries, since those A cluster blocks are invertible and live in disjoint cluster coordinates. The rank of A rows and B rows is respectively q and q−1 at the limit by the original residue ranks plus the disjoint invertible cluster pivots. The residue projection of the B span is exactly the original residue B span. Thus the A relation component from original owner 0, whose residue projection is the outside-span sample above, is outside the full B row span in the rescaled limit. Rank and nonvanishing of this outside-span condition persist on the corresponding nonzero pivot chart for sufficiently general ε, and for ε≠0 the rescalings don't change the planes. This establishes the mixed property for the designated groups. Impose it for every ordered disjoint A/B subset of the generic tuple by permuting factor-vector labels and intersecting the finitely many nonempty opens. These groups exist in the arithmetic regime that uses the mixed primitive; if the marks are too few, that regime is empty.

## Two-circuit exact calculation and all rank-r formats in scope

Given a single group of t last vectors placed in a (t−1)-dimensional block as basis plus basis sum, the map from ⊕ U_i to Q tensor that block has kernel dimension dim(∩ U_i)=max(0,q−2t). If t≥ceil(q/2) it is injective, and if t≤floor(q/2) it is onto, with exact rank computation from dimensions. In the odd mixed case q=2h+1 use a large group A of h+1 points and small group B of h points; give them initially disjoint one-circuit blocks. The large map is injective with 1-dimensional cokernel (because L=q−2), the small map surjective with 1-dimensional kernel arising from v∈∩_{j∈B}U_j, v≠0. The combined block has equal domain and codomain dimension.

A functional Ψ on the large codomain killing the image corresponds to an A-relation of normal components: for each last vector w_i set γ_i(x)=Ψ(x⊗w_i); then γ_i∈N_i and Σ c_i γ_i=0 for the sole relation Σ c_i w_i=0, where every c_i≠0. Conversely this tuple determines Ψ since w_i span and respects their relations. By the mixed property choose i where z_i=c_iγ_i is not in the B span, so z_i(v)≠0 (the B span is a hyperplane with annihilator ⟨v⟩). Set e_A=w_i. Tilt the last vector of any one B mark by adding ε e_A. The original small kernel is the tuple with entries nonzero scalar multiples of v because the circuit has all coefficients nonzero. Thus the tilt contributes ε times a vector with Ψ evaluation nonzero. The matrix has the precise upper block triangular form [F_A, ε G; 0,F_B]. If a vector is in its kernel, its B component must lie in ker F_B; pairing the A equation with Ψ shows that component is zero; then injectivity of F_A makes the A component zero. The combined block therefore is an isomorphism for ε≠0. The actual original tensor Jacobian product rule accommodates the tilted last point; S⊗W remains present unchanged.

To achieve rank r, for c=r put all last vectors in independent positions. Otherwise let t=r−c>0. Since c≥ceil(r/2), split r marks into t groups of sizes floor(r/t) and ceil(r/t), all ≥2. Their block dimensions |I|−1 sum to c. If all groups have size at least ceil(q/2), use single-circuit injectivity; if all have size at most floor(q/2), use single-circuit surjectivity. If neither holds, q is odd and the balanced group sizes are exactly h,h+1. Pair unlike groups and use perfect tilted blocks; all unpaired groups are of one type and therefore simultaneously injective or simultaneously surjective. Thus the quotient tangent map is of maximal possible rank in every case. Adding the independent S⊗W part gives the stated min(Mc,r(c+L)). No tensor factor is forced to be zero, and disjoint blocks are used for distinct perfect pairs/single groups, so there is no external cross-block sharing. This works at a saturated (perfect) r as well. The expected dimension bound and the characteristic-zero link to secants finish the proof.

## Reproducer for the finite additions

Use the definitions CORES, rref, ns, jet from the companion AOP-2-Three-Factor-Codim2-Band.md checker (the exact data is unchanged), then run these additional checks. The 10 odd starts and the six half-block determinants were all executed modulo 251.

~~~python
def check_mixed(core):
    a,b=core["a"],core["b"]; w0=a*b; q0=w0//2
    B=core["base"]; A,C=core["single"]
    count=0
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h=s+t; types=[0]*s+[1]*t; q=q0+h; w=w0+2*h
            if q % 2 == 0:
                continue
            g=(q+1)//2
            us=[u+[0]*h for u in B] + [
                u+[int(i==j) for j in range(h)] for i,u in enumerate(A[:s]+C[:t])]
            data=[jet(u,a,b,types) for u in us]
            S=[f for f,d in data]
            normals=[ns(S+d,w) for f,d in data]
            long=[v for z in normals[:g] for v in z]
            short=[v for z in normals[g:] for v in z]
            assert len(rref(long,w)[1])==q
            assert len(rref(short,w)[1])==q-1
            relation=ns(list(zip(*long)),len(long))
            assert len(relation)==1
            lam=relation[0]
            owner0=[(lam[0]*x+lam[1]*y)%P for x,y in zip(long[0],long[1])]
            assert len(rref(short+[owner0],w)[1])==q
            count+=1
    assert count==(8 if a==4 else 2)

    fixed=[jet(u,a,b,[])[0] for u in B]
    second = { (4,0):18, (4,1):97, (3,1):178 }
    for tail in core["clusters"]:
        typ=tail["t"]; k=0 if typ else a-1
        D=[jet(u,a,b,[]) for u in tail["v"]]
        normals=[ns(fixed+[f]+[v for j,v in enumerate(d) if j!=k],w0) for f,d in D]
        for first,expected in [(0,tail["d"]),(2,second[(a,typ)])]:
            rows=[[0 if i==j else sum(x*y for x,y in zip(z,f))*pow((j-i)%P,-1,P)%P
                   for i,(f,d) in enumerate(D)]
                  for j in range(first,first+2) for z in normals[j]]
            assert rref(rows,4)[2]==expected

for core in CORES:
    check_mixed(core)
print("Ten mixed residue cores and six half-pole blocks verified.")
~~~

No extra assumptions were added about numerical generic rank. The broader all-rank codimension-three band uses this exact rank-r result at its next integer if needed.

## Extension to every last-factor dimension
For c≥r use independent marks and the generic quotient formula (r≤c). For c0=ceil(r/2), the proved mixed/circuit theorem gives filling because rL−c0(L+2)≥(r(L−2)−(L+2))/2>0 under L≥6 and r≥8. For any c<c0, a surjective linear projection on the last factor takes the established filling secant onto the smaller ambient tensor space, so filling persists. Thus r=M−L−2 has expected dimension for **every c≥1** within the stated a,b scope. This is one exact rank for each format, not automatically every rank. Independent literature lane's direct doubled-normal rank witness is an equivalent alternative. Root actual combined Python replay passed 20 prior cores and 3 poles, (3,5,6) ranks84/90, ten mixed residue cores and six half-pole blocks. No Lean.
