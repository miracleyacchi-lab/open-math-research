# Exact codimension-three rank with mixed circuits (three factors)

Status: mathematical proof using the literal codim3 4×5 and 3×8 seed data with additional exact tests. The 60 nontrivial mixed residue checks and 9 half-pole determinants were computed by modular elimination in JavaScript modulo 251. Equivalent Python implementation below reuses the companion verifiers; no Lean check, no literature priority claim.

## Statement

For a≥4,b≥5 or a=3,b≥8, set M=ab, L=a+b−2, r=M−L−3 and q=L+3. For every positive c, the affine r-th secant of the Segre product (a,b,c) has expected dimension min(Mc,r(c+L)). This is a fixed-rank theorem. Combining with the unconditional codim2 r+1, codim1 r+2 and filling at r+3 gives all-rank nondefectivity whenever 3r≥(r−c)(L+3) and c≤r (with earlier bands beyond). For c sorted, these are balanced and far from the equal large-factor exceptions, as in the companion band proof. This improves the rounded condition (r−c)ceil((L+3)/3)≤r. A full AOP theorem outside the corresponding band is not implied.

## Normal/circuit bookkeeping

Use the previous codim3 proof: for generic r independent pure W-points, affine tangent contributions modulo their point span are U_i⊂Q, where dim Q=q, dim U_i=L=q−3, and the normal N_i⊂Q* is three-dimensional. Generic sums of t normal planes have dim min(q,3t); this was separately proved by floor/ceiling independent/spanning designated subsets, then limits and permutations. For a block with t marks and last vectors a basis and its sum (dimension t−1), write F_I for its quotient tangent map. Its kernel is the common intersection V_I=∩ U_i and codimension of image is the dimension of relations among the N_i. More precisely, if the sole last-vector relation is Σ c_i w_i=0 with each c_i nonzero, the dual cokernel is identified with all tuples (z_i∈N_i) with Σ z_i=0, by z_i(v)=c_i Ψ(v⊗w_i). This is an isomorphism, since those are exactly the covector evaluations compatible with the sole last-vector relation. Permuting/inserting any particular g-subsets is legitimate via nonempty-open intersection, not a claim about every special tuple.

Let q=3h+s with s∈{0,1,2}. For s=0, there is no imperfect adjacent pair: h-blocks are perfect, larger groups injective, smaller groups surjective. For s>0 call h marks a short group, h+1 a long group. A short group has kernel dim s and is onto; a long group is injective and has cokernel dim 3−s. Define response for a short common vector v and a long last-direction e as the cokernel class of v⊗e. For each owner direction w_i its pairing on a long relation tuple (z_j)_j is z_i(v)/c_i. Because w_i span, the span of possible responses equals the span of these owner evaluations. If a short mark's last direction is perturbed by adding ε e in a long block, the induced off-diagonal map on the short kernel is a nonzero scalar times the response map v↦[v⊗e]; the scalar is that mark's coefficient in its circuit relation, nonzero for every mark. Perturbing multiple different short blocks or adding multiple long directions to one short last vector gives independent off-diagonal rows/columns, with no change in either original block map. Therefore block-kernel manipulation is exact and only linear, not a higher-order generic argument.

## The extra generic facts needed, and their exact certificates

For s=1 partition designated q marks into a long group A and two short groups B,C. Let v_B and v_C span the two separate 1D common intersections. For each short v the map of possible long directions e→[v⊗e] onto the 2D long cokernel is surjective. Equivalently, take any basis of the two long normal relations and make a 2×(h+1) matrix of their components evaluated on v (column scaling c_i does not affect rank); it has rank 2. The arithmetic below verifies this for every one of the 30 residue starts with q≡1 mod3 across both cores. Short common intersections are represented by a vector annihilating the short normals and not in the pure-point span (a basis of the nullspace contains one), and quotient scalar extension does not change this evaluation rank.

For s=2 partition q marks into two long groups A,B and a short group C. For each long group its single normal relation has owner components whose restrictions to the 2D short common intersection span its full dual. Equivalently adjoining all components to the short normal span yields rank q. This is checked for every one of the 30 residue starts with q≡2 mod3. The unique relation exists because the long tuple spans q normals with q+1 independent row-choices before dependencies. These requirements give two different responses that can jointly be chosen independently even when the groups share the same short kernel.

The remaining 9-tail clusters are assigned in 3 owners each to the three labeled groups; the extra selected rows per group then number 9. The same limiting pole matrix argument applies to each group separately (disjoint row sets, same 9 cluster columns); all nine exact modular determinants are nonzero:

    4×5 core A type: row-owner triples 0..2 / 3..5 / 6..8 → 11 /114/143.
    4×5 core B type:                                           53 /234/169.
    3×8 core B type:                                           79 / 23/ 27.

The existence of all group joint conditions after arbitrarily many clusters is not merely a numerical inference. For each group independently, as ε→0 after scaling each cluster row, its new rows have invertible pivots on the new cluster coordinates. All old rows project to their residue rows, and the new rows project to zero there. Thus the annihilator of a scaled short group in the limit lies in the old coordinate-dual subspace and recovers exactly its original short common space. A relation among the scaled long rows projects onto a relation among the old long rows; each old relation extends uniquely because the new cluster rows can cancel its extra-coordinate residual. In particular the old-owner components and their evaluations on the short limit common space are exactly the residue evaluations. This proves the required response ranks persist in the limit; at nearby admissible nonzero ε persistence follows from pivot charts and nonvanishing minors. With all unwanted scalar collisions excluded as in the companion proof, this construction supplies one selected partition of q marks for each case. Permuting marks plus intersecting opens gives these properties for every such partition simultaneously with the usual generic tangent rank conditions. No computation over the number of extra clusters was performed.

## Pairing mixed groups and coverage in c

For s=1, pair one long with two shorts. By the surjectivity of each individual short to the long 2-dimensional cokernel, independently choose long directions e for their two tilt maps so the two resulting images are independent. The one long map is injective, each short onto, and the exact upper triangular block map is an isomorphism after the two tilts (its map from the two short kernels onto the long cokernel is invertible). If only one short is to be paired, select any nonzero response; the combined unlike pair is injective, with residual cokernel dimension 1.

For s=2, pair two longs with one short. For each long choose a direction so the two resulting functionals on the shared 2-dimensional short kernel are independent, since each independent response family spans its full dual. Tilt a chosen single short mark by the sum of these two directions (in their different long blocks). The exact upper triangular block becomes an isomorphism. If only one long is to be paired, select any nonzero response; the unlike pair is surjective, with residual kernel dimension 1. In both s cases the group conditional fact for an incomplete unlike pair follows by extending its set of marks to a full valid triple, if needed. The extension needs q distinct marks in total; here r≥q from the two core domains and is preserved by increasing dimensions. Only the verified response of the chosen groups is then used, no missing group is inserted into that actual tangent matrix.

For ceil(r/2)≤c<r take k=r−c groups of as equal sizes as possible, all ≥2, last-block dimensions t−1 summing to c. When every group has size≤h or every group has size≥h+1, all single circuits are respectively surjective or injective. Otherwise sizes are h,h+1. Greedily pair full triples (one long/two shorts for s1, two longs/one short for s2), then if needed the one possible incomplete unlike pair, and use remaining single groups: all residual nonperfect blocks have the same orientation (injective or surjective). This follows because after exhaustive full triples either the scarce group is gone or exactly one of the pair-of-two type is left. Their independent last blocks ensure the total map is max-rank. When c=r or larger directly use independent last vectors. For c<ceil(r/2), at c0=ceil(r/2) the expected rank is already full: rL−c0(L+3)≥[r(L−3)−(L+3)]/2>0 since L≥7,r≥10. A surjection of last axes C^c0→C^c maps its spanning Jacobian image onto the new ambient space by polynomial-map functoriality. So r also fills here. These tangent facts imply the secant dimension (projective subtract one) in characteristic zero. 

## Extra checker (reuse companion codim2 and codim3 definitions/data)

The existing core, singleton and cluster coordinates are unchanged. Requires CORES-neutral helper functions jet, ns, rref from AOP-2-Three-Factor-Codim2-Band.md, and D3_CORES from AOP-2-Three-Factor-Codim3-Band.md. The pole matrices check all three possible consecutive owner triples in each same 9-tail block.

~~~python
P=251

def components(z):
    rows=[v for plane in z for v in plane]
    rel=ns(list(zip(*rows)),len(rows))
    return [[[sum(lam[3*i+k]*plane[k][j] for k in range(3)) % P
              for j in range(len(rows[0]))] for i,plane in enumerate(z)]
            for lam in rel]

def check_mixed_d3(core):
    a,b=core["a"],core["b"]; q0=a+b+1; w0=a*b
    B=core["base"]; A,C=core["single"]
    count=[0,0,0]
    for s in range(len(A)+1):
        for t in range(len(C)+1):
            h0=s+t; types=[0]*s+[1]*t; q=q0+h0; n=w0+2*h0
            h,w=divmod(q,3)
            if w==0:
                continue
            count[w]+=1
            us=[u+[0]*h0 for u in B] + [
                u+[int(i==j) for j in range(h0)] for i,u in enumerate(A[:s]+C[:t])]
            D=[jet(u,a,b,types) for u in us]
            S=[f for f,d in D]
            normals=[ns(S+d,n) for f,d in D]
            if w==1:
                groups=[normals[:h+1],normals[h+1:2*h+1],normals[2*h+1:]]
                L,B1,B2=groups
                rel=components(L)
                assert len(rel)==2
                for short in [B1,B2]:
                    rows=[v for plane in short for v in plane]
                    assert len(rref(rows,n)[1])==q-1
                    v=next(x for x in ns(rows,n) if len(rref(S+[x],n)[1])==q+1)
                    responses=[[sum(x*y for x,y in zip(z,v))%P for z in relation]
                               for relation in rel]
                    assert len(rref(responses,len(L))[1])==2
            else:
                groups=[normals[:h+1],normals[h+1:2*h+2],normals[2*h+2:]]
                L1,L2,short=groups
                rows=[v for plane in short for v in plane]
                assert len(rref(rows,n)[1])==q-2
                for long in [L1,L2]:
                    rel=components(long)
                    assert len(rel)==1
                    assert len(rref(rows+rel[0],n)[1])==q
    assert count==([0,27,27] if a==4 else [0,3,3])

    expected={(4,0):[11,114,143],(4,1):[53,234,169],(3,1):[79,23,27]}
    fixed=[jet(u,a,b,[])[0] for u in B]
    for cl in core["clusters"]:
        typ=cl["t"]; k=0 if typ else a-1
        D=[jet(u,a,b,[]) for u in cl["v"]]
        normals=[ns(fixed+[f]+[v for j,v in enumerate(d) if j!=k],w0) for f,d in D]
        dets=[]
        for first in [0,3,6]:
            rows=[[0 if i==j else sum(x*y for x,y in zip(z,f))*pow((j-i)%P,-1,P)%P
                   for i,(f,d) in enumerate(D)]
                  for j in range(first,first+3) for z in normals[j]]
            dets.append(rref(rows,9)[2])
        assert dets==expected[(a,typ)]

for core in D3_CORES:
    check_mixed_d3(core)
print("60 mixed residue configurations and 9 pole blocks verified.")
~~~

This is a higher-dimensional response version of the exact codim2 mixed-circuit result. It is not a general codimension-d proof without geometric data to ensure the response ranks for arbitrary d. No new external claims are used.
