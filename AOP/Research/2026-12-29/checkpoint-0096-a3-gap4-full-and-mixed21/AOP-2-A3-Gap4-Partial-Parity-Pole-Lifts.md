# Partial a3 gap c=b+4: uniform odd floors and even ceilings

31 December? 30 December 2026 JST. Mathematical consequences of the independently audited gap2 pole method, the primitive divisor and genuine corner pivots; no full-rank statement for the remaining parity sides. Use actual old G59 column operations, not its original parameter-gated theorem.

## Odd b≥7: all critical floors

The critical floor at (3,b,b+4) is m=(3b+3)/2 for odd b≥7; it increases by 3 on the +2,+2 ladder and is divisible by3. Base b7,c11 is already exact by the independently audited arbitrary-d physical theorem with a3,p1,d=1, floor(7/2)=3≥3 (r=2b−2=12).

For the lift the old C-arm overflow in B strip is 2m−3b=3, the C strip remainder after its old endpoints and three corner spare columns is 6, so quotient rank alone misses three independent columns. A single actual old-core recovery will suffice because primitive SL divisibility forces generic floor defect divisible by3 (m+3 multiple3). Old core slack is positive at every odd b≥7.

Use a true primal radial S_B for the old A3×B pairs with dim m. Decompose B into (b−1)/2 saturated width-two blocks with three pure marks each as in the exact primal pole lemma (gap2 §4) and one residual width-one block with **three** marks whose first factors are an A basis (so the residual plane L is now all A; total marks 3(b−1)/2+3=m). Perturb the three residual B factors into the saturated blocks; their physical graph is a linear H_j:A→A⊗B_j. Then L_T=S∩T^{-1}S is a true three-dimensional graph from arbitrary v∈A away from poles, satisfying
    M_j(T)p_j = H_j(Tv)−T H_j(v) mod S_j.
The same cyclic-pencil simple and disjoint poles and quotient right eigenvectors spanning Q_j via the true diagonal commutator proof apply verbatim. At each pole T* invertible cyclic, choose one cyclic v with Q_left(T*v,⋅)≠0 and its basis {v,T*v,T*² v} as the three residual A factors. This is a literal witness for nonzero RHS coupling, using H_j defined by three actual freely variable B perturbation inputs (just use distinct suitable first/second vectors). Intersect all finite rank opens. Scaling T² graph values at each pole gives the previous three independent quotient residue vectors for every saturated block; there is no missing residual quotient because L=A fills that width-one block. Thus span(S+all T² L_T)=A⊗B on a nonempty open of unrestricted true radial factors by finite-pivot transfer.

Take any nonzero old conormal H of the truly independent old r tangent span, annihilating S⊗C. By that span lemma choose actual T diagonalizable and p∈L_T such that some eigencomponent (indeed T²p modS) pairs nontrivially with H at some v in the old C. Put the new C corner slopes s_i equal to T eigenvalues and actual old C tilts v_i=s_i² v. The exact difference of the old C-arm p⊗(1,0)+Tp⊗(0,1) and the new true B-arms leaves ε T²p⊗v in the old core, as in gap2 §5. This adds at least one independent direction beyond the old tangent span. At the same time C strip old endpoints independent in balanced graph degree b+1 each (all ≤c), and each of the three normalized corner columns nonzero in its row quotient for generic common v; these rank-opens coexist for the fixed finite T choices and the nonzero old conormal pairing. In the B strip the three-dimensional L_T intersection implies the strip is full. Quotient count misses exactly three independent columns before recovery; one added actual old-core vector reduces generic defect to at most2. Since e_{m+3} is a nonnegative multiple of3 by the audited primitive SL theorem, it is zero. Inductively the floor is independent for all odd b in this strip. Lower ranks follow by taking subsets.

## Even b≥22: all critical ceilings, with a finite initial region

For even b>20 the critical ceiling at (3,b,b+4) is r=3b/2+3, divisible3. c=b+4 is even and r=3c/2−3, exactly the dual pole situation of gap2 §7 (three residual width-two blocks with two marks each, all others saturated). The old ceiling has positive surplus and true tangent relation space, any nonzero actual old relation has some AC pair variation outside S_AC by independent projected pair tangents and independent pure B arms. Old new-B/C strip rank conditions hold from balanced graph degree b+2 each: the B strip full and C strip residual6. The three new normalized corner columns are common evaluation at v on K_T6. Their rank3 leaves corank3 at the quotient. As in gap2 §7, the dual pole span and full-spark evaluation-kernel span detect some AC pair variation at a surviving F. Perturbing one old B factor into new B gives genuine nonzero first-order derivative of an old relation into a surviving cokernel. Thus true generic corank at the enlarged r+3 is at most2. Divisibility by3 forces full rank. This inductively gives the stable even b ceiling once its first true full seed is supplied (b22,c26,r36). The finite even b6..20 region has r=3b/2+2 (including b20 exact perfect) and needs its own literal base checks; b6,c10 is boundary. No even floor nor odd ceiling is inferred here.

## Exact finite ceiling seeds and replay

Actual GF1009 radial Gale verification completed at deterministic seed901 for all even b=8,10,12,14,16,18,20,22, c=b+4; b6,c10 boundary uses the proved general unbalanced seam. In each literal case, independent radial span rank r, actual normals have the expected constant dim d (listed below), true coefficient matrix G full row rank and no coordinate vector in its row span (every one-column deletion still full rank), and the literal Gale map is injective. Thus genuine complex full tangent rank follows from the integer/modular nonzero original minor. These are precisely the finite unstable ceiling widths plus the first stable lift seed, not a numerical extrapolation:

  (8,12;r14) 126/126, affine288;
  (10,14;r17) 170/170, affine420;
  (12,16;r20) 220/220, affine576;
  (14,18;r23) 276/276, affine756;
  (16,20;r26) 338/338, affine960;
  (18,22;r29) 406/406, affine1188;
  (20,24;r32) 480/480, affine1440 (perfect);
  (22,26;r36) 540/540, affine1716.

Sibling AOP-2-A3-Gap4-Even-Ceiling-Exact-Bases.json (38,381 bytes) contains every true radial and Gale coordinate and pivot list. Replay with the standard modular rr,ns,rank,tensor,dot,std helpers from the other a3 exact replay notes, setting modulus to 1009. Compact core:
~~~python
import json
D=json.load(open("AOP-2-A3-Gap4-Even-Ceiling-Exact-Bases.json"))
assert D["prime"]==1009
F=1009
inv=[0]+[pow(x,-1,F) for x in range(1,F)]
for item in D["cases"]:
    a,b,c,r=item["a"],item["b"],item["c"],item["r"]
    k=r-b; A,C=std(a),std(c)
    marks=item["marks"]
    W=ns([tensor(x,z) for x,z,g in marks],a*c)
    assert len(W)==a*c-r
    G=[g for x,z,g in marks]
    assert len(rr(G,k)[1])==k
    assert all(len(rr(G[:i]+G[i+1:],k)[1])==k for i in range(r))
    rows=[]; dims=[]
    for x,z,g in marks:
        T=[tensor(y,z) for y in A]+[tensor(x,y) for y in C]
        N=ns([[dot(t,w) for w in W] for t in T],len(W))
        dims.append(len(N))
        rows.extend(tensor(u,g) for u in N)
    assert dims==item["dims"] and len(rows)==item["domain"]
    piv=rr(rows,len(W)*k)[1]
    assert len(piv)==len(rows)==item["rank"]
    print(a,b,c,r,len(piv),len(rows))
~~~
Thus every even-b gap4 ceiling in the strict range follows from these finite seeds and the stable genuine pole lift above, while every odd-b gap4 floor follows from its independent literal old-core argument. Other parity sides remain open.

## Unsuccessful stronger exterior extension (do not promote)

A prospective rank-four analogue of the robust wedge2 theorem used a saturated width-two block layout plus residual width-two with one entire A3 column and one A2-plane column. Attempted to span all projected exterior coordinates by four simultaneous local poles and a fixed-size small certificate. The first t=4 cross-block seed over GF7 (four saturated A-bases, four local cubic pole equations, residual four sources, all true local M rank2, cyclic T, Jacobian rank4, coupling rank4) yielded only rank16 of the desired 81 cross-four-block wedge coordinates among 2,614 admissible T samples. The search considered 2,200,000 candidates; no t=3,2,1 tests were run afterward. This is a failed witness route, not a proof that the restricted or general exterior span cannot be full, nor a defect result. No rank inference, no repeated identical search. A possible lower target is absence of decomposable annihilating four-covectors rather than full exterior span; alternatively use actual higher-rank old-core perturbation. The even-b gap4 floor outside individually covered cases remains open.
