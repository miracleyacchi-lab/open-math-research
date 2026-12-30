# Near-square moment kernel with forced zero third rows: exact λ=2 seam and neighborhood

30 December 2026 JST. Immutable improvement of independently audited `AOP-2-OneBase-ActualVariableLiteralRows-Rado-MomentKernel-ContinuousLambdaBelowTwo.md`. Same genuine physical one-base shear and variable literal scalar support, but a stronger projection bound on the moment kernel uses actual sparse third-slice structure of the pinned width-three constructive base proof. This covers the λ=2 seam and a genuine uniform compact neighborhood, not just continuity from either side.

## 1. Exact finite theorem (new moment gate)

Retain a≥2n,n≥3, A=a−n=d+2, r=bn+h, 0<h<b,z=b−h,K=A c−r,w=c−K,c=2K+f,K>0,f≥0, E=K−n(a−2), F=(n+1)(a−2), Q=w+F. Put z0=z−h, T=w−E, D=z0 E−hT. Require
    E≥F,   z0>0, T>0, D≥0,
    3K≤A f,
    m0=ceil(D/E) < z0,
    min(E,T) > |E−T|.
Let Lmin=min(h,z0−m0)>0 and Diff=|h−z0|+m0. If Diff>0 require
    Lmin−1 ≥ (m0+1) Diff.
If Diff=0 no extra left gate. Then expected actual tangent rank at literal r over C. Note we no longer require z0<h, T<E or E−T≥F. Pure same-orientation moment rank also allowed.

Use full physical setup and one-base quotient of prior Rado source §§2–3, p=3,L=4 typed poles, actual scalar literal support selection exactly as there. The only replaced piece is its subset moment deletion estimate. Need exact explicit base witness property below, not general existential rank theorem alone.

## 2. Sparse third-slice near-square witness (primary source check)

Let left matrix shape H×S, right matrix U×V, all positive. We want rank min(SV,HU) of Σ_{l=0}^2 B_l⊗C_l with at least t chosen ZERO ROWS in one left slice, say channel0 (can permute channels simultaneously). If matrix expansion/contraction directions are the same (H≥S and U≥V, or H≤S and U≤V) or either square, choose one full-rank Kronecker product and other slices zero, done. Otherwise assume both sorted ratios strictly in (1,2). Put left min=a0=min(H,S), left difference b0=|H−S|>0 and p=floor((a0−1)/b0). If p≥t+1, such explicit full-rank witness exists.

Use exact pinned source the-omega-institute/trureturing commit f5a925080b2b5ea21072ebddf2b08b5323cb09dc, files `D5/S3/Quantum/TensorNetworks/BridgeGraph/{ShiftPencilBlocks,LongReservoir,ReservoirSchur,QuantumMaxFlowBound}.lean`. Their constructive base case (both sorted ratios (1,2)) was read explicitly in prior pure-row source `AOP-2-OneBase-LiteralQuotient-PureRows-ExplicitWidthThreeWitness-ContinuousLambdaTwoThree.md` §2, with exact file URLs and provenance (external pinned Lean std3 reported, not local independent replay). It parameterizes any sorted left pair by short block count α≥0, long β>0, short length p≥1, long p+1; smaller dim pα+(p+1)β, larger (p+1)α+(p+2)β. Thus p above exact. Base proof `parameterized_base_witness` exhausts different-depth/zero-defect, single-reversal, long-long reservoir, short-short reservoir, possibly `witness_swap` transposing and exchanging factors. First two slices are shift arrows and third support explicit. The following checks are of THIRD left slice itself (not formed by arbitrary assumed row combinations).

Case H<S, left contraction. In nonzero-defect same-depth branch α>0 necessarily, since α=0 implies α·δ=0 in zero_defect_witness (δ=other side long count). We show at least p−1 zero left OUTPUT rows from any one short block. 
- direct singleThirdLeft supported only on long last output rows, so all short rows zero.
- direct longThirdLeft supported only long output rows, so all short rows zero.
- direct reservoirThirdLeft (short-short branch) has short internal entries only at output u=0 and input v=0; cross entries from short inputs go to long outputs u+v=p. Thus short output rows u=1,...,p−1 zero.
- for swapped witness, this left slice is TRANSPOSE of old right slice, so inspect old right INPUT columns of short block: singleThirdRight only long input last, all short input cols zero; longThirdRight only long inputs (long internal and short-output/long-input cross), all short input cols zero; reservoirThirdRight short internal entries only u=v=0 and cross uses long inputs, so short input cols v>0 zero. At least p−1 desired zeros. Different-depth/zero-defect uses third0. 
Therefore p≥t+1 guarantees ≥t zero left rows.

Case H>S, left expansion. Start from standard opposite contracting-left/expanding-right base witness for the TRANSPOSED total operator (left smaller row dim S, column H and right row V, col U), transpose both matrices. Need zero left INPUT columns of that standard witness. There is always a long block (β>0 by parameterization). In direct longThirdLeft its only long input columns with nonzero entries at v=p+1 (long internal; other cross uses short inputs). Thus long columns v=0,...,p zero. In direct singleThirdLeft and reservoirThirdLeft only short input columns, so all long columns zero. For swapped standard witness inspect old right OUTPUT rows (because its left is old right transpose): longThirdRight only long output row p+1 may be nonzero internally, other cross uses short output; long row0..p zero. singleThirdRight and reservoirThirdRight only short output rows, so long rows zero. Different-depth/zero-defect third0. After transpose, ≥p+1 zero desired left rows. 

The typed-slices proof only reindexes rows/columns (no nonlinear basis changes); witness_swap exact exchanged transpose. Thus actual full-rank witness with these zero rows exists. Permute left output coordinates to put zero rows at any desired t target indices and assign third slice to channel0 by common channel permutation. This property relies on constructive support, not generic full rank with zeros assumed.

## 3. Generic restricted moment rank on same common B/M tuple

Use actual one-base quotient from previous Rado source. Residual moment operator on C^{z0}⊗R→C^h⊗C^T is Σ_{u=0}² B_u⊗M_u^1 with both tuples independently arbitrary; literal limit only left B_0. Denote generic kernel K0. At t=0 finite gates give width3 maxrank: if same orientation or either square trivial; otherwise both ratios in (1,2) by Diff/Lmin and right gate, use standard constructive base result. D≥0 ⇒ moment rank hT, dim K0=D. B_0 generic fullspark.

For any chosen t physical high targets A0, let ℓ_H=B_0 row H, S_A=ker{ℓ_H:H∈A0} of dim z0−t (when t<z0). We want dimension of K0∩(S_A⊗R). For 0≤t≤m0<z0, KEEP ALL moment target rows hT, restrict only source to S_A. Conditional on the t selected independent B_0 rows, their restrictions to S_A are zero, and all remaining B_0 rows and every B_1,B_2 row restrict arbitrarily/generically (linear onto); M^1 free. Desired shape left h×(z0−t), right T×E. Its only special condition is t forced zero rows in one left channel. Section2 supplies maximal rank with exactly that constraint: if same direction or square easy; else left sorted min≥Lmin, difference≤Diff, and finite gate Lmin−1≥(m0+1)Diff gives left block p≥m0+1≥t+1 and strict ratio<2 (if Diff>0). Right T,E strict ratio<2 by assumption. Thus generic rank of actual restricted moment operator is EXACT min((z0−t)E,hT). This is stronger than previous deletion upper bound and uses actual zero-constrained witness. For each subset A0 nonempty rank-open on original B/M tuple: fix generic independent B_0 selected rows, identify S_A by rational basis, arbitrary remaining restrictions realize stated witness, then release; all subsets meet finite common open. 

It follows
    dim(K0∩S_A⊗R)=max(0,D−tE),
    rank on K0 of union {ℓ_H⊗e_j^*:H∈A0,j≤E} = min(D,tE).
For t≥m0 choose subset size m0 (full rank D); if t≥z0 also fullspan follows. If m0=0 then D=0 trivial. Thus rank ≥min(D,tF) for every A0 since E≥F. The literal support construction of prior Rado source §§2–3 remains exact: base M_b inclusion, residual constant channel J_* coupled to M_0^0 diagonal μ_j, other N channels scaled η and inverse outside moment (literal vanish in limit); h_{j,s}(J_*−μ_j J_b) full polynomial basis on ANY a−2 chosen coordinates by coprime argument. Independent representative quotas and actual high scalar X supports fill min(D,hF) on K0 via same vector Rado proof. Combined rank min(zE,hQ); coalescence/η/sparse X released into actual coupled paired-poly X+pole dominance, cyclic low rows true, final actual conormal limit as parent. No new unproven moment rank hypothesis.

## 4. Seam and genuine neighborhood corollary

Fix a≥2n≥6,n≥3,A=a−n≥4. There is ε0>0 and sufficiently large width threshold, depending only a,n, such that for every comparable integer b,c with
    | λ(b,c)−2 | ≤ ε0,   λ=(1−α)/α,   α=a c/(b+c)−n,
both literal critical ranks satisfy finite theorem. Thus closes the exact seam including varying rational slopes and all bounded width offsets; not an isolated affine ray.

Proof uniform arithmetic as earlier on compact neighborhood of λ=2. α≈1/3, h,b,c,E all grow proportionally; z0/h→λ−1, T/E→λ−1. D=hF+Δ with |Δ|<a+b+c−2 and hF dominating as previously (α can be bounded below by e.g.1/4, F≥16, c/b≤2 for sufficiently small ε0 and a≥2n), so D≥0 and D/E=O(1) uniformly. Choose initial sufficiently small fixed neighborhood J of 2 (e.g width1/10) with positive margins for A≥4 stack condition pK≤A f: asymptotic 3<A(λ−1). Shrink it after obtaining uniform M≥ceil(D/E) for large widths on J. E≥F, m0≤M<z0 eventually. Left Lmin/h tends to min(1,λ−1), Diff/h to |λ−2| (m0/h→0). Choose ε0 small enough that (M+1) ε0 < (1−ε0)/2, strictly; then Lmin−1≥(m0+1)Diff eventually uniformly. Right min(E,T)>|E−T| by same close-to1 ratios. Remaining gates strict. Both floor/ceil therefore true. In particular this handles the exact homogeneous slope λ=2 and every family with λ=2+o(1), eventually. Combine the independently audited λ>2 and below-two intervals to remove that seam entirely on compact subintervals of their union plus seam neighborhood, still no λ near1 claim. A=3 possible only a=6,n=3 in stated a≥2n, separately known prior min-axis6, not covered by new stack near-boundary proof.