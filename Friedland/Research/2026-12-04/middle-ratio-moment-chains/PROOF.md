# Middle-ratio moment chains: all-size polynomial-block rank and explicit rounding gap

2026-12-04 JST. Target Arxiv.0805.3777.isGenericRank_of_le_critical. Start ledger a50ac7e3efd2b503b1f3192881dd859c5ce4b36d, LEDGER_SOURCE.txt blob 10df24fcdb1eb7ac3d97c3a6226adbfb7c696128, recorded source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read VERIFICATION.md, RESEARCH_WORKFLOW.md and displacement-graph-cut/PROOF.md (22e2add2df30b01240d781a4a28f9da8a6d680cc). The new chain rank proof uses ordinary polynomial interpolation. Applications depend on earlier actual multiple-cut and generic graph/cut realization theorems. It does not prove the whole corrected base rank conjecture or Friedland conjecture. No new Lean acceptance or literature priority claim.

## 1. Setup
There are n source nodes (v_i,w_i), and a target block of m coordinate nodes, of which exactly z are among these sources; 0<=z<=min(n,m). Distinct v values are required except for the identical node when a target is also a source. Put f0=H+1, 2<=f0<=m. F0 is the evaluation space of polynomials of degree <f0 at the m targets. Use divided differences K_ij=(w_j-w_i)/(v_i-v_j) off the selected diagonal and zero on it. Each source coefficient is R_i in F0, vanishing at its own coordinate if that coordinate lies in this target block. The map outputs (sum G_li R_i, sum G_li (K_i hadamard R_i)) in (F0 direct_sum C^m)^k. Its domain has dimension nf0-z. The case f0=1 is the preceding indicator/augmented Cauchy formula min(n-z,k(m+1)).

For n<=2k the map is injective generically for all selected-bearing polynomial blocks: assign at most two source labels to each coefficient row (one-hot G). In a two-source row their first outputs sum to zero. At targets equal to one of them, that source has zero coordinate and hence so does the other. At all other targets choose distinct divided differences, e.g. w_i=v_i^2, so the first and second output equations force both values zero. Thus all source polynomials vanish. The one-source case is immediate. This argument covers outside constants as well.

For n>=3k, the prior displacement-graph-cut section 5 gives the exact polynomial-specialization rank k*min(3H,m+f0)+min(n-z,k*[m-2H+1]_+). The new theorem addresses all intermediate counts 2k<n<3k (also works at n=3k as a possibly weaker selected-bearing construction).

## 2. Arbitrary middle-ratio chains
Put s=n-2k, so 1<=s<k. Choose ANY s positive lengths ell_i with sum ell_i=k. Divide the source labels into groups of size 2ell_i+1 (sum n); assign ell_i coefficient rows to each group. Let c_i be the number of source labels in group i outside the target block. Thus 0<=c_i<=2ell_i+1, sum c_i=n-z. Choose G columns supported on their own row group, with entries (1,w_j,...,w_j^(ell_i-1)). Any assignment of the c_i outside counts is allowed.

**Exact generic rank in this constructed chain model** is
    sum_i min((2ell_i+1)H+c_i, ell_i*(m+f0)).               (1)

Proof of one chain of length ell. Write each source polynomial R_i(v)=(v-v_i)p_i(v)+c_i^* with deg p_i<H; c_i^*=0 for a source inside the target block and arbitrary otherwise. The new symbol c_i^* is a scalar, not the group count c_i above. The p-part of the output in row j, j=0,...,ell-1, is
    (v P_j-B_j, C_j-W P_j),
    P_j=sum_i w_i^j p_i, B_j=sum_i v_i w_i^j p_i,
    C_j=sum_i w_i^(j+1) p_i,
where W is multiplication by target w values. For j<ell-1 we have the exact relation C_j=P_(j+1), and write C_(ell-1)=P_ell. The 2ell+1 moment polynomials P_0,...,P_ell,B_0,...,B_(ell-1) are independently choosable: the square coefficient matrix consists of evaluations of the distinct monomials w^0,...,w^ell,v w^0,...,v w^(ell-1) at 2ell+1 source nodes. A nonzero determinant is witnessed by v=w^(ell+1) at distinct positive w, reducing to a Vandermonde matrix. The moment rank is an open condition; we do not impose this source specialization at all target nodes simultaneously.

For the p-part kernel, v P_j-B_j=0 at m>=H+1 distinct nodes forces polynomial equality and deg P_j<H-1. The remaining equations force P_(j+1)=W P_j, with P_ell allowed degree <H. Therefore the entire kernel is isomorphic to the evaluation vector q=P_0 subject to
    W^j q in P_(H-1) for j=0,...,ell-1,
    W^ell q in P_H,
where P_d means the evaluation space of polynomials of degree <d (P_0=0).
Put B=m-H+1. The ordinary dual of P_d has basis (c_t v_t^e)_t, 0<=e<m-d, c_t=1/product_(u!=t)(v_t-v_u), by Lagrange interpolation. Thus the conditions on q are evaluations of the distinct monomials
    v^e w^j, 0<=j<ell, 0<=e<B,
    v^e w^ell, 0<=e<B-1,
with the same nonzero Lagrange weights. Their number is ell*B+B-1. They attain generic rank min(m,ell*B+B-1), witnessed by w=v^B, giving consecutive powers and ordinary Vandermonde rank. This target witness and the source moment-rank witness are nonzero minors in the same irreducible node parameter space, even if some targets and sources coincide; their product is nonzero. Hence the p-part kernel dimension is exactly [m-(ell*B+B-1)]_+=[H-ell*B]_+. The p-part rank is min((2ell+1)H,ell*(m+f0)) because their difference is H-ell*B.

The first output of the p-part is onto (F0)^ell: independently choose P_0,...,P_(ell-1), B_0,...,B_(ell-1), while C_j are determined by the next P. The linear map (P_j,B_j)->vP_j-B_j covers P_(H+1). Thus its cokernel can be represented by the second-output space modulo the p-part outputs with first output zero; its dimension is E=[ell*B-H]_+.

For an outside constant c_i^*, its first output G_i tensor 1 can be removed by choosing P_j=0 and B_j=-G_ji, so C_j=0. The remaining second output is G_i tensor K_i. For fixed target nodes the family of these vectors as an outside source (v_i,w_i) varies spans the entire second-output space: let v_i tend to a given target v_t and multiply by v_i-v_t. Its limit is (w_t-w_i)(1,w_i,...,w_i^(ell-1)) tensor e_t. Vary w_i different from w_t; the ell-dimensional span at each target follows by Vandermonde. Therefore the classes of outside constants span the cokernel. With c outside labels we can choose min(c,E) independent classes by successively selecting source nodes; nonzero minors are open. The p-part image is fixed by target nodes and moment relations whenever the square moment matrix is full, so this selection can be intersected with moment-rank opens, distinctness, and the maximal target evaluation rank. This is not an assumption that source and target nodes are independent at selected targets: only outside nodes vary in the pole argument. For the other target conditions use the common product of nonzero minors. Add min(c,E) to the p-part rank, obtaining (1). Different chains use disjoint row outputs and source variables, so the ranks add.

## 3. Exact optimization of the chain lengths and outside-label allocation
For fixed lengths, write E_i=[ell_i*B-H]_+. The sum of p-part ranks is k(m+f0)-sum E_i. Outside constants can reduce the row deficit by min(n-z,sum_i min(E_i,2ell_i+1)). This follows by first assigning each outside label to any unfilled deficit slot, subject to the source capacity of that chain, then putting unused labels in any remaining source positions. All counts sum correctly because total source capacity is n. The residual row deficiency equals
    max(sum_i E_i-(n-z), sum_i [ell_i*(B-2)-H-1]_+).
Both sums of positive parts are convex functions of the positive integer lengths separately. If two lengths differ by >=2, moving one unit from the larger to the smaller cannot increase either sum (monotone first differences). Thus the same balanced lengths minimize both simultaneously. Write k=L*s+j, 0<=j<s. Define
    E0=(s-j)[L B-H]_+ + j[(L+1)B-H]_+,
    E1=(s-j)[L(B-2)-H-1]_+ + j[(L+1)(B-2)-H-1]_+.
Then the exact optimum over the constructed w-chain lengths and outside-count allocations is
    R=k(m+f0)-max(E0-(n-z),E1).                            (2)
This is an unrestricted-in-integer-parameters LOWER bound for generic expanded rank, not an upper bound on arbitrary G/F. Its proof uses no divisibility or bounded-size seeds. It also permits arbitrary selected-bearing blocks, not just all selected or no selected coordinates.

Combined with section 1, there is now a constructive rank evaluation for every ratio n/k and every selected-bearing polynomial-block size. The constructions need not give the generic maximum over all polynomial/F choices. If several target blocks are combined in a direct sum F, their individual witness minors can hold simultaneously by nonzero polynomial products on the common node and G parameter space. A different chain assignment may witness each individual block; one does not require those assignments to be literally the same at the special witness. A completely unselected block can use the earlier augmented-cross exact rank for every ratio instead.

## 4. Single full target block: exact regimes and quantitative gap
Put m=b, f0=f, z=n, H=f-1, B=b-H+1. For 2k<n<3k the construction proves
    dim ker Phi0 <= D_ch=(s-j)[H-L B]_+ + j[H-(L+1)B]_+.  (3)
The ordinary dimension lower bound is D0=[nH-k(b+f)]_+=[sH-kB]_+. The displacement obstruction of the prior theorem is zero here. If j=0, H<=L B or H>=(L+1)B, the two bounds coincide, giving exact unrestricted generic rank min(nH,k(b+f)). In particular the whole n=2k+1 series is exact at arbitrary b,f,k; there is no finite enumeration. In the straddling case 0<x=H-L B<B,
    D_ch-D0=min((s-j)*x,j*(B-x)) <= j*(s-j)*B/s <= s*B/4.
This is a proved quantitative upper bound on the possible rounding defect of the construction relative to dimension counting. No claim is made that the generic map actually has this defect.

For the geometric application take 4<=a<=b, 2<=h<=b-2, S=a+b-2, d=S+h, r=ab-d, allowed u in 1..min(a-3,b-h-1), H=h+u, f=H+1, A=a-3-u. By the prior generic graph/cut rule and actual multi-cut realization, generic actual Gale rank for n<=b is at least
    min(nh,nH-D_ch+k*A).                                  (4)
It is injective whenever D_ch<=nu+k*A. This is a uniform sufficient condition for arbitrary n,k, rather than a condition on one fixed complement dimension. It dominates the preceding middle-ratio polynomial lower bound nH-k*[2H-1-b]_+ because each chain kernel is <=[H-B]_+ and there are s<k chains. Independent h-plane cuts and free graph rows are only applied after taking generic ranks; the special chain G itself is not full-spark. The earlier generic lemma justifies these steps, so we do not assume arbitrary independence of actual Segre normals.

If rho0 is exactly its dimension-limited rank, (4) gives the dimension-limited actual rank min(nh,kd), with no extra condition. However not every remaining straddling case is proved. Example a=5,b=27,h=16,n=23,k=8 (d=46,nh=kd), u=2,H=18,B=10,s=7,L=1,j=1 yields D_ch=48 while nu+k*A=46, so this particular chain bound is insufficient by 2. This is not an actual defect or counterexample. Other earlier methods may also apply.

## 5. Original rank and scope
For K=r-c, use any partition of r labels into batches n_i<=b whose proved row budgets sum to <=K. Rank witnesses for the chosen batches are nonzero minors in the same actual rank-one-pair parameters. Their product yields simultaneous injection with disjoint Gale row supports; add rows and perturb to full row rank K while preserving injection. Choose Z of rank c with kernel equal to rowspace G. An original dual tangent tensor is a linear map C^c->V whose values at z_i belong to N_i; the Gale equations are exactly the condition those values factor through Z. Thus the actual Gale injection implies full original differential, dominance and the expected generic rank equality. This is the prior Gale equivalence, not a claim that all row budgets fit.

The executed endpoint scan uses the earlier restricted row menu k<=ceil(bh/d) and prior hybrid capacities. New middle-ratio chain tests expand that menu. This is a comparison of sufficient constructions, not a proof all formats are covered, a solution percentage, or a count of cases previously open in the literature (in particular a=4 is a known original range).

Remaining general obligations: eliminate the straddling gap for arbitrary n<3k, prove the corrected base rank for arbitrary F in the other ratios, h>=b-1, n>b and all-r budgets, and full Lean geometry. The Fourier-cycle exploratory specialization tried in this turn has deficiencies for some choices, and is not used in the proof. Original Friedland conjecture remains unresolved. Sources: Friedland https://arxiv.org/abs/0805.3777 ; target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; preceding shared proofs displacement-graph-cut, multiple-cut-gale, hybrid-augmented-cross-gale. Executed audit in AUDIT.md.
