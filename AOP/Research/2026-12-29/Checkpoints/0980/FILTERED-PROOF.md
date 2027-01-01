# Conditional actual associated-graded transfer rank with physical control localization

2027-01-01 JST. New general structural sufficient formula for true mixed first-order tangent transfer after common-core quotient; designed for when a multicolumn local proof gives target flags but tied physical control coefficients prevent independent unverified per-column assignments. No new particular family upper or universal AOP. Conditional on actual physical flag/constraint rank identities, not inferred from a specialized chart with dropping constraint rank.

## 1. Exact objects, effective controls
Use accepted CP0806 physical actual first-order block for any fixed common core/Gale chart: donor kernels K_i and receiver cokernel Q at their true local ranks. For each donor i, independent actual owner displacement coefficients form a finite vector space E_i; first-order actual linear family
   Φ_i : E_i -> Hom(K_i,Q)
so global relevant map is T_e :⊕K_i→Q, sum of Φ_i(e_i). Coefficients within E_i may be tied across multiple physical columns; no independent artificial variables. All different donors' arrays independent. Choose a true target filtration 0=F_0⊂F_1⊂...⊂F_g=Q (e.g. literal supported output spans, with their actual dimensions), source filtrations 0=K_{i,0}⊂...⊂K_{i,g}=K_i, and define actual allowed-control subspace
   L_i={e∈E_i : Φ_i(e)(K_{i,r})⊂F_r for all r}.
This is a genuine finite linear kernel: choose actual bases of K_{i,r} and quotient Q/F_r, take all literal scalar equations of this condition. May be zero. It is not enough that this containment holds only for one incorrectly specialized set of coefficients. Any e_i in L_i gives actual associated graded maps
   A_{i,r}(e_i): K_{i,r}/K_{i,r−1} -> F_r/F_{r−1}
linear in THE SAME e_i across all r. Every e chosen as such remains a legitimate physical first-factor displacement (possibly more restrictive but always sufficient for lower bound).

If local true ranks and K,Q are available only on open pivot charts, all these matrices over their actual parameter spaces are rational regular on those charts. No arbitrary complete Hom family allowed.

## 2. Exact grade rank formula when one source mode per grade; general isolated-mode bound

Let W_r=F_r/F_{r−1}. Suppose every grade K_{i,r}/K_{i,r−1} dimension at most1 in the following first case, ignore zero grades. For each i with 1-dimensional grade choose its nonzero basis vector ξ_{i,r}, form:
   V_{i,r}=image(L_i -> W_r, e -> A_{i,r}(e)ξ_{i,r}).
This is an actual output vector subspace computed by literal linear controls. At fixed r the choices across i are independent because E_i disjoint, so A_r actual attainable rank is exactly
   M_r= min_{I subset of active i} (#active i−|I| + dim Σ_{i∈I} V_{i,r}).
This is the standard independent representative rank formula: upper inevitable by any subset; existence of M representatives follows from linear Hall/Rado (adjoin dummy independent dimensions to make full representative matching, or direct Rado induction). Every selected representative in V lifts to some actual e_i∈L_i. Thus generic control gives rank≥M_r, not a claim every choice does.

For larger grade dims, choose a basis ξ_{i,r,μ} of each actual grade. For each μ compute stricter *within-this-grade* physical isolation
    L_{i,r,μ}={e∈L_i : A_{i,r}(e)ξ_{i,r,ν}=0 for all ν≠μ},
    V_{i,r,μ}=image of L_{i,r,μ} via evaluation on ξ_{i,r,μ}.
Use Rado over all mode labels (i,μ) in grade r:
    M_r=min_{I subset of mode labels} (#mode labels−|I| + dim Σ_{(i,μ)∈I} V_{i,r,μ}).
This is an attainable rank LOWER bound at this grade, may be strict without isolation actually spanning all possibilities. Indeed choose Rado representatives (possibly unselected modes zero), lift each to its actual isolating coefficient array, and SUM the arrays belonging to donor i. They act only on own corresponding grade basis vector within grade r, so the chosen independent outputs survive exactly (even with tied coefficients across physical columns). It imposes no demand that those arrays isolate other grades; all are in L_i so filtration preserved. Arbitrary full Hom is never assumed. This gives a checkable sufficient capacity theorem for general mode dims using linear equations/subspace ranks in actual charts.

## 3. Common tied coefficients across grades and global rank

For EACH grade r choose its own convenient witness e∈⊕L_i proving rank≥M_r. This is valid even when witnesses use different choices by r, because every rank condition is a nonempty polynomial open in SAME irreducible full allowed-control affine space ⊕L_i. Finite intersection gives ONE actual array for all r, no untied physical columns. For this array the filtered map T_e preserves actual filtrations, with associated grade map direct-sum A_{i,r}. Its rank is at least Σ_r rank A_r≥Σ_r M_r. Proof: image T_e has induced filtration by intersections with F_r, and the associated graded image contains the images of A_r because T_e(K_{<=r})⊂F_r. Sum dimensions. Equivalently choose actual suitable pivot columns/rows per grade and get block-triangular nonzero minor. In particular:
- if Σ M_r = Σ_i dim K_i, actual donor kernel injection, CP0806 gives global subabundant target when local hypotheses hold;
- if Σ M_r = dim Q, true surjection, CP0806 gives global superabundant target;
- in general true lower rank gain at least Σ M_r.
When considering fixed filtration-preserving controls and all source modes one-dimensional per grade, the grade ranks themselves are exact attainable jointly by §2; the total rank can exceed that sum due to intergrade offdiagonal terms, do not equate total unless full appropriate bound met. Thus this solves only actual filtered sufficient capacities; unknown leakage identities cannot be replaced by arithmetic.

## 4. Necessary physical localization guard to lift from a special chart

Suppose a pair witness uses special literal core/flag conditions (such as distinguished C columns) and a regularized limiting actual quotient chart, with actual source and target filtration dimensions fixed. To lift above formula to unrestricted/common physical data:
1. On actual maximal-rank kernel/coker charts, specify a common family of flags (actual fixed or variable subspaces with specified dimensions in regular quotient bases; all pair conditions must use same family; if using physical output spans, use literal spans and prove their ranks). Irreducibility of the common parameter family required for finite intersection. If flags are allowed auxiliary independent choices, parameterize genuinely one shared flag in common target-basis chart, NOT separate flags per donor pair.
2. For each i write actual linear leakage matrix M_i from §1. To extend L_i=ker M_i as regular subspaces near a witness, verify the rank of M_i is constant on the intended chart (e.g. symbolic rank upper and matching minor, or exhibit explicit rational kernel subbundle of the required dim compared to exact generic rank). Likewise if using isolated modes, verify ranks of the further linear equations inside L_i constant so those L_{i,r,μ} form regular subbundles. A mere nonzero minor giving lower bound on leakage/isolating rank is not enough: rank may INCREASE away from convenient specialization, shrinking allowed control spaces, which invalidates a witness using newly lost coefficients. This exact condition is the reason usual rank-open argument for ordinary full controls cannot blindly lift a specialized column flag.
3. With those domain/flag charts fixed, V_i/r/mode images via regular matrices have subset rank lower bounds that are open, so Rado sufficient inequalities can be lifted near the witness; if desired verify only the subset dimensions required by the Hall/Rado criterion. Each pair witness on SAME irreducible family gives nonempty rank-open; all actual common-core/true local rank and capacity opens can then intersect. Without regular rank/flag control, no asserted direct sum or filtered budget after perturb.
4. At actual nonzero physical configuration where all these identities hold, choose one array by §3 and use CP0806 exact Schur. If a regularized limit witness required column scalings of true image bases to retain kernels/cokernels, explicitly implement those at nonzero parameter as in nested h repairs; never count limit-only rank. 

This is a genuine conditional method for keeping a physical multicolumn prior budget per flag rather than overconservative FULL prior span. It identifies checkable finite linear rank identities for the remaining upper problem, not a new geometry claim proving them. In particular, the special nested multicolumn receiver's horizontal coker splitting before donor saturation does not itself furnish common lifted flags; external completion may enlarge/rearrange column image ranks and leakage kernels. In the old κ2 family independent upper remains unproved absent these actual identities. No H3/Lean or tensor sweep. Sources: CP0806 immutable 445979f3690c191449ba24a6268b476daaa1f377 physical Schur; accepted CP0854 actual tied Rado and previous nested multicolumn source SHAe763d8e21038aeade06dac5c6cfde02366960eb776c668b2fd5e541fac94197f. Separate new filtered rank formula proven here; independent math audit requested.

