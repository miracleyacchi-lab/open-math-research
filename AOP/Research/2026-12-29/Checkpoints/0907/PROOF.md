# Simultaneous coordinate-specialization induction with arbitrary prescribed factor sizes

Status: new paper-level, exact geometric argument and integer roster validator. No Lean claim, no global AOP closure. Ordinary base-rank certificates used by the examples are obtained from the separately archived prescribed-format dispatcher (pin the source hash). A MILP solver, if used, is only a source of a proposed integer roster, and its floating-point answer does not establish a theorem. The roster is independently checked over integers/rationals.

## Theorem

Work over the complex numbers, with all original factor vector dimensions d_j>=2. Choose a nonempty proper subset I of the actual factors (no replacement of several varying factors by a single vector space). Write
\[
G=\prod_{i\in I}[d_i],\quad M=|G|,\quad
B=\bigotimes_{j\notin I}V_j,\quad P=\prod_{j\notin I}d_j,
\quad S_B=1+\sum_{j\notin I}(d_j-1),\quad
S=S_B+\sum_{i\in I}(d_i-1),\quad N=MP.
\]
Let D_B(t) be the actual affine tangent-span dimension at t general decomposable nonzero B points (D_B(0)=0). Suppose nonnegative integers p_g sum to r. Let n_g=sum_{h:dist_H(g,h)=1}p_h, with actual Hamming distance in G. Then the original generic affine tangent-span dimension at r points is at least
\[
\sum_{g\in G}\min(P,D_B(p_g)+n_g). \tag{1}
\]

Consequently, at r with rS<=N, it equals rS if (for every g) D_B(p_g)=p_g S_B and p_g S_B+n_g<=P. At r with rS>=N, it equals N if (for every g) D_B(p_g)+n_g>=P. Apply at the true floor/ceil of N/S and pass to subsets/supersets of an actual full-rank configuration to close all ranks of exactly that prescribed format.

## Geometric proof, including shared marks

At every actual grid vertex g put p_g points whose selected axes are the coordinate vectors indexed by g; all remaining axes are general individual base-factor vectors. The ambient original tensor space is the direct sum of M copies of B, one per grid vertex. A point anchored at h contributes ordinary affine B tangent directions in cell h. Variation of a single selected factor changes exactly one Hamming coordinate and contributes its own pure B tensor into each such neighboring cell. All these contributions can be selected independently as vectors in the original tangent space by varying the designated coordinate vector or just the base tangent; hence the sum across cells is an actual direct sum, not a sum after unjustified projection. In a given cell the p_g owner tangents and n_g incoming pure tensors use disjoint indices of the original points, so may first be regarded as independent general choices.

For any fixed proper linear subspace W of B, the pure tensors in B cannot all lie in W: the elementary coordinate pure tensors are a basis. Thus a general additional pure tensor increases dim W by exactly one until full, by a nonempty Zariski-open rank condition. Iteration yields the exact cell dimension min(P,D_B(p_g)+n_g). For each cell separately the condition of attaining that dimension is a nonempty open subset of the same irreducible product of all original base-point parameters: the other points are unused parameters. The intersection over finitely many cells is nonempty. This is why the use of the same incoming tensor in several cells causes no rank loss at the simultaneous configuration. The resulting actual specialized configuration has (1); genericity in the original unspecialized product gives a lower bound for the generic dimension. For the lower conclusion sum the cell values and use \(\sum n_g=r\sum_{i\in I}(d_i-1)\). The original tangent rank is at most min(N,r S), from the single-point tangent dimension S. No mixed-room assumption or auxiliary external vectors are supplied.

## Certified base-rank lower interpolation

The actual sequence D_B is nondecreasing; its successive increments are nonincreasing. For general t+1 owner points, all subtuples achieve their respective generic dimensions. The dimension gained by adjoining the tangent T of the last point after t previous tangents is dim T-dim(T intersect previous sum); using only t-1 of those previous points can only increase this gain. Consequently the piecewise-linear extension of D_B is concave. Every chord between certified lower values D_B(t_i)>=v_i is below D_B. Take the upper concave hull of a finite set of such points, including (0,0) and a certified saturated point (t_f,P), and extend constantly beyond t_f. It is still below the actual rank: each hull vertex is one of the certified points, its adjoining chord follows by concavity. Call this lower function H. Its slopes are nonnegative and decreasing; H is the minimum of the affine extensions of its line pieces and the constant P.

For an upper certificate it therefore suffices to require L(p_g)+n_g>=P for each affine piece L of H. These are finite exact rational linear inequalities. For the lower certificate any known ordinary independent rank A guarantees independence at all p<=A by taking subsets, with no need for independent certificates at every p. Impose 0<=p_g<=A and S_B p_g+n_g<=P. Both lower and upper reduce to integer feasibility with exact certificate checking; a solver failure, incomplete base knowledge, or budget expiry proves neither absence of a roster nor a geometric defect.

If the complete sequence D_B is known, the per-cell conditions with D_B instead of a lower bound are necessary and sufficient for this *particular coordinate specialization* to attain expected lower dimension or saturation: owner/base generic dimension and plain added points are exact. The specialized dimension can never exceed its generic-base value. This converse does not apply to unrestricted original Secant/Terracini configurations.

## Exact arithmetic obstruction to all coordinate rosters

For any selected axis i, consider the subset of grid vertices whose i-th coordinate is x. Let R_x=sum_{g_i=x}p_g. Then summing the raw owner-room quantity p_g S_B+n_g over that subset yields
\[
(S-d_i)R_x+r. \tag{2}
\]
Indeed each within-slice Hamming coordinate contributes d_j-1 incoming marks per owner; the i-axis contributes precisely r-R_x incoming marks. There are M/d_i cells, ambient size N/d_i. The lower case requires every slice's raw owner-room <=N/d_i. In the upper case D_B(p)<=S_B p implies the raw owner-room must be >=N/d_i per cell, hence also per slice. Since the largest R_x>=ceil(r/d_i) and smallest R_x<=floor(r/d_i), the necessary conditions are respectively
\[
r+(S-d_i)\lceil r/d_i\rceil\le N/d_i,
\qquad r+(S-d_i)\lfloor r/d_i\rfloor\ge N/d_i. \tag{3}
\]
This is universal for every (possibly very uneven) integer roster on any selected subset. If *every* axis fails one of the sign-appropriate inequalities, no nonempty coordinate Hamming split of this form can close that sign. It is an obstruction to this proof method, not to the AOP statement. For example both true signs fail all axes for (8,8,8,8) and (9,21,27,64). Their exact remaining obligation is a non-coordinate or mixed-sign geometry, or another independent theorem/monotonic anchor; adding more coordinate subsets or repeating roster MILP cannot help these endpoints.

## Parameterized arithmetic family

If a modulus q divides all the selected d_i, choose l residue classes T in Z/q, 0<=l<=q, and set p_g=m+[sum g_i mod q in T]. Then |T-selected|=Ml/q exactly (the homomorphism/fiber count follows already from any selected coordinate). Every selected-axis line contains exactly d_i l/q marked vertices. For a vertex with indicator e in {0,1}, incoming n_g=m\sum(d_i-1)+ (l/q)\sum d_i-|I|e. Thus only two scalar tests are needed:
\[
D_B(m+e)+m\sum_{i\in I}(d_i-1)+(l/q)\sum_{i\in I}d_i-|I|e\quad(e \text{ which occurs})
\]
must be >=P for upper, and for lower D_B(m+e)=(m+e)S_B and the expression <=P. This is a uniform arbitrary-factor certificate on precisely the genuine ranks r=M(m+l/q), with no sweep over dimensions or points. Other integer rosters can be searched and checked using the preceding theorem.

## Boundary of the result

This complements the previously archived direct signed star/relay geometry, one-axis exact induction, and critical-preserving coordinate heredity. Each true sign can consume a different route. All-rank closure is claimed only when both true critical endpoints are covered (or a known defect is explicitly handled). Neither the theorem nor an arithmetic solver offers a theorem for the unhandled mixed-sign endpoints. The attached example outputs record sources of ordinary base inputs, integer roster, exact checks, and any search truncation separately. The work does not alter H3 or upstream repositories.
