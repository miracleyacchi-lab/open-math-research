# Actual C3 two-auxiliary mixed forest/Cauchy gate, arbitrary widths

Mathematical partial repair of terminal C3 mixed window from general two-aux reduction SHAa3796087d7a2a0d961b43baa8e94d73ab518d06dfaff1d661348df4d8e5c2477. Actual (a,b,3), a,b>=2, no ordinary or last-factor aux, A aux u=b+u', B aux v=a+v', 0<u'<=b,0<v'<=a. Exact expected if explicit balanced conditions below, otherwise certified partial lower only; no all C3/AOP. No finite rank computations.

## 1. True base residual and determinant rescaling

Let original physical factors A^a,B^b,C^3. Choose first b A-aux labels with B mark the distinct true basis e_j, C mark Y_j; choose first a B-aux with A mark e_i, C mark X_i. Take
    X_i=(1,x_i,0), Y_j=(1,0,y_j)
with all x_i,y_j nonzero and α_i=1/x_i mutually distinct positive rational, β_j=1/y_j mutually distinct positive rational. At each actual A-row i,B-col j conormal covector m_ij∈(C^3)^* must annihilate the true two independent marks X_i,Y_j. Thus its remaining line is determinant functional det(X_i,Y_j,z)=x_i y_j z0−y_j z1−x_i z2 on last-factor z. These independent per-cell conditions leave exactly ab scalar variables. Rescale unknown S_ij by x_i y_j (nonzero) so evaluation is S_ij*(z0−α_i z1−β_j z2). This is actual matrix chart, not generic coefficient substitution. Base raw a*b+b*a=2ab independently imposed. First base X/Y marks are fixed valid physical choices; nonzero final minor at such choices certifies actual generic rank.

## 2. Forest of actual extra A labels

Let q=b−u' (if q0 A alone may saturate upon true mixed condition by heavy theorem; here u'=b means original u=2b, v>=a, exact full by accepted heavy). Suppose q>=1. Partition b column indices into q nonempty groups of any sizes k_h≥1, sum k_h=b. For each group choose a spanning tree of edges between labels (tree on k vertices has k−1 edges). For every such edge (j,j') add ONE actual A-direction auxiliary with B mark e_j−e_j', last-factor mark z=(0,−1,−1). Number u'=b−q exactly, no extra owners. In each row i it imposes
    (α_i+β_j) S_ij − (α_i+β_j') S_ij' =0 .
All coefficients nonzero (positive α,β). Edges of each tree independent, all values (α_i+β_j)S_ij in one connected group equal a free scalar T_{i,h}. Thus exact conormal after these A labels parameterized by
    S_ij=T_{i,h}/(α_i+β_j), j in group h,
with aq scalar variables. Each A label contributed full a constraints, as tree incidence rank. Distinct columns in a component share genuine scalar relation, not independent fabricated rank.

## 3. Actual extra B labels and Cauchy ranks in all groups

Use v' actual B-direction labels with C mark e0=(1,0,0), and true A marks x^β freely chosen across a entries (notation independent of previous scalar X_i second coordinate). The column j in group h equation is
    sum_i x_i^β T_{i,h}/(α_i+β_j)=0 .
For fixed h of size k, coefficient matrix on a group variables T_{i,h} has rows (β,j), entries x_i^β/(α_i+β_j). Actual generic rank min(a,k v'): witness choose each x^β supported on its own disjoint subset of i of size<=k, cover min(a,k v') indices; if v' large enough, remaining unused labels can choose nonzero arbitrary (append). Within each support, k distinct β_j Cauchy rows and distinct α_i columns have full column rank (any square Cauchy determinant nonzero: rational combination with distinct simple poles and enough zeros forces zero numerator). Hence actual nonempty polynomial rank-open on ALL x labels for this group, possibly separately specialized support per group. For each of finitely q groups these opens live on same freely varying physical B-aux x-label product, irreducible, so intersect; no assumption separately independent x labels for different columns. Equation systems only involve their own group variables and therefore ranks add exactly.

Constructed physical conormal dimension
    sum_h (a−k_h v')_+.
Generic conormal no larger. Universal raw lower bound is (ab−a u'−b v')_+=(a q−b v')_+. When all products k_h v'≤a, constructed dimension equals a q−b v'≥0, proving expected independence. When all k_h v'≥a, constructed dimension zero, proving full ambient. More generally constructive partial bound remains correct even if signs mixed, no assertion rank defect. Choose balanced groups k=floor(b/q) and k+1 with remainder count b−kq. If remainder0 no mixing. Thus explicit sufficient gate: if ceil(b/q) v'<=a OR floor(b/q) v'>=a, exact expected. Repeat after physically interchanging A,B (u' and v' swapped, a,b swapped); either condition sufficient. This solves unbounded mixed families unrelated to factor count induction. The remaining strict rounding case in both orientations may need genuine simultaneous cross-component physical transfer; a failed forest bound not a true defect.

## 4. Scope and sharpness

Base+forest labels fixed by actual pure factors in their proper dimensions, B controls real available marks, Cauchy rank proof self-contained characteristic-zero algebra, no finite scan. Original t=w=0 only, exactly C3. The all-count arbitrary C two-aux reduction can consume any C3 terminal satisfying this gate; unsatisfied terminals remain. No generic claim of full Hom or independent entries within B-aux fiber; all k equations from same x. Group opens correct because α_i,β_j fixed mutually distinct and all groups' determinant-polynomials nonzero in same x-label space. If q0 simply use heavy actual theorem; if v'=a also B-heavy full. No proof all AOP or Lean.
