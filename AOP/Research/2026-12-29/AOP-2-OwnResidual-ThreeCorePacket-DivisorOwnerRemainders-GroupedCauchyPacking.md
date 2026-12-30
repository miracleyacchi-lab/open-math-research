# Own residual 3-core packet: divisor owner remainders, grouped Cauchy completion

30 December 2026 JST. PAPER theorem, no Lean. Extends audited unit remainder h=qn+1 packet to

    h=qn+r, q,n≥1, 1≤r≤q, r divides q, h≤e+1≤k.

Here e is the common exact residual dimension per selected own column in the literal 3-core reduction (a−t=m+2, original p=mk+ρ≥k, e=k−ρ−m≥0, all h selected own columns share t earlier killed A directions). Then q genuine additional radial probes supported only on these h own columns give exact rank min(qk,h e), without parity or equal-gap hypotheses. r=q is simply the divisible h case; r=1 previous theorem. No all-remaining global own theorem or arbitrary r not dividing q.

## 1. True formulas, physical owner classes

Reuse literal 3-core reduction: k−h virtual outside original pure AC-indexed labels x_j⊗b_j, m−1 A rows killed by (k−1) generic B radials each (own y_i adds the last), remaining r'=k−1−e W-radials on e3. Let x_i=(γ_i,γ_i t_i,1), γ_i=1/g_i, all t_i pairwise distinct, g_i nonzero. Choose Q=W^⊥ via basis rows a_j∈(C^(e+1))*, selected a_i=e_i^* for i≤h. Then coefficient variables V_{i,l} (i≤h,l≤e+1), V_ii=0, h e variables. With q actual probe A factors e2, common free C matrix U q×h, the output at coordinate j is exactly

    U diag_i((g_i−g_j)/(t_j−t_i)) (a_j(v_i))_i

(self term omitted when j=i). Q rank/nonzero row open imposed at end as in previous theorem. Physical row j>h corresponds to a virtual outside owner factor freely selectable through t_j,g_j, and a_j free as defining Q, not extra tangent mark.

Because r divides q, h=qn+r divisible by r. Partition selected h owners into s=h/r classes Γ, each r owners. Assign g_i the SAME nonzero value g_Γ within each class, distinct between classes. Repeated g_i are allowed since t_i distinct guarantees every true cross-normal denominator evaluating at e3 nonzero. Choose U generic full-spark, also satisfying all finite Cauchy-stack opens below. Each class complement has h−r=qn owners.

## 2. Selected and unselected coordinate Cauchy stages

For selected coordinate l≤h in class Γ(l), selected node j=l with a_l=e_l^*, g_l=g_Γ has zero coefficients on ALL same-class owners other than diagonal (and diagonal omitted). On the complementary qn owners it acts by nonzero column factors (g_i−g_Γ) times Cauchy 1/(t_l−t_i) and U columns. Add n−1 virtual rows a_j=e_l^*, g_j=g_Γ, t_j distinct new. Together the n row blocks give qn independent equations and kill exactly all variables V_{i,l} for i outside Γ. The remaining r−1 variables in that coordinate belong to Γ, excluding its diagonal.

For every unselected coordinate l∈{h+1,...,e+1}, assign a class Γ(l) independently, balanced cyclically so each class receives M_Γ coordinates, these counts differ by at most1. Add n actual virtual rows a_j=e_l^*, g_j=g_Γ, new distinct t_j. Again the qn complementary owner variables killed, leaving exactly r variables in Γ. Every Cauchy stack is square qn×qn on its selected complement: as before one can partition those owner columns into q n-subsets, choosing U row supports for that stack to obtain Cauchy minors. Thus each determinant is a nonempty open in the SAME U with fixed legal nodes; full-spark and all Cauchy rank conditions intersect. Every prefix of each n-block stack independent, so the initial h selected output blocks have q independent rows each, and each added virtual row here has q independent rows. Selected and unselected coordinate systems are independent because chosen a_j unit coordinate vectors.

## 3. Residual grouped activation and actual full-row batching

After these stages, every owner i in class Γ has remaining coordinates exactly all r selected coordinates of Γ except its own diagonal, plus the M_Γ unselected coordinates assigned there. Thus each owner in that class has

    t_Γ=r−1+M_Γ

independent residual scalars, and no variable in any coordinate assigned to a different class. The sets of coordinate indices assigned to distinct classes are disjoint. The class demands t_Γ are nonnegative and differ by at most1.

Let c=q/r integer. Because s=h/r=(q/r)n+1=cn+1≥c, schedule the t_Γ activations of each class by one periodic cyclic list of all s classes repeated min(t_Γ) times, followed by the cyclic subset needing one extra. (The extra subset consists of an initial segment by balanced assignment of unselected coordinates; choose the same order.) Chunk this list into groups of c consecutive entries, last possibly smaller. No group repeats a class because c≤s, and every class activated exactly t_Γ times.

For each such group of active classes use one genuine new virtual row j with g_j nonzero distinct from every class value, new distinct t_j, and a_j supported only on the union of the coordinate sets assigned to the active classes. On the true residual, only their owner variables appear. Their combined owner count is r times number of active classes ≤q. The corresponding U column submatrix has full column rank, and their scalar factors (g_i−g_j)/(t_j−t_i) nonzero. Hence the q output equations are exactly equivalent to one scalar condition a_j(v_i)=0 on each active owner, and have that many independent changes if the per-owner evaluations do.

For a fixed class Γ, the coefficient values of a_j on its coordinate set of size r+M_Γ are arbitrary, independently at every one of its t_Γ activations. For each owner i∈Γ, omit coordinate i; its remaining t_Γ columns form an invertible generic square matrix from these t_Γ rows. All r such nonzero determinants meet in this same coefficient array (generic full minors), and every prefix of rows independent. Different classes within the same virtual row use disjoint coordinate sets, so coefficients independently specifiable. Therefore these grouped actual rows kill every residual scalar, with exactly q independent rows per full activation group (c classes), last group possibly partial and saturating. This is genuine owner-variable coupling through actual a_j and U, not independent abstract constraints; each prior complement variable is already zero and only active class scalars contribute.

## 4. Exact count and rank at actual number of virtual nodes

Initial selected outputs: h row groups, q equations each. Additional base virtual row count:

    h(n−1) + (e+1−h)n = n(e+1)−h.

Residual total variables after base:

    Σ_Γ r t_Γ = h(r−1)+r(e+1−h) = r(e+1)−h = re−qn.

Grouped activation row count is ceil(Σ_Γ t_Γ / c)=ceil((re−qn)/q)=ceil(re/q)−n. Total additional virtual node count to kill all:

    n(e+1)−h + ceil(re/q)−n
      = ne+ceil(re/q)−h = ceil(he/q)−h.

If k−h available virtual nodes falls below this count, take prefix of ordered actual base and full activation rows. Every included block supplies q independent equations (including original selected h blocks), so rank qk. If k−h meets or exceeds count, actual variables already fully killed, append arbitrary virtual rows. Last partial block only when needed for saturation. Thus coefficient-model rank min(qk,he).

As before a row-sign prefix may not yet span all e+1 Q basis directions by its special chosen a_j. This is repaired rigorously by rank openness: the achieved maximal coefficient-matrix determinant is a nonzero polynomial minor in the free virtual a_j variables with selected coordinate rows fixed; Q-full-rank and rows nonzero form another nonempty open because k≥e+1, selected rows independent. Their intersection gives actual physical Q, W, and original outside e3 radial factors. Nonzero denominators and true U retained, all factors lift through the common A quotient. No inflated residual dimension; all packet-level variables were exact.

## 5. Limitations

This theorem covers h=qn+r for r dividing q, including central constant ratios with growing h,q when chosen divisor remainders, and the previously accepted q=2 merged adjacent packet cases. It does not address arbitrary remainder r not dividing q, where equal-size class activation cannot pack q owner columns in complete batches. Nor does it supply common previous advance schedules for all original owner columns or arbitrary joint own+exterior final rank. These remain distinct actual geometric/arithmetic obligations.
