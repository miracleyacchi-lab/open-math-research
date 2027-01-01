# Exact prescribed three-factor ordinary direct-split dispatcher with two active column populations

2027-01-01 JST. New arithmetic exact consumer of independently audited direct one-vector-core D/E actual source-split theorem (immutable original SHA67fda1db037f26cd74ea1c6341945303d75eee39478a613a3d304965d0a84e36, independent combined direct/CRT audit d68fa3aeaa0149d51203836d2b464d905918dbdcaa55919bc8d2da9d437acf37). No new arbitrary projected map assumption. Gives exact necessary/sufficient arithmetic for existence of a binary coordinate roster within the following restricted direct certificate class, and actual sufficient ordinary rank theorem for ANY prescribed three dimensions/rank satisfying this gate. Failure does NOT show tensor defect, nor absence of all other rosters. No Lean/general AOP.

## 1. Exact incidence-independent D gap and weighted E gap

Given actual vector dimensions (P,d,e), each >=2, ordinary rank r>=1, designate F active E columns (1<=F<=e, F<=r<=d F) and H=e-F globally empty columns. We restrict the F active column populations to two consecutive integers c=floor(r/F)>=1 and c+1, with F_1=r−cF high columns, F_0=F−F_1 low, F_0>0. If F_1=0 only c occurs. Require each existing population <=d. Fix a binary roster with actual row degrees R_i and high-column incidence counts z_i. Total ∑ R_i=r, ∑ z_i=Z=F_1(c+1). Uniform empty-surplus-prevention cap
             R_i <= P−Cmax,  Cmax=c+[F_1>0]                     (CAP)
ensures R_i+C_j<=P at every empty cell, including inactive columns. CAP is deliberately conservative even when an occupied cell could allow a higher degree.

The actual direct theorem gives occupied true K split into same-row incoming scalars (R_i−1) and same-column incoming scalars (C_j−1); actual D/E difference-rate first derivative has disjoint source summands and distinct active/inactive target sets. For active column j of degree C_j, D_need−D_supply equals
   ∑_{i empty at j} (P−R_i−C_j) − ∑_{i occupied at j}(R_i−1)
 = (d−C_j)(P−C_j) − ∑_i R_i + C_j
 = f(C_j), where f(C)=(d−C)(P−C)+C−r.                          (D)
Thus the sign is EXACT and independent of which row labels occupy that column. For E in row i moving exclusively into empty columns, E_need−E_supply equals
  H(P−R_i) − ∑_{j occupied in i}(C_j−1)
 = HP − (c+H−1)R_i − z_i.                                     (E)
These are dimensions of true source/coker subspaces from actual geometry, not raw isolated rank guesses. Write w=c+H−1.

Lower mode means prove r ordinary tangent blocks independent. We require f(C)>=0 for every occurring C in (D), and wR_i+z_i<=HP for every row in (E). Upper means prove ambient span full: reverse both signs. At equality either side allowed. By prior exact physical direct theorem, satisfying one mode's conditions together with CAP yields actual desired tangent rank at r: all D columns and E rows witnessed by literal physical owner rates, common nonempty opens in one core/rate tuple and true direct K source/ Q target separation, then actual Schur. No further geometry assumption. The present note only dispatches these sufficient conditions.

## 2. Exact row-balance theorem within CAP/two column populations

Let R0=floor(r/d), v=r−dR0, 0<=v<d, and Rmax=R0+[v>0]. Define row count types (R0,d−v),(R0+1,v), discard type if multiplicity=0. Require 0<=Rmax<=min(F,P−Cmax). For each possible row degree R in [0,min(F,P−Cmax)], its integer z (high incidences) must obey 0<=z<=F_1,0<=R−z<=F_0. Add exact E sign:
 LOWER:
   L(R)=max(0,R−F_0), U(R)=min(R,F_1,HP−wR).
 UPPER:
   L(R)=max(0,R−F_0,HP−wR), U(R)=min(R,F_1).
Require L(R)<=U(R) for both present balanced row types. Also require
  (d−v)L(R0)+v L(R0+1) <= Z <= (d−v)U(R0)+v U(R0+1),          (SUM)
where absent type contributes zero and no condition on it needed. Column signs (D), active population constraints, Rmax cap, and at most two interval tests plus SUM are a constant number of integer operations for one F, no scan over d,e or r actual labels.

Necessity even allowing ANY row degrees within stated CAP: If an arbitrary row vector witnesses this class, all its R_i in feasible integer interval [0,min(F,P−Cmax)] and L(R_i)<=U(R_i). The max of affine functions L is convex, min of affines U concave on real R; feasible set L<=U intersected cap is an interval (possibly empty) since L−U convex. Thus for any x<y−1 among actual row degrees, replacing by x+1,y−1 stays feasible and preserves row total. The discrete convex increment L(x+1)−L(x) <= L(y)−L(y−1) gives nonincreasing sum L; reverse concave gives nondecreasing sum U. Each smoothing step decreases sum squares by 2(y−x−1)>0, hence finishes with all degrees R0 or R0+1, exact multiplicities. In particular balanced row types obey cap and nonempty integer intervals (affine coefficients integer), and aggregate L/U interval contains original high count Z. No assertion that physical incidences survive each smoothing step is needed: these steps only preserve necessary aggregate feasibility, and a new actual incidence construction follows. D signs depend only column counts so unchanged.

Sufficiency: choose integer z_i independently in their row intervals with sum exactly Z, possible by starting all lower bounds and distributing integer increments up to remaining upper capacities (SUM). If d or counts huge, this may be specified without enumerating rows: fill whole increments for each balanced degree class then at most one partial row per class, each interval uniform. Low incidence per row l_i=R_i−z_i in [0,F_0], high z_i∈[0,F_1], sums precisely F_0 c and F_1(c+1). Construct the actual binary incidence for HIGH columns by concatenating rows' requested z_i consecutive positions on a cyclic list of F_1 high columns, advancing counter between rows. If F_1=0, skip high. No repeated column within one row (z_i<=F_1), and total F_1(c+1) a multiple of list length ⇒ every high column appears exactly c+1 times, in distinct rows. Independently do LOW with l_i cyclic F_0 columns, total F_0 c ⇒ every low column c distinct rows. Two column types disjoint, combined row degrees exactly R_i. Empty columns never occupied. Thus this is a CONSTRUCTIVE exact binary roster with true CAP and both local signs. Direct theorem yields genuine rank, not merely a bipartite capacity claim. This proves equivalence to existence in restricted two-population/CAP/sign class without any balanced-row assumption a priori.

For given actual (P,d,e), compute exact r_f=floor(Pde/(P+d+e−2)), r_c=ceil(...). If this gate holds lower at r_f and upper at r_c (possibly different F and rosters), actual expected ordinary ranks for every rank by whole point deletion/append. At perfect r_f=r_c, one successful side suffices since raw equals ambient. Permuting actual vector factors allowed, must evaluate same formulas in chosen actual order. Failure is only this sufficient physical pattern, not proof of defect.

## 3. Exact interval search over F, no loop over potentially enormous e/r

For fixed (P,d,e,r,mode), balanced row types R0,v,Rmax fixed independent of F. Any possible c within CAP satisfies 1<=c<=min(d,P−Rmax)=Cbound. Consider each integer c in this bounded minimum-axis range. F must be in positive integer interval
       ceil(r/d) <= F <= min(e,r).
Case F_1=0: happens at unique F=r/c if divisible; evaluate O(1) gate (then Cmax=c). This also handles absent high group safely.
Case F_1>0 (requires c+1<=Cbound): integer floor c and positive high remainder equivalent
       floor(r/(c+1))+1 <= F <= floor((r−1)/c).
Intersect with above positive F interval; D signs f(c),f(c+1) are constants in this branch. Rmax<=F additionally (necessary; already implied by r<=dF but may check). Rmax<=P−c−1 also branch constant. Within it F_1=r−cF, F_0=(c+1)F−r, H=e−F, w=c+e−F−1, Z=(c+1)(r−cF) all AFFINE in F. Thus each L(R),U(R) for either fixed degree is max/min of at most3 integer affine functions F. 
Every L(R)<=U(R) equivalent to all pairwise lower-affine <= upper-affine comparisons. Aggregate lower <= Z equivalent to every affine combination obtained by taking one lower term per present row type and multiplying by respective counts, summing, <=Z (max of sums exact; at most3² combos). Similarly aggregate upper >=Z equivalent to all combinations of upper terms >=Z (min of sums). All these are finitely many exact integer affine inequalities in single F. Solve each by floor/ceil division and intersect intervals. There is at most one surviving integer interval per fixed c,positive-high branch; equality/no-high branch at most single value. No numerical root approximations, no large F enumeration. Search cost O(Cbound) branches each constant number of integer arithmetic operations (Cbound may grow with P; not claimed constant overall), plus possible output intervals. The minimum vector axis may be chosen as P to minimize range. For each returned interval ANY integer F in it is an actual certificate; if only one certificate wanted choose endpoint. 
The accompanying Python implementation exactly matches these formulas. Tests compare O(1) gate to independent exhaustive arithmetic row-pair DP on small shapes, and interval search to independent enumeration of F only in small tests. They are diagnostics, not tensor rank computation nor foundation of mathematical theorem.

## 4. Precise scope
This theorem is not a reduction of arbitrary AOP to row balancing. Restricts single vector W (exact three factors), binary roster, consecutive active populations, uniform global CAP even at occupied cells, empty target E columns for E moves, and every column/row correct sign. Other mixed or nonuniform cases can be genuinely nondefective without passing. For example old direct q=1 upper with one extra owner can violate uniform CAP at its new occupied high-high cell but still pass prior actual theorem because only doubly changed cell is occupied. This note DOES NOT remove or misclassify those older actual proofs. New exact type-specific exception extension could relax CAP, separate future source. Existing direct odd/CRT families retained; overlapping successes are not new theorem counts. No H3, no Lean, no official submission. Peer independent mathematics audit requested.
