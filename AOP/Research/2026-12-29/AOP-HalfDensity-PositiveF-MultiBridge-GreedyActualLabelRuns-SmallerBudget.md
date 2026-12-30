# Positive half f multi-bridge groups: exact greedy label-run allocation halves bridge overhead

30 December 2026. Exact arithmetic improvement within independently accepted physical variable-even bridge cluster proof AOP-HalfDensity-PositiveF-VariableEvenClusters-MultiBridge-ActualIndividualLabels.md and tighter four-extra case. Same actual high label bridge reserves, literal pair rank, low/moment selected-data gates. No additional geometry or numerical B.

Let one group have m>=2 pairs (2m extras), H high targets, L=(n+1)H total physical labels. Write s0=n+1, R=A-n, P=a-2, C=g+f,F=s0 P, B0=3(R-1), balanced moment target counts H_i. For pair i define available literal column budget AFTER bundle rounding allowance
       U_i=2E-C H_i-B0.
We want consecutive label runs of lengths L_i (sum L), each >=Lmin as in actual bridge proof, so each split target touches only adjacent pairs. Let t_i be number of split-target labels in this run (at most 2(s0-1), or s0-1 for m=2). The physical bridge proof in fact only needs 
       U_i>=P L_i+R t_i
(not previous stronger P L_i+2R s0). Indeed exact total columns >=P L_i+R t_i+B0, bridge reserve costs R extra each, remaining ordinary pair bundle rounding B0. The same common index inequality R(L_i-t_i)>=C, ordinary labels >=2s0 follow from previous Lmin. Keep those, and all previous common index E gate to choose globally disjoint bridge reserves. As a safe individual cap require U_i>=P Lmin+R tmax, tmax=2(s0-1) for m>=3, s0-1 for m=2. Previously used stronger B1 gate with R*2s0 (or R*s0) also sufficient.

## Exact greedy allocation

List all H target label groups consecutively length s0. For a run starting at already selected prefix, first possible split-tail count a is determined by starting residue (zero if boundary, else s0 minus that residue). For L_i>=Lmin>=2s0, any split at beginning and end is on different target; at end split-prefix count b is the residue of ending prefix mod s0. Thus t_i=a+b. Cost C_i(x)=P x+R t_i(x) for integer run length x>=Lmin. Increasing x by one increases cost by at MOST P+R (sometimes decreases when ending exactly on target boundary). We never assume its monotonicity. The largest feasible x bounded above by floor(U_i/P) is a finite integer; can compute by enumerating s0 residue classes and solving their affine quotient inequalities.

Allocate first m-1 pairs greedily left to right. For each choose largest feasible length x>=Lmin with cost<=U_i AND leaving at least Lmin labels for each remaining pair. This always has x=Lmin feasible if initial L>=m Lmin and individual cap above. If any greedy maximum is restricted solely by leaving minima (i.e. x equals remaining minus all future minima), all later pairs can take exactly Lmin each and finish, all feasible. Otherwise for every first m-1 run x+1 is within remaining minimum constraint, but infeasible by maximality; hence slack U_i-C_i(x)<P+R, integer <=P+R-1. Last receives all remaining labels L_m>=Lmin; no need compute greedily. There are at most m-1 split target boundaries, and each split target of s0 labels contributes exactly s0 to total sum_i t_i across its two adjacent runs, so sum_i t_i<=s0(m-1). A sufficient aggregate budget
       sum_i U_i >= P L + (m-1)(R s0+P+R-1)
pays all actual bridge costs and all initial greedy slacks, hence last run also feasible:
 subtract first m-1 budgets, using their exact costs and slack upper, gives U_m>=P L_m+R t_m.
All runs positive, exact label total, split counts and physical common index inequalities preserved. Thus actual bridge rank proof applies without additional assumptions.

For scalar group capacity can use new allowance
      B_m = m B0 + (m-1)(R s0+P+R-1)
in H(C+F)<=2m E-B_m
instead of m(B0+2R s0+P-1) (or tighter old m=2 branch 2(B0+R s0+P-1)). Other Hmin and E individual/common reserve gates retain old sufficient values, and same selected-data size limit. At global allocation h<=sum integer group capacities, can again use conservative Delta>= #groups*(C+F)+sum B_m, or exact floors where available. This only changes sufficient bridge budget. No numeric B or generic unbounded grouping.