# ALL required own-core motifs for arbitrary middle width: exact complement flow and symbolic physical shift rank

30 December 2026 JST. PAPER theorem completes the remaining Core m hypothesis of AOP-2-GeneralMixedWidth-FiniteCoreMotifReduction-And-ExactFinalSubspacePackets.md, for every k>=3 and k<=m<=2k-1, using no finite field motifs. Its paired symbolic cross theorem AOP-2-GeneralMixedWidth-AllCrossMotifs-SymbolicActualShiftRepair.md parent independently PASSed. Together with final-packet reduction this yields exact generic mixed rank for ANY middle vector width k>=2 with own count p>=k and p<=min(a,C), arbitrary external pure AC fibers q. This is a major all-width LOCAL theorem, NOT global AOP or arbitrary fractional parent theorem. No Lean. The new core proof requires genuine directed external shift multigraph, proved by uniform fractional complement and integral flow, plus actual grouped target rank.

## 1. Exact own-core equation system and baseline

m own row/last coordinate labels, middle width k, own middle y_i∈C^k generic. Cell T_ij∈(C^k)^* for i!=j in ann(y_i,y_j), own diagonal zero. Exact core dimension
    D=m(m-1)(k-2).
Write n=m-1, u=m-k (0<=u<=k-1). For either q=floor(D/k) or ceil(D/k), choose balanced positive t_j integers with
    sum_j t_j = m n - q,
i.e. floor/ceil of average (2n/k up to <1/m). Put c_j=t_j-1, s_j=n-t_j. These are nonnegative. We will use s_j actual external tests at column j, sum s_j=q. Their baseline pure labels x_(j,l)⊗f_j, x_(j,l) generic row vectors of C^m (l=1,...,s_j). Since diagonal T_jj=0, their own coordinate j component irrelevant. Let Q_j actual dual t_j-plane in the coordinate-j-zero hyperplane, annihilator of these s_j projected vectors. Generic such Q accessible independently per column.

The exact cell constraints on a column j are equivalent to vector matrix in Q_j⊗H_j, H_j=ann y_j dimension k-1, with n further row equations
    evaluation at own row i on Q_j, paired with y_i on H_j, zero   (i!=j).
Indeed all components a_(s,j) lie Q_j by external tests and diagonal zero; col constraint sum_s y_js a_(s,j)=0 puts tensor in Q_j⊗H_j; row i constraint says middle vector there annihilate y_i. Fix basis of Q_j, row restriction covectors q_i∈Q_j^* are arbitrary rows of an embedding of Q_j into coordinate-j-zero C^m, subject only full column rank t_j. For fixed j, generic y_i restricted to H_j (i!=j) give generic independent up to k-1 vectors; they can be prescribed freely by y_i up to component y_j. Hence row constraint rank exactly n as long t_j(k-1)>=n: choose generic pure covectors in Q_j^*⊗H_j^*, rank min(n,t_j(k-1)) since pure tensors span. More fully this follows from grouped rank lemma §2 with one constraint each. Generic opens for every j intersect in common own y and external x arrays. Define exact baseline residual dimension
    b_j = t_j(k-1)-n = (k-1)c_j-u >=0.
Proof nonnegative: t_j>=1; if t_j=1 then n=k-1 (at n=k average exactly2, higher n average sufficiently above2), then b=0; else t_j>=2 and n<=2k-2. Also t_j<=n (n=k-1>=2, t_j<=4 for m<=2k-1, small k cases direct). Thus all true baseline column residual dimensions as stated. Total residual sum
    sum b_j = D-(k-1)q.
For floor q this is q+remainder, for ceil q at most q. Desired consume min(q,sum b_j) by real shifted external pure tests.

## 2. Exact target grouped rank including repeated source columns

Fix a target column j. An incoming shifted test from source i!=j will add one constraint of form actual external x_(i,l) restriction to Q_j times middle y_i restricted to H_j. Suppose receive l_i such tests from each source i≠j, with l_i<=t_j-1. Together with its n baseline row constraints, this is a grouped system of p_i=1+l_i<=t_j covectors in Q_j^* paired with SAME y_i on H_j. Claim generic rank min(sum p_i,t_j(k-1)) with actual variables.

Elementary grouped proof: take t_j coordinate axes for Q_j^*. Allocate to each group i a subset of p_i distinct coordinate axes, balanced across all groups (cyclic successive segments of length p_i through the t_j axes, so counts differ by at most1). Take its baseline row covector q_i as one chosen axis, and its l_i incoming external vector restrictions as the other axes. Choose y_i restricted to H_j generic so every subset of at most k-1 such vectors independent (multi-moment curve or ordinary generic position). Then equations decompose along Q_j coordinate axes, and rank per axis min(number of groups using it,k-1). Balanced counts imply sum rank=min(sum p_i,t_j(k-1)) exactly. The baseline embedding rows q_i at this coordinate rank witness might not yet span Q_j^*: that is harmless. The displayed rank minor is polynomial in arbitrary row covectors q_i and incoming test covectors and y_i; nonzero at this algebraic assignment, hence persists after choosing generic q_i with full t_j rank (n>=t_j) and arbitrary close actual choices. Such full row matrix is exactly embedding of a t_j-plane Q_j in coordinate-j-zero C^m; choose its s_j annihilator x_(j,l) independent to realize it. Incoming x_(i,l), i!=j, are independent free variables of their own SOURCE-column arrays (not defining target Q_j), so any assigned functional on Q_j can be lifted to actual C^m vector. If such provisional lifts fail source tuple independence, release to generic actual columns: per-target rank minor is nonempty open, source generic independence separate nonempty open. Thus actual fixed-target grouped rank open nonempty without assuming independent matrices across targets. The same y_i for all repeated incoming from source i is fully respected by group allocation. For each target j separately prove this open; finite intersection in actual common y and external x array product (irreducible) gives all. Generic y_i middle labels additionally every k independent, all these opens meet.

Thus if target incoming total <=b_j, baseline n constraints plus incoming independent, reduce residual by exactly that total. If incoming total b_j, kill target exactly. Need a graph assigning labels to target slots with these capacities.

## 3. Uniform no-self complement flow: exact all m in [k,2k-1]

Want assign each of source i's s_i external labels to some other target j, at most c_j=t_j-1 incoming from a fixed source into that target. For q=floor all q labels used, target receive at most b_j. For q=ceil fill every target b_j, some extra labels may remain unshifted. Total signed room just above/below q by preceding calculation.

Set C0=sum c_j, A0=C0-n+1. Maximum outgoing of source i = C0-c_i, and prescribed supply s_i=n-1-c_i. Complement (missing edges from full directed multigraph capacities c_j) therefore row total A0 if all source labels used, or >=A0 if some unused. Maximum inbound of j is n c_j; desired b_j=(k-1)c_j-u. Complement column lower/target is
    B_j=n c_j-b_j=u(c_j+1).
Thus for floor seek integral complement with row EXACT A0 and col >=B_j; for ceil row >=A0 and col EXACT B_j. Edge capacity c_j, no self. This formulation avoids unproved multitype Hall inequalities.

If m=k (u=0), q exact integer, C0=k-2=n-1, so A0=0 and B_j=0. Take zero complement, full original allowed edges. All row and target counts match.

For m>k and except k=3,m=5, all c_j>=1 and every b_j>=1. Indeed only t=1 occurs when m=k; possible zero b_j with t=2 requires n=2k-2, i.e. m=2k-1, where average 4-4/k>=3 for k>=4, so no t2 (at k4 exact3). If k3,m4 t2, b1 positive. Thus n c_j-B_j=b_j>=1, and B_j>=2u>0. Balanced c_j differ by at most1, so B_j differ by at most u. Let L=(sum_j B_j)/m, delta_i=(B_i-L)/n, sum delta=0, |delta_i|<=u/n. The explicit FRACTIONAL matrix on i!=j:
    X_ij=B_j/n + (n delta_i+delta_j)/(n^2-1), X_ii=0.
Check column sum B_j: off-diagonal delta_i sums -delta_j, correction cancels. Row sum (sum B-B_i)/n+delta_i=L exactly. Correction magnitude <=u/[n(n-1)] <1/n since u=n-k+1<=n-2. Lower base B_j/n>=2u/n; upper margin c_j-B_j/n=b_j/n>=1/n. Hence every entry between0,c_j, exact fractional capacity.

Total complement row demand m A0 minus total B equals sum b_j-q (double-count available directed capacity). For floor L<=A0. Thus fractional assignment with column exact B_j and row cap A0 feasible; integral maxflow with integer bipartite capacities supplies integral assignment with same. Extend rowwise until each row exactly A0 by adding arbitrary available unit edges, legitimate since total row cap C0-c_i>=A0 (s_i>=0), and no upper bound on target total beyond edge caps. Then each target col>=B_j. Complement original edges uses every source s_i and target count<=b_j.

For ceil L>=A0. Fractional X scaled in each row to total A0 (if A0=0 take0) gives row exact A0,col<=B_j, integral maxflow yields such integral matrix. Then extend each column to exact B_j by arbitrary available edges (col cap n c_j>=B_j), row sums can only increase. Complement yields original incoming b_j all, outgoing <=s_i. All unused source labels can remain at source.

Exceptional k=3,m=5: n=4. Floor q6, t-list one2 four3; c-list one1 at index0, four2 at1..4. Source supplies 2 for0,1 others; target demands0 for0,2 others. Explicit original edges 0→1,2; 1→2;2→3;3→4;4→1. Ceil q7, two c1 lows0,1, three c2 highs2,3,4. Source supply2 lows,1 highs; target demand0 lows,2 highs. Edges 0→2,3;1→3,4;2→4;4→2;3 unused. All edge caps respected, correct sums. Relabel balanced t list to choose these indices. This covers every k>=3,m∈[k,2k-1] and both q. No dimension scan used in proof.

## 4. True pure label perturbation and exact core rank

Take the graph allocation of §3. For each actual external label x_(i,l)⊗f_i assigned to j!=i, replace its col vector by f_i+epsilon f_j; unassigned labels unchanged. Cell array own row/col labels unchanged. At finite epsilon its k true external eval equations on all middle components:
    a_(s,i)(x_(i,l)) + epsilon a_(s,j)(x_(i,l))=0.
Multiply by y_(i,s) and sum. The source column constraint sum y_(i,s) a_(s,i)=0 kills first term exactly. Divide by epsilon to get extra scalar (finite at0)
    sum_s y_(i,s) a_(s,j)(x_(i,l))=0.
This is a genuine equation in span of physical external tests and actual source column own constraint at epsilon nonzero, no arbitrary rows. At epsilon0 target j baseline system exactly §1 and extra grouped rank-one constraints §2 (same y_i as its row restriction). Caps c_j ensure l_i<=t_j-1. The grouped lemma and common per-target opens imply:
- q floor: each incoming count<=b_j, every added scalar independent on that target residual; total q independent. Baseline total residual D-(k-1)q, leaving D-kq, exactly remainder.
- q ceil: each target incoming exactly b_j, kill all baseline residuals, zero.
Thus at augmented epsilon0 exact desired rank, some actual finite small epsilon nonzero retains at least this rank (nonzero minor), and all appended equations are redundant true physical tests at epsilon!=0. Can't exceed dimension count. Hence actual q tests attain full min(kq,D). All x,z labels true rank-one, own diagonal restrictions exact.

For Core hypothesis need one sequence prefix floor and next test full if remainder. We proved existence separately at floor and ceil; full-minor conditions are nonempty opens on actual product of ceil tests and generic middle y labels (extend floor witness by arbitrary one if needed). Their common irreducible intersection gives one sequence attaining both. Every floor-prefix removes k dims by row independence, final residue partial only. This is the exact core motif demanded by parent finite reduction, now symbolic for all widths.

Together with symbolic Cross motifs and final residual subspace packet theorem, the mixed local rank of any k>=2 with p>=k and p<=min(a,C), arbitrary q external simple A⊗C fibers, is generically expected. The p<k independent-middle formula separately exact (not always expected). For k=2 previously direct pencil proof. No inference to p>a or p>C, or to mixed-sign parent block splits. This is a universal LOCAL mixed theorem, substantial toward arbitrary-order but not full AOP. No Lean.
