# Greedy marked-basis conditioned incidence: unbounded third-flattening lower bounds

Status M (paper necessary conditions, all ranks); C (executed exact arithmetic and greedy-order-statistic checks); Lean P; original conjecture O. Target Arxiv.0805.3777.isGenericRank_of_le_critical. Start ledger d0e98a4bfebd06edbf04331fcc8535557df877b2. Fixed source de4c0efe6f5b15b0994c9d4acdd21c450c700c8e. Read current ledger, RESEARCH_WORKFLOW.md, VERIFICATION.md, global-conormal-incidence (commit 8c61f996317a195de249d1be8280b19a34cf1820), previous generalized-weights and rank-two exclusion records. Sources Friedland https://doi.org/10.1016/j.laa.2011.05.008 ; Abo–Ottaviani–Peterson https://arxiv.org/abs/math/0607191 ; Landsberg–Weyman, On the ideals and singularities of secant varieties of Segre varieties; formal target https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/ . Related earlier order-statistic lemma and disjoint-slab incidence explicitly recognized: new point here is conditioning on actual marked basis inputs, rather than introducing free slice directions. Not full historical or literature-priority audit.

## 1. Setup and intrinsic rank bounds

Over C, sorted critical 5<=a<=b<=c<=(a-1)(b-1), r=ceil(abc/(a+b+c-2)), s=a+b-2,K=ab-r,h=r-c>=1. Generic independent actual x_i,y_i,z_i, each factor list full spark. V=ann of all r actual rank-one pairs x_i tensor y_i. N_i=V intersect marked left/right annihilator. Any conormal is a map A:C^c->V with A(z_i) in N_i for every i. Conversely such A is a conormal. t=rank A>0 is third flattening rank, NOT tensor CP rank. Let p0=min{1<=p<=a:p(a+b-p)>r}, nu=min{1<=p<=a-1:p(s-p)>=r}. If nu absent all N_i=0, so A=0. Otherwise p0<=nu, and any nonzero element of V has ordinary rank >=p0; any nonzero element of N_i rank>=nu and <=a-1. These follow from previous determinantal intersection theorem: projective rank<=p locus dimension p(a+b-p)-1 before r generic scalar rank-one cuts; after a marked pair quotient, p(s-p)-1 before r-1 scalar cuts. Upper bound by incidence at fixed nonzero matrix (each independent pair evaluation a nontrivial hypersurface). K=s also implies N_i=0. The generic opens for all labels and full spark intersect.

## 2. Greedy basis from the actual evaluations

Sort H_i=A(z_i) by ordinary rank (including zeros); greedily retain independent matrices until a basis of im A is selected. Denote selected labels i_j, nondecreasing ranks p_j, p=p_t. For any j, all matrices of rank less than p_j lie in a subspace of im A of dimension <=j-1 (by greedy spanning). Preimage under A has dimension <=c-t+j-1, and by full spark contains at most that many z_i. Thus if all r ranks are sorted nondecreasingly, position c-t+j has rank >=p_j, and the last r-c+1 positions all rank >=p_t. This also holds over any field with full spark. No assumptions of independent random H_i, and no use of the unknown conormal's input directions as arbitrary independent parameter choices.

## 3. Condition on selected third inputs: dimension inequality

Fix a choice of t basis labels and their ranks p_j; there are finitely many choices. Condition on their actual z_{i_j}, which are independent. For fixed such inputs, rank-t maps A for which A(z_{i_j}) are a basis with ranks p_j have projective parameter dimension at most
D=sum_j p_j(a+b-p_j)+t(c-t)-1.
Indeed extend the t fixed input vectors to a basis of C^c. Choose the t images in their rank varieties (affine dimensions p_j(a+b-p_j)), then express the remaining c-t images by t coordinates each, and quotient overall scalar. Requiring all intrinsic minrank restrictions only reduces dimension.

At a basis label z_i fixed, its x_i,y_i must belong to left and right kernels of H_i, codimension at least 2 rank H_i in the product of its two factor spaces. At a nonbasis active label, z_i varies; fixed A and z_i give same pair codimension, and ignoring codimension of the z_i rank stratum is valid. At a nonbasis inactive label, z_i in ker A has codimension t. Pair condition x_i^T H y_i=0 for ALL H in P=im A costs at least v=min(t,p0). Proof of this last statement: for fixed P all nonzero H rank>=p0. The map H->x^TH has kernel dimension j. For j=0 the y equations have rank t. For j>=1, incidence (x,[H]) with x^TH=0 has dimension <=a-p0+t-1; projection to such x has fibers dimension j-1, so x-stratum dimension <=a-p0+t-j. Then y obeys t-j independent linear equations; pair dimension <=a+b-p0. Hence pair codimension >=min(t,p0). No summing overlapping constraints. These dimensions apply also after restricting to the generic actual-pair open. Use affine factors, projective A.

Put mu=min(t+min(t,p0),2nu). At every label cost >=mu; at any active label rank p_i cost >=2p_i. By section 2 the combined cost is at least (c-t)mu+2 sum_{j<t} p_j+2(h+1)p_t. Over fixed A and fixed selected z, remaining factor variables are independent products stratified by the finite rank list. Counting fibers and comparing with dimension of the full factor parameter space (including the t fixed z as parameters in a base) shows a generic solution of rank t requires some p_j in [nu,a-1] with
sum_j p_j(s-p_j)+(c-t)(t-mu) >= 2h p_t+1.
If every possible list violates, finitely many basis-label/rank incidences all have nondense images. Since p(s-p) increases up to a-1, an explicit necessary condition is the existence of an integer p in [nu,a-1] such that
    t p(s-p)+(c-t)(t-mu) >= 2h p+1.                 (Q)
The maximum left minus right over p is a concave quadratic; evaluate the two endpoints and floor/ceil of (ts-2h)/(2t), clamped to the interval. This is an exact arithmetic test, not a sufficient condition for existence. It improves the earlier rank-profile estimates by conditioning on actual marked directions. It does not replace the previous multi-axis incidence theorem, which may independently be stronger for some profiles.

## 4. Simple universal bound, all axes

If t<=2nu then mu>=t, so (Q) implies t(s-p)>2h, hence t(s-nu)>2h. If t>2nu, then t(s-nu)>2nu(s-nu)>=2r>2h. Thus every nonzero conormal satisfies
    t(s-nu)>2(r-c),
    t>=1+floor(2(r-c)/(s-nu)).
Sections 1-4 work in ANY axis orientation, taking a,b as the other two dimensions sorted, c as frozen dimension, provided r>=c+1, actual factors generic, and the stated marked-minrank conditions; in the original critical formats r>=max(a,b,c)+1. If no permissible nu on any pair then all its marked normal spaces vanish and original conormal zero. This theorem is for unrestricted generic z, not the supported-block layout without its own full-spark replacement.

## 5. Uniform linear-in-a bound for every critical format

In addition to the new bound and Q, prior rank-two exclusion yields t>=3 for a>=5. For all sorted critical formats with nonzero conormal,
    t > a/3 - 1, equivalently t>=floor(a/3).
Proof: K>s (otherwise no conormal). Define d=K-s>=1, q=K/s>1, R=ab/s>=a/2. By ceiling budget rs>=cK, h>=r(q-1)/q, so h/s>=(R-q)(q-1)/q. Also q<=ab/(c+s)<=2R/3. If q>=2, then R>=3 and the concave function f(q)=2(R-q)(q-1)/q on [2,2R/3] has endpoint values R-2 and 2R/3-1; the latter is smaller for R>=3. The simple bound gives t>2h/(s-nu)>=2h/s>=2R/3-1>=a/3-1.
If 1<q<2, a<=9 follows from prior t>=3. For a>=10 suppose t<=a/3-1. Then p0>ab/(a+b)-2>=a/2-2>=a/3-1, so t<=p0<=nu and mu=2t. Write B=(a-1)(b-1)=ab-s-1. Since p(s-p)<=B and B-c=h+d-1, (Q) gives
    (2nu-t)h+1 <= t(d-1+t) <= t^2 d.
The last inequality uses d>=1,t>=1. But nu>=r/s=R-q>a/2-2, and h>=r d/K=(R/q-1)d>(a/4-1)d. Thus left side is greater than (2a/3-3)(a/4-1)d. This coefficient exceeds (a/3-1)^2: difference (2a^2-27a+72)/36 >0 for a>=10 by a=10+x (numerator 2x^2+13x+2). Contradiction. Done. This is an unbounded rank lower bound, NOT a proof of absence of all conormals. Previous normal-sum bound floor(s/(K-s))+1 can independently be combined with the new bounds.

For cubic n: r/n^2->1/3, nu/n->1-sqrt(2/3); simple bound /n tends to 2/(3(1+sqrt(2/3)))=2(1-sqrt(2/3))~0.3670068. Cubic formats are already known; comparison concerns only necessary conditions for hypothetical conormals.

## 6. Executed audit

Local Python exact arithmetic (Fraction/integer) audit.py; 50,176 sorted critical triples a5..30,b<=45,c<=min(B,100), including 260 with boundary/no nu. Comparing only the previously stated t>=max(3,1+floor(s/(K-s))) against adding simple bound: strict improvement in 46,114 formats; Q raises combined lower bound further in 31,789. No additional format had every t eliminated by these criteria (after excluding boundary/no-nu). Exact quadratic maximization compared with brute p enumeration on all candidate t inspected. 50,000 seeded large triples up to million-scale a checked exact arithmetic premises. These are not solved-case counts. Examples (10,11,12;r43) old/new/Q lower 3/4/5; (100,100,9000;r9785) 12/16/94; (1000,1500,2000;r666964) 3/607/607. 800 independent abstract full-spark matrix-image experiments over GF10007/10009, 2,891 greedy threshold checks, 1,475 zero evaluations (deliberately including inactive inputs), 289 cases with unequal selected ranks, no skips/retries, all PASS. These tests certify the order-statistic arithmetic/linear algebra for sampled maps, NOT generic conormal absence, not dense tangent tests.

Local hashes:
audit.py efce9ce5f09f9fa34a1dec472801aef60a463f58a4e5c7ea39f296f062027d16
audit.log 11f09ce5ab4326f39ed666d0aded6ce087e1c1916b5cc97dbc906cde1659e03a
greedy_audit.py 8eb55d9c8a5a46a2548fd16fc2c350bdb74c23302d0bd3d994953546a1392064
greedy_audit.log dfee0c4ef8967a673c363af1560b40f9afdd3a7f69f803846a664edaf3a545ba
Local lean/lake not available, no new Lean proof or official checker, no old repo writes. Remaining: the high flattening-rank strata survive this necessary bound. Combine actual marked-basis conditioning in more than one axis with compatible disjoint slabs and conditional singular-locus dimensions, or constructive full-rank method; avoid extrapolating finite checks. Original O.
