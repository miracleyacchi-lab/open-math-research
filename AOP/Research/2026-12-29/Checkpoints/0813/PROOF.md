# Exact mixed binary pair conormal, and arbitrary even-axis direct same-sign floor/ceiling gate

2027-01-01 JST. A short direct characteristic-zero mixed tangent rank lemma and its explicit finite application to arbitrary even first axis. Abo–Ottaviani–Peterson already introduced same-sign splitting for mixed tangent conditions (Induction for secant varieties of Segre varieties, arXiv:math/0607191, Thm3.4/3.5); no novelty claim for the splitting principle or for any previously known covered format. The contribution here is an explicit all-t rectangular pair rank witness with no fixed-axis/width enumeration, and exact critical same-sign gate. Mixed-sign repair remains open. Strict paper upper is NOT needed where the upper gate below passes.

## 1. Local mixed binary exact rank

Take vector dimensions (2,b,c), 2<=t<=min(b,c), and s>=0 external marks. The span of t actual full tangent spaces and s additional generic first-factor arm spaces C^2⊗y_k⊗z_k has rank
    min(2bc, t(b+c)+2s).
Here external y,z pairs and own full pure factors are generic independently. Each external mark contributes AT MOST two new rows, not a generic arbitrary 2-plane of the ambient; the proof realizes actual first-arm pairs.

Let x_i=(1,lambda_i), distinct lambda_i, y_i=e_i in B, z_i=e_i in C for the t own actual labels i=0..t-1. Write p=b-t, q=c-t and respective head-plus-core decompositions. A dual conormal pair-valued bilinear form annihilates these own full tangents iff
- every head×head cell zero (own first-arm at diagonal, at offdiagonal the two independent own first vectors),
- head i×Ccore lies in the line w_i=(-lambda_i,1) annihilating x_i, so equals w_i phi_i on each Ccore vector,
- Bcore×head i similarly w_i psi_i,
- Bcore×Ccore F arbitrary genuine 2-vector bilinear form.
Thus exactly
    t q + t p + 2 p q = 2bc-t(b+c)
independent scalar conormal variables; own full rank t(b+c). Distinct w_i independent pairwise.

An external physical mark (y,z) gives the two components of the conormal evaluation H(y,z). We construct disjoint actual marks adding current independent constraints in pairs, except at most the last rank-one remainder when total conormal dim odd.

## 2. Complete explicit paired evaluation witness

First every core cell k,l uses mark y=e_(t+k), z=e_(t+l), imposing its two independent F component variables. All p q core cells covered. These choices leave arbitrary independent strips.

For every Ccore coordinate l, on the t head indices choose disjoint matching pairs i,j. Use mark y=e_i+e_j,z=e_(t+l). It imposes two independent constraints exactly phi_i(l),phi_j(l), since w_i,w_j independent. For every Bcore coordinate k, analogously use y=e_(t+k),z=e_i+e_j, imposing psi_i(k),psi_j(k). If t even all strip variables covered and every external mark adds exactly2 independent conditions; total conormal dimension even.

If t odd (thus t>=3), choose the per-coordinate matchings with one unmatched head, as follows. For consecutive pairs of Ccore coordinates l,l' choose unmatched indices i=0,j=1 respectively; match all other head indices disjointly within each coordinate. A final odd unmatched Ccore coordinate, if any, leaves index 0. For consecutive pairs of Bcore coordinates k,k' likewise choose unmatched indices 0,1; an odd final Bcore coordinate leaves index1. Each single coordinate has t-1 even available indices, so possible. After imposing all the matching-pair constraints, only one scalar strip variable per core coordinate remains. For each paired Ccore l,l' use one actual mark
    y=e_i+e_j, z=e_(t+l)+e_(t+l').
Here the two cross-strip terms already killed by matching are zero on the remaining kernel, leaving w_i phi_i(l)+w_j phi_j(l'), two independent constraints. Similarly for each paired Bcore k,k', use
    y=e_(t+k)+e_(t+k'), z=e_i+e_j
imposing two independent psi constraints. The unmatched head choices in paired coordinates differ, essential for independence.

If both core side counts p,q are odd, the final phi at head0 and final psi at head1 remain. Use one actual mark y=e_0+e_(t+k_last), z=e_1+e_(t+l_last). On residual kernel the head×head and core×core contributions are zero (F already killed), leaving w_0 phi_0(l_last)+w_1 psi_1(k_last), two independent constraints. If exactly one side count odd, one remaining variable is killed by one mark head basis times core basis, yielding the expected last rank1. If neither side odd, no remainder. Cases p=0 or q=0 automatically use the relevant strips only. If p=q=0 no external constraint needed. Thus a literal ordered list of floor(Cdim/2) marks each adds exactly two dimensions, followed by one rank-one mark iff Cdim odd, where Cdim=2bc-t(b+c). Deleting excess external marks gives every smaller 2s; adding arbitrary nonzero pure pairs after full rank gives all larger s. Rank nonzero minors on this actual factor tuple prove generic rank exactly min(2bc,t(b+c)+2s). No model replacing pure evaluations by arbitrary linear equations.

## 3. Exact even-axis global pair partition rank

Let a=2u>=4. Choose 2<=t_i<=b<=c for i=1..u, with sum t_i=R actual global marks. Decompose A=direct sum of u two-dimensional pair planes. Choose each mark in its assigned pair plane; its B,C vectors otherwise independently free across all marks. Under actual tangent projection to pair i, every own mark contributes its complete 2×b×c tangent, and every non-own mark contributes exactly the first-factor arm A_i⊗y⊗z (the foreign B/C arms remain in their own pair). Moreover these projected spans direct sum in the true tangent space: each full A-arm independently splits into the A_i components. Hence total rank is sum of pair projected ranks.

For pair i alone the local external factors all independent physically; §2 gives rank min(2bc,t_i(b+c)+2(R-t_i))=min(2bc,2R+t_i(b+c-2)). Its nonempty open condition on the SAME actual supported-A parameter family (own t_i vectors in pair i, global B/C factors unrestricted) may be witnessed at its own convenient specialization. Finite intersection over i nonempty on irreducible parameter space. We do NOT use different incompatible globally fixed external factors. Thus this partition proves a genuine rank at least
    sum_i min(2bc,2R+t_i(b+c-2)).
The exact parameter upper bound R(a+b+c-2) or ambient abc implies equality whenever all pair rooms have the SAME desired sign. This matches the AOP same-sign splitting mechanism, here with all local pair mixed source rank proven explicitly.

## 4. Exact floor and ceiling finite gates, no asymptotic threshold

Write ell=b+c-2, a=2u. At any actual R>=2u with R<=ub:
- for subabundant R (R(a+b+c-2)<=abc), set tmax=min(b,floor(2(bc-R)/ell)). If R<=u*tmax and tmax>=2, choose integers t_i in [2,tmax] summing R (fill incrementally or balanced). Every pair is subabundant, giving actual independence of the full R tangent spaces.
- for superabundant R (R(a+b+c-2)>=abc), set tmin=max(2,ceil(2(bc-R)/ell)). If tmin<=b and u*tmin<=R<=ub, choose integers t_i in [tmin,b] summing R. Every pair is superabundant, giving true full ambient span.

Apply lower gate at literal m=floor[abc/(a+b+c-2)], upper separately at literal r=ceil[abc/(a+b+c-2)]. No assumption of approximate floor. If both pass, all ranks expected directly by deletion/appending. When m=r, either gate supplies both. In strict balanced b<c where only lower passes, earlier strict V24 PAPER ceiling remains separate inherited dependency. Square lower never implies upper except perfect. These gates may already overlap V3 or known literature; no novelty/completion count. They apply to arbitrary even a and widths, not only the near-balanced envelope. They do not resolve mixed-sign partitions; failure is merely failure of this sufficient strategy.

At critical m divisible by u and m<=ub,m>=2u, lower gate automatically holds: global subabundance gives 2(bc-m)/ell>=m/u. This includes one genuine remainder class without needing a cubic threshold. Analogous divisible critical r with 2u<=r<=ub automatically satisfies the upper gate, by global superabundance. At nondivisible ranks the exact floor/ceil inequalities are decisive.

## 5. One true near-square example, both signs independently

Shape (8,8,11), a=8,u=4,b=8,c=11,D=25,N=704,m=28,r=29. V3 short bound floor[8(16-3)/4]=26 is insufficient. At m take t_i=(7,7,7,7), local rank each 2m+7*17=175, sum700=mD. At r take (7,7,7,8), each local 2r+t_i*17>=176, sum704=ambient. Thus both criticals and all ranks directly; no upper PAPER dependency. Not a claim no other local archived witness already proved this shape. This example was outside the listed old simple near-wedge union's V3/primitive gates and outside the new double-private-pole exact chart.

The executable local pair witness certificate implements the same physical matching labels and conormal evaluation formulas for exactly (b,c,t)=(8,11,7),(8,11,8) used here. It checks rank increases by 2 per paired actual mark, final rank1 iff needed over GF1009 with lambda_i=i+1; integral coefficients and nonzero mod-p minors certify those illustrative rational rank witnesses, but the general proof is the explicit symbolic construction above. No global numerical rank claim, no width sweep. The common physical global realization follows from §3 independently of the local certificate specializations.

Primary context: Abo, Ottaviani, Peterson, "Induction for secant varieties of Segre varieties," arXiv:math/0607191v3 (2006), https://arxiv.org/pdf/math/0607191, Thm3.4/3.5 and mixed examples §3. Here we use and reprove precisely the same-sign physical first-axis split, not an inference that their paper already proves all near-balanced shapes. Prior even-square paired-strip actual geometry AOP-2-General-Even-Square-Floor-Actual-Paired-Strip-Independence.md blob e971c94ed7e1fd5f95e689c01aae04ce84f62313 at 4eea452d770d5cd52fc29847ee5d939fe6123307 (AOP/Research/2026-12-29). This local full mixed pair witness is broader in p,q,t,s, and does not claim publication novelty. Independent audit requested. No H3/Lean modification.
