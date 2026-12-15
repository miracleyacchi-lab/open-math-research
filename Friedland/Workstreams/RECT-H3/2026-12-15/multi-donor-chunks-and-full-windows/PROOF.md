# RECT-H3 G39 — full-window transfer and multiple partial donors on disjoint third-factor chunks

2026-12-15 JST. The common ledger reports G38, the first-layer half-square/cut-lattice extension and other parallel Gale work. This note extends the actual two-plane construction, not the general noncontainment Gale argument. No unqualified H3 claim.

## 0. Data

Let A=2s>=6, B>=4, L=A+B-2<C<(A-1)(B-1), r=ceil(ABC/(L+C)). A may be either non-largest axis; sorting A,B recovers the original format. Write r=sm+q, 1<=q<s. Use s two-planes with M_g=m or m+1 actual labels (q of the latter), K_g=2B-M_g, D_g=M_g-B. As in G38, m>=B, K_g>=2 and M_g<C. On the genuine group of M_g labels the ordinary order-zero conormal reduces to a map from C modulo its own third factors into the K_g-dimensional annihilator of its own radial products; even when M_g=B, the middle columns span B. The quotient maps P_{g,1},P_{g,2} are free on a nonempty open of realizable rank-one kernels. For K_g=B the simple-spectrum square pencil argument is G38 §1.2.

## 1. G39A: actual full/partial graph gate

Choose, for each source h, a set F_h of full receivers not containing h, and optionally ONE partial receiver p(h) outside F_h union {h}. Different sources MAY have the same partial receiver. Define

    f_h=sum_{g in F_h}(K_g-2),       d_h=D_h-f_h.

Require f_h<=D_h. For any target g write full incoming S_g={h:g in F_h}, partial incoming T_g={h:p(h)=g}, and let

    Z_g=(union_{h in T_g} F_h) \ ({g} union S_g union T_g).

The groups Z_g are excluded from free ordinary supply at target g. Their quotient matrices can enter a partial donor's full-column normalization, so counting their middle factors as independently free after that test would be invalid. When F_h subset S_g union T_g for every h in T_g, Z_g is empty (the uniform cyclic construction is an important instance). No graph closure hypothesis is required in the general version.

Define

    l_g=C-M_g-sum_{h in S_g} M_h,
    N_g=r-M_g-sum_{h in S_g union T_g union Z_g} M_h,
    d(g,h)=min(d_h+2,K_g).

If l_g<=0 target g is finished. Otherwise choose at most one main donor j_g in T_g (possibly none). For all other h in T_g choose integer third-factor chunk lengths lambda_h>=0 with

    K_g lambda_h <= M_h d(g,h),
    sum lambda_h <= l_g.

Put l'_g=l_g-sum lambda_h. If l'_g=0 target g is finished. If no main donor, require K_g l'_g<=2N_g. If main donor j exists, require

    M_j d(g,j)+2N_g >= K_g l'_g.

If M_j d(g,j)<K_g l'_g and a main donor is used, also require

    M_j+N_g-l'_g >= floor((K_g-1)/2).                  (line gate)

Then H3 holds. The data/conditions are explicit integers, not existential assertions about the final determinant. A simple choice for chunks is to take the maximum floor(M_h*d(g,h)/K_g) capped by the still unused length. All claims for arbitrary dimensions below are proved from this gate.

### 1.1. Full-source normalization, simultaneous genuine rows

Use the genuine first-factor perturbation and zero-at-order-zero row combinations of EVEN_FOUR §1, separately for each source. Toward each full receiver give the component t_i^2 e1. If p(h) exists, give it a freely chosen small component epsilon*x'_i. On each source label, restrict the target evaluations by their ordinary two A-arm rows. The full-receiver columns have dimension f_h. Using the monic moment-marker construction with D_h markers, one retained predecessor per marker and initial B-D_h>=2 retained exponents, assign K_g-2 distinct marker predecessors to receiver g (none if K_g=2). In its quotient P_{g,1} sends them to the first K_g-2 distinct coordinates and sends the constant exponent to the next coordinate; P_{g,2} sends the constant exponent to the last. Other predecessor images are zero. The completed quadratic divided difference at a marker is exactly the predecessor coordinate, modulo the ordinary A rows. The ordinary rows have independent last coordinates, so the f_h combined columns have rank f_h at every h label. Their common left kernel is precisely the unassigned d_h marker coordinates. For K_g=2 the ordinary two rows alone already give full evaluation. Quotient freedom and nonzero minors make this a nonempty open on the genuine parameters. Intersect all source/label opens.

Eliminate the full columns and divide the projected derivative rows by epsilon. This is the ordinary-row kernel elimination of cyclic-even §1: before the limit all operations are row operations and divisions by nonzero parameters. At the limit every full evaluation vanishes and each partial receiver obtains the projected d_h rows per label plus its two ordinary rows. The full row tests therefore force vanishing on the third-factor span of S_g, as well as on the target's own M_g labels. Both are genuine third factors, not extra independent formal variables. Genericity gives the quotient length max(0,l_g). No use is made of an invented independent row across different source groups.

### 1.2. Full-normalized unequal partial-rank lemma

Fix a source h, its partial target g, and any target third-quotient length l'>0. Provided all F_h are other groups (not h,g), the M_h partial tests have generic rank

    min(M_h*min(d_h+2,K_g), K_g*l').                   (rank)

Here the test concerns actual projected divided-difference rows after full normalization and two ordinary rows. We give the extension of cyclic-even §2 and G38 §1.2, accounting for the full marker budget f_h and unequal counts.

If d_h>=K_g-2, use the same quadratic perturbation for the partial component; assign K_g-2 unassigned predecessor directions in this target, together with the two constant ordinary directions. All target vector evaluations at each label are killed. Projected third vectors in general linear position give (rank). If d_h<K_g-2 and l'>=M_h, the same construction gives d_h+2 independent vectors at each label and independent projected third vectors. The case D_h=0 needs no markers: M_h=B source middle columns independent, choose distinct cyclic coordinate covectors for the two rows at each label as in G38.

For the remaining polynomial-bin case l'<M_h and d_h+2<K_g, there are d_h+2 active scalar bins, in exactly the balanced/cut/underfull-tail layout of cyclic-even §2 and G38 §1.2, with K_g columns of length l'. The available retained exponent budget before the f_h full-recipient markers is

    B-f_h=K_g+d_h+M_g-M_h >= K_g+d_h-1.

If d_h>=1, reserve two ordinary nonempty bins; in a nonbalanced cut use two complete bins. There are at least two complete bins, by the same inequality ceil(x/3)<=floor(x/2) as G38. Their widths are >=2 in a nonbalanced cut. The total occupied widths are <=K_g+d_h+1. Thus the initial block has size >=n_*+n_**-2>=max(n_*,n_**) in a cut layout; in a balanced layout it is >=n_*+n_**+d_h-1. Empty derivative bins have zero retained exponents, and their corresponding markers are UNUSED (they are not additional rank tests). Append each of the f_h full-recipient markers with exactly one retained predecessor, AFTER all active and unused partial markers. The full marker predecessors are then distinct and no partial marker accesses them in the quadratic moment identity. They use exactly f_h additional retained positions. The full columns on the ordinary kernel have the same pivot space and left kernel as in §1.1: at this specialization the left kernel is the span of all partial markers, including unused ones. For partial active markers the monic extraction formula and single-power perturbation reproduce the bin polynomials after the ordered row scales, as in EVEN_FOUR. Their rows only involve exponents earlier than their own marker, so appended positions do not affect the computation. The two ordinary polynomials use the initial block.

If d_h=0 but f_h>0, there are only two ordinary bins, with initial block B-f_h>=K_g-1. When l'<M_h use two balanced whole-column bins when the balanced condition holds, or two consecutive cut bins (last possibly shortened in the overfull case, leaving a tail in the underfull case). Use m'=ceil(K_g*l'/2) in the overfull case and m'=M_h in the underfull case. Each nonempty cut bin has width <=K_g-1: the first has length <=ceil(K_g*l'/2)<=(K_g-1)l', while the second starts after at least one entire column since m'>=l'. Balanced widths can be taken <=ceil(K_g/2)<=K_g-1. Thus both ordinary polynomials fit in the initial block without needing a derivative marker. K_g>=3 here, since K_g=2 is already clipped. This treats the previously problematic one-retained-exponent loss in the zero-partial-marker case.

All polynomial modules and endpoint propagation are exactly those of the pinned EVEN_FOUR and cyclic-even proofs, with the stated new bin exponent budget. In the overfull case the chosen bins kill all entries; in the underfull case the kernel is determined by the untested tail with the exact remaining coordinate support, giving rank M_h(d_h+2). This establishes (rank). The target quotient openness (including square pencils) permits the specialized coefficient choices; the full-recipient quotients are independently variable. None of these rank tests assumes equal counts.

### 1.3. Multiple partial donors, disjoint third chunks and one exact donor

For a fixed target g with l_g>0, fix its own and full-incoming third vectors in general position, quotient out their span, and split the remaining space into independent chunks U_h of dimensions lambda_h for h in T_g other than the chosen main, plus a complementary space of length l'_g.

For a chunk donor h specialize all its projected third vectors into U_h. Its normalized rows by (rank) kill the target map restricted to U_h. This is exactly the capacity K_g lambda_h<=M_h d(g,h), not an assertion that arbitrary fractional row capacities can be transferred. For lambda_h=0 nothing needs proving. The main donor's projected third vectors can be generic in the complementary quotient. The N_g free ordinary labels can also be generic there.

These tests hold jointly on a nonempty open of the target-test parameter family: the chunk and complementary third variables are separate. By the definition of Z_g none of the full-recipient quotient matrices used in the partial normalizations belongs to any of the N_g counted free ordinary groups. They may belong to another partial donor, to a full incoming group, or to a discarded ordinary group. A quotient specialization for a test can constrain another partial donor's own middle factors; this is harmless for NONEMPTY OPEN INTERSECTION, not a claim of their conditional independence. Specifically, the chunk donor tests and the exact donor rank test are each nonempty opens in the same unrestricted middle/first-factor parameter space (with the fixed chunk specialization of third factors): when proving one test, the other donor's quotient is free and independent of the source's own middle parameters; its chunk third variables are independent of its quotient. The full-recipient and target quotients may be common to several tests. Irreducibility gives simultaneous membership of the finitely many opens. Only the free ordinary-pair choices need conditional independence to lower a previously formed residual space; none of their pair parameters occurs in these partial-normalized tests. The discarded groups Z_g are not reused in the dimension bound. No claim of independent arbitrary projected rows is needed. Holding the chunk source third vectors in their selected subspaces is only a specialization to prove a nonzero target rank; it need not be the final generic configuration or simultaneously satisfy every other target test. After all target rank opens are proved, they intersect in the original unrestricted actual configuration family. In particular any loss of own-group third independence at a zero-length chunk is harmless: the target rank test uses only its own and full-incoming third span plus the legitimate selected rows, and the final open also requires every own group to have independent third vectors.

Once chunk vanishing is imposed, the main donor kills min(M_j d(g,j),K_g l'_g) by (rank). If it does not finish, the residual dimension is at most 2N_g. A generic ordinary pair removes two dimensions unless the current evaluation image is everywhere a line or the space is one-dimensional. This is the pencil argument of G38 §1.3, including the simple-spectrum square case. In the everywhere-line case all maps have a common one-dimensional image; then every surviving nonzero map is rank one. Generic ordinary rows at any ceil(K_g/2) of the main+ordinary labels span K_g*, and their third vectors projected to the complement are in general linear position. By the line gate any nonzero rank-one map would have to annihilate at least l'_g independent third vectors, which is impossible. Without a main, a pure ordinary pair rank bound K_g l'_g<=2N_g already implies N_g-l'_g>=floor((K_g-1)/2) when l'_g>0, by integer rounding; then the same argument works for the ordinary labels alone. A dimension-one residual is removed by one generic ordinary label. Thus the whole target vanishes.

Every target proof is a nonzero normalized minor on the same parameter space with fixed graph. Intersect, lift the epsilon-normalized tests and then the genuine first-order lambda degeneration by the zero-at-order-zero dependency criterion. This gives a literal tangent full rank over characteristic zero. The usual integer maximal-minor grid bridge gives H3. This completes G39A.

## 2. G39B: uniform cyclic full windows with heterogeneous counts

Take any circular binary word x_g (q ones), M_g=m+x_g. For integer 0<=w<=s-1 let every source send full to its next w groups. If w<s-1 it sends its only partial component to the next group. Then for each target the partial donor's full recipients are exactly the target's full incoming groups. The G39A excluded set is empty automatically and there is at most one partial donor. The explicit gate is

    d_h=D_h-sum_{j=1}^w (K_{h+j}-2) >=0 for all h.
    l_g=C-M_g-sum_{j=1}^w M_{g-j}.

For l_g>0 (necessarily w<s-1 if r>C), let h=g-w-1 and N=r-C+l_g-M_h. Require
    M_h min(d_h+2,K_g)+2N >= K_g l_g,
and when partial alone is insufficient, require r-C>=floor((K_g-1)/2). All indices are modulo s. This contains G38C at w=0, but permits arbitrarily many full recipients and heterogeneous group sizes. It is not claimed that every format has a feasible word/window.

### 2.1. Unbounded negative family outside the one-donor gate

For arbitrary even integers s>=6 let p=s-2 (even), w=s-3=p-1, T=(2p-1)(2s-2)-p^2-1, U=T+2s-2. For all n>=100s^2 set
    A=a=2s, B=b=p*n, C=c=(2p-1)B+T,
    m=(2p-1)n-1.

These are strict sorted dimensions: b>=a, c>L, and (a-1)(b-1)-c=4pn-(2s-1)-T>0. Here k=n+1 and delta=(p^2-1)n+U, L+C=2p^2 n+U. Since n>U/2 and s/(2p^2)<1,
    s/2-1 < s*delta/(L+C) < s/2,
so q=s/2 and the true critical rank is r=sm+s/2. Use alternating high/low counts x_g. The full cost gives d_h=(3w-1)/2 and the main donor for g has the same type x=x_g. Indeed the full-incoming high count is p/2-x, the partial donor is h=g-p. Thus
    K_g=n+1-x,
    l_g=T+p/2=3p^2+(5/2)p-3,
    M_h=m+x, N=m+1-x,
    d_h+2=3p/2<=K_g.
The un-clipped capacity surplus is exactly
    M_h (3p/2)+2N-K_g*l_g
      = n-3p/2 + x(3p/2-2) -(1-x)l_g >=0.
The last bound and line gate r-C=2(2p-1)n-s/2-T>=floor((k-1)/2) follow from n>=100s^2. Hence H3.

The deficiency E=ab-r=s*n+s/2 satisfies
    E-L=2n-3s/2+2>0,
    f(2)-E=(s-4)n+7s/2-6>0.
So the whole family is canonical negative t=1, q=s/2 nonzero, delta unbounded. It fails every one-donor G38C edge gate for this split: even if all the donor evaluations are killed, a target would need K_g(C-M_g-M_h)>=n*((2p-1)(p-2)n+T)>2r remaining ordinary rows. This is impossible with one donor. As s grows, the required number of full recipients w=s-3 also grows. No claim of disjointness from all other prior sufficient theorems.

## 3. G39C: one receiver with arbitrarily many partial sources (odd short axis)

For every integer s>=4, consider sorted
    (a,b,c)=(5,2s,3s+2).
Use A=b=2s, B=a=5. L=2s+3 and the exact critical rank r=6s-1 because the unrounded value is 6s-2+2/(s+1). Thus m=5,q=s-1; one low group owns 5, all s-1 high groups own 6. Let every high send its only partial perturbation to the unique low, no full edges, and leave the low with no outgoing perturbation. The low quotient K=5, length c-5=3(s-1); each high supplies d=3 at 6 labels. Give each high a separate length-3 chunk, since 5*3<=6*3. Their total length is exactly the low quotient. No main donor and no unused ordinary rank needed there. Each high target (K=4,l=3s-4) has no incoming transfers and r-6=6s-7 exterior ordinary labels; 4(3s-4)<=2(6s-7), so its target test is full by G39A. All full-normalization and excluded-ordinary gates are trivial. Hence H3 for all s>=4.

The strict format and c>L follow directly, E=4s+1 satisfies L<E<f(2)=4s+4. Thus canonical negative t=1 with unbounded delta=5(s-1). In this middle-axis split G38C fails any cycle: the low target can get only 18 donor rows plus 2(r-5-6)=12s-24 ordinary rows, total 12s-6<15s-15 for s>=4. A full window w>0 is impossible because the low group D=0 and all possible full costs >=2. The new multiple-partial-source (not merely multiple full source) architecture is essential to this proof.

A second family: s>=4 with s=4 mod 5, sorted (a,b,c)=(6,2s,(14s+19)/5) (at s=4 the dimensions are 6,8,15). Use A=b, B=6, L=2s+4. Here (B+1)L-(B-1)C=9, 1<=9s/(L+C)<2 for s>=4, so r=7s-1, m=6,q=s-1. The low K=6 has length C-6=(14s-11)/5<=3(s-1), covered by separate chunks of max length floor(7*3/6)=3 from the s-1 high donors. Each high target has K=5, length C-7, and 2(r-7)=5(C-7) exactly. The same star proof gives H3. This family is strict c>L, c<(6-1)(2s-1); E=5s+1 and f(2)=4s+6, so it is not asserted to belong uniformly to the first negative layer. For s>=9 with s=4 mod 5, E>2L iff s>7, and E<f(3)=6s+6, hence canonical negative t=2. At s=4 it is positive or another earlier region. No difference-set claim against other axis orientations.

## Scope
G39 is a graph sufficient condition using actual tangent rows, arbitrary many full receivers and arbitrary many partial donors per receiver with explicit excluded-ordinary and chunk/line accounting. Each source still sends to at most one partial target, and chunk rounding and excluded groups can lose dimension. Simultaneous partially filled overlapping chunks, odd/odd axes and all remaining negative/noncontainment cases are not solved. Finite replays are separate from the paper proof; no Lean, external review, official acceptance or exhaustive novelty audit.
