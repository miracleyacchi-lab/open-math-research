# Moving central full mixed local rank: odd advance, odd shift, odd m, special quadruple relay

30 December 2026 JST. PAPER theorem, no Lean. Complements the preceding parity families with one special 3-under/1-complete quadruple and an upper one-row-slack pair construction. Scope explicit progression and perfect exterior only; not arbitrary central ratio or global all-rank.

Take m≥3 ODD, s=2u+1≥1 ODD, m1=m+s EVEN≥4, m2=m1+1 odd. t≥3 ODD, a=m+t+2. Choose odd positive L,

    Kc=m2 L (odd), Ku=m1 L (even),
    k=2m1 m2 L, p=mk+k/2+s,
    e=m1(Kc−1)=m2(Ku−1)+1, e0=k/2−s,
    h=Ku+s t (odd), H=Kc+Ku+s,
    qc=(Kc−1)/2, q_B=qc+Ku/2+u−1, c=q_B/4,
    d=(h−3)/2.

Require

    L≥s+1, 2s t≤L+s+2,
    H≤e+1≤k, q_B positive multiple of4,
    R=k−s(m1+t)>0, s t<k/2, k≥6s,
    C≥p,N=C−p≥3k,k divides N e0,
    T_upper=e+1−H + (H−h+1)/2 ≥ 2(q_B+1).

The last gate is the simple ample cyclic-load bound for the UPPER pair construction below (q_B+1 odd). All are sufficient. Then for EVERY q_ext≥0 true local mixed rank min(akC,p(a+k+C−2)+kq_ext) with p full own and q_ext actual simple AC radials times B.

## 1. Common schedule and perfect complete/underadvanced support counts

Initial E=t(k−1)+e. t odd and s t<k/2 imply underadvance count k/2+s t=m2 Ku+s t, complete2m m1 Kc+s(1−t), F=mt+(t−1)/2. Audited common nested A_(t−1)⊂A_t schedule actual (m≥2). Take 2m m1−1 complete PERFECT supports of Kc with qc probes (odd-K nearinteger theorem). Take (m2−1)/2 underadvanced PERFECT supports of 2Ku with 3Ku−1 probes (4-core two-owner remainder odd-q proof and sharpened no-baseline load bound, as in odd-advance even-shift even-m theorem; Ku even). Remaining H=Kc+Ku+s has h=Ku+s t underadvanced, rest complete.

Exact joint 4-core nested reduction as before: h under have free C offdiag and B residual e, complete B only e; true h−1 e3 probes + mixed e3+e4 on underadvanced solve C with rank k(h−1)+(k−h), leave h selected-only constant B rows. Need B rank at q_B pure e2 probes plus those rows. H=2q_B+4=4(2c+1), h=2d+3. Size gate 2s t≤L+s+2 ensures h≤(H+2)/2, hence d≤2c (number 2-under classes below leaves at least one suitable mixed target; d≥1 since Ku≥4 and s t≥3).

## 2. Special and ordinary quadruple base

Partition H owners into:
- ONE special class A of size4 with THREE underadvanced and ONE complete;
- d mixed classes size4 each TWO underadvanced+TWO complete;
- remaining pure complete quadruples.
Counts h=2d+3. Distinct g per quadruple, equal within, actual t distinct. q=q_B pure e2 probes (q divisible4), common U. Base selected+one virtual Cauchy node kills H−4=2q complementary variables; unselected assigned class uses two virtual nodes, same complement kill (ordinary true square Cauchy stacks, generic common U opens). At each selected under coord, extra constant mixed row imposes the true weighted sum over remaining under owners in its class, independent from pure complement rows. 

In mixed two-under classes this kills opposite under mate; demand M+2 per under owner, M+3 per complete. Pure class M+3 each. In special A, the 3 under-owner row variables across the 3 under-selected coordinates form a TRUE offdiag 3×3 matrix with column-sum u0_under^T V=0; plus one unrestricted complete-selected coordinate per under owner and M unselected assigned coords. Complete owner of A has its 3 under-selected coordinates plus M extras, unrestricted. Thus special nominal min activation demand M+2 (under subsystem has 3 selected coords and M+1 other coordinates, exactly the all-under triple model), complete nominal M+3.

## 3. Special finalization true surplus row and remaining two scalars

Within special class A, after M+1 nonfinal generic common a activations, the 3 under-owner row kernel has dim3, projection to its 3 under-selected coords injective; diagonal row constraints each dim2, true constant sum zero in that common kernel. Thus residual under dim3, as audited all-under triple proof with M replaced by M+1. Final one activation reduces kernel dim2: under rows each line, two sum constraints, leaving one under scalar (rank-two residual 3-owner matrix). That final activation contributes2 to under. Complete owner's row, with its own diagonal omitted and no constant condition involving it, has M+3 variables; after M+2 activations leaves one complete scalar, final activation rank1. Thus special final rank3, exactly ONE surplus relation with coefficients u0_under on its three under owners, zero complete, and remaining TWO scalar lines on disjoint owner supports (one line corresponds rank-two 3-owner matrix, one to complete owner row). This is actual class residual geometry, not arbitrary subspaces.

Mixed two-under classes after M+2 full activations leave one scalar for EACH of two complete owners, distinct owner coordinates. Their scalar coefficient row vectors in common 2D kernel are linearly independent generically (complete diagonal functionals pairwise independent on true generic common 2-plane; both row lines distinct). Pure classes fully killed after M+3 activations. Balance min demands tΓ=M+2 for special/mixed, M+3 pure by assigning unselected coordinates; all min≥2. Every nonfinal activation full4 independent, as prior actual U active column and coefficient-array rank opens.

## 4. Schedule special last-full row and kill one completed mixed scalar by true derivative

Let Ltot=Σ tΓ, Ffull=floor(Ltot/c), rem=Ltot mod c. Choose one target mixed class (d≥1), exclude it from the two following reserves. Reserve last FULL row for special A FINAL plus c−1 OTHER classes; reserve final partial rem OTHER classes choosing pure as many as possible, otherwise mixed, with neither A nor target. May overlap between the two reserves (min demand≥2). Enough classes: total 2c+1, after excluding A and target 2c−1≥c−1. Choose final partial maximizing pure choices; target is mixed so exclusion does not reduce pure. Remaining activation degrees sum c(Ffull−1), max≤min+1≤2min−1≤Ffull−1 since min≥2 and s_classes=2c+1. Explicit cyclic repeated-occurrence schedule gives earlier full rows with c distinct classes each. All earlier rows full rank (special not finalized, generic under nonfinal), designated target mixed already finished before special last-full row.

At special FINAL row, active U D columns independent. Choose row functional r contracting to u0_under on the 3 special under owners, zero on special complete and all other active owners. This vanishes on preceding residual (§3), lift by subtracting earlier actual rows to genuine left relation. Those earlier rows unperturbed. Choose one of the two complete-owner singleton lines in inactive target mixed class to kill; choose actual a' vector in target coordinate pool annihilating the OTHER singleton line and nonzero on desired one (their coefficient row lines independent, §3). Perturb this virtual row a_j→a_j+ε a'. On final baseline residual derivative of lifted relation acts only on desired target singleton scalar, coefficient r U_target_column times nonzero Loewner and chosen nonzero scalar. This is nonempty generic rank open as inactive U column freely selectable relative to active rank witness; intersects same original generic U/base/activation charts. At finite ε divide exact lifted relation by ε as genuine redundant row. Thus special last-full row restores missing fourth direction, rank q, killing one target complete-owner scalar. Other target scalar remains. Special retains BOTH of its own residual scalar lines, unaffected by derivative (target inactive external class), as baseline augmented-limit description.

## 5. Remaining bundles and partial row capacity

After special last-full row, completed mixed classes each have two singleton scalars except target has one. Special has two scalar lines (bundle). Some mixed classes may still reserve their last activation for final partial; let f_m of the rem active classes be mixed. Completed mixed count d−f_m including target. Thus before partial there are d−f_m full BUNDLES of two scalars (completed mixed except target, plus special), and one singleton target scalar. For every bundle activate both together to avoid unwanted mate scalar.

Final partial q capacity after rem actual class activations is q−4rem=4(c−rem). If f_m>0, by maximal pure choice f_m=rem−(2c−d), so full bundle scalar count 2(d−f_m)=4c−2rem≥4(c−rem): enough full bundles to fill every spare slot (spare even). If f_m=0 all bundles already available; fill spare by as many whole bundles as fit, and if fewer than capacity add remaining singleton and saturate; if full spare leave singleton for later. Newly completed mixed classes after partial add two-scalar bundles to pool. Batch remaining whole bundles up to q/2 per row, singleton if room in final, otherwise one last row. Every row full until saturation.

Actual coefficient vectors: active partial class 4 owner-line evals independent per class as previously; completed mixed bundles live in two distinct complete-owner lines, choose a_j over their coordinate pool nonzero on both; special bundle one 3-under scalar with rank-two matrix and one complete scalar, choose a over its pool giving nonzero vector in 3-owner support and nonzero complete scalar (two nonempty linear-open conditions). Target singleton one owner; coefficient choice independent across class pools. Each bundle occupies TWO output scalar directions, even though special uses 4 owner columns. For any chosen row with ≤q desired scalar directions, generic U rank is witnessed by assigning column vectors from disjoint active owners/classes to make their nonzero coefficient combinations independent coordinate output vectors, special under sum and complete use disjoint owner supports. Thus each such row rank condition a nonempty open in SAME U and actual a arrays, meeting prior genuine base/activation/derivative conditions. No independent arbitrary joint columns assumed.

Total residual after B base equals 4Σ tΓ+2d (special dimension 4(M+2), leaves two scalar lines but has one surplus; mixed 4 min+2). Full activation schedule nominal rows q each, source derivative recovers missing one and kills target line, leaving correct total scalar count. Remaining partial spare/batches give max rank; any prefix full q until saturation. True divided relation uses only earlier unperturbed rows, so nonzero augmented prefix minor survives finite ε and redundant rows yield original rank (as preceding mixed/all-under relay, hypothetical later rows only prove subset independence). Q-full open restored. Hence B exact rank min(He,q_B k+h). Arithmetic

    H e = (q_B+1)k+Ku−s m1,
    H e−q_B k−h=k−s(m1+t)=R>0.

Thus lower joint combined independent k(q_B+h) rows, residual R<k.

## 6. Actual upper at q'=q_B+1 via paired packet with one spare selected equation

Upper B pure count q'=q_B+1 odd; H=2q'+2. Pair all H owners, put all under into pairs except one under paired with one complete (h odd). Assigned same g per pair. Base selected pure q' rows +one same-g virtual Cauchy row kills complementary 2q' variables. Mixed constant extra at selected under coords in full under-pairs kills its same-pair mate; the SINGLE selected under coord of mixed under/complete pair has no support on complete mate, so extra row redundant; explicitly ignore this one scalar equation. Both selected residual scalars of that pair remain. All other complete pair selected residuals as usual. Thus per-pair residual owner demands equal MΓ for full under-pairs, MΓ+1 for all others (including exceptional mixed pair). #pairs=q'+1. Unselected pair complement same two Cauchy blocks. Use prior actual odd-q cyclic-load proof with contiguous-high range≤1, max aggregate baseline2, T_upper≥2q', giving full expected B rank min(He,q'k+h−1) from all nonredundant equations. By arithmetic

    He−q' k=Ku−s m1 ≤ Ku+s t−1=h−1,

so despite that one deliberately ignored extra row, full B saturation achieved. Actual C earlier solve as before; upper joint combined saturation at q_B+h+1. This is the key reason odd under count is possible. No assumption upper q_B+1 B pure alone enough.

## 7. True total all mixed q

Combine perfect complete/under supports §1 and joint lower/upper. Own lower

    Qown=(2m m1−1)qc+((m2−1)/2)(2Ku+q_U)+q_B+h

actual independent, upper +1 full, residual remainder R. Exterior central-only theorem a−m=t+2≥4,N≥3k,e0/k central; w=t+1 independent annihilator base and perfect N e0/k. All original physical rank opens meet, support disjoint from own. q_base=(k−1)F+N(t+1); total q_low=q_base+Qown+N e0/k, q_high=q_low+1 exact true adjacent, all q_ext by subset/add. Uniform middle splitting k|b gives expected r=(b/k)p unbounded denominator. Only explicit progression/gates and perfect exterior; no arbitrary parity/ratio/global full claim.
