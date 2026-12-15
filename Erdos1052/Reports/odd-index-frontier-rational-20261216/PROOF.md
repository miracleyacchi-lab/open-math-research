# Active-frontier rational peeling: width-sensitive and weighted two-source bounds
2026-12-16 JST. Continuation of odd-index-weighted-defects, with earlier joint-rational-peeling as dependency. New: active scale denominator (rather than product of all past atoms), geometric tail depending on leaves not atom count, r-step recurrence, one-color own-axis cancellation with only positive charge events in five color, and elementary joint weighted-defect growth of order log X rather than log X/log log X. Arbitrary forest sizes, all odd index factorizations in assigned stratum; no absolute X bound or H2 closure.

## 1. Setting and compression
Assigned odd-a single-five H2, e=4 mod8, isolated binary 3 and complete five base 313->157->79 deleted. Ordinary distinct primes p+1=2^h5^w prod(children), h>=1,w>=0, unique supply. Nonbase source Q=(b^E+1)/G, (b,E,G)=(2,a,3) or (5,e,626). With full smooth product A0, F=prod(1+1/p), A=G A0=(b^E+1)F, X global binary five-transfer, Y=floor(X log_2 5), X<=a,e. S_i=A/b^E=(1+b^-E)F; S_2=(3/4)2^-Y5^X, S_5=(313/160)2^Y5^-X, S_2 S_5=rho=939/640. Actual nonbase smooth budgets H_2=a-Y-2,W_2=X,H_5=Y-6,W_5=e-X-1.

For 256<=U<=E retain all labels p<=exp U in one source, or both sources if U<=min(a,e). Downward closed, all retained leaves are genuine. Previous omitted-tail proof: f_N=1/F_B and 0<S_i f_N-1<exp(-U/4); S_i<3. For joint forest f_N the product of both normalized reciprocals, 0<rho f_N-1<3 exp(-U/4)<exp(-U/5). No count bounds for omitted rows. Compress maximal modal unary (multiplier exactly 2) runs. Each critical node = leaf, branch, nonmodal unary, including one run of length k>=0 above it. Local base descendant smooth product D0; D1=2^k D0; multiplier m=2^h5^w. For k=0 use negative atom -1/D0; for k>=1 use -1/(D0/2) and +1/D1. Within node negative before positive. Total N<=2M, M critical nodes, as prior. Partial local normalized values in (0,1] by the induction in odd-index-weighted-defects. Each atom changes any ancestor or forest normalized product by at most its reciprocal scale.

## 2. Active frontier denominator and geometric tail
Every scale is a smooth integer. Within compressed node having two atoms, positive scale >=4 times negative. Across each child->parent compressed edge, parent's first scale >=2 times child's last scale: if parent unary critical, m>=4 (m!=2 even), so (m/2)D_child>=2D_child; if parent branching, m>=2 and at least one other child's smooth product>=2, hence same. When k=0 the first scale D0 is still larger. Thus sorting by nondecreasing scales gives STRUCTURAL descendant-first order without ties between comparable atoms.

At any state take active nodes as maximal nodes in descendant-first restored set (node restored when its negative atom has been enabled). They are incomparable. Every descendant of each is fully restored; each unstarted ancestor simply multiplies child normalized values. Therefore current forest normalized product f_j is a product of active local normalized values, each denominator dividing that node's LAST restored scale d. For negative-only state this uses child D1|D0/2 and negative denominator d=D0/2; completed state denominator divides D1. Define D_act=prod_(active nodes) d. Then den(f_j)|D_act, not just product of all past scales. The scales divide disjoint actual smooth subtree products, so D_act divides full smooth product (per color). At a negative event replace all active children by new active node; birth at a leaf has no child; at a positive event replace its own active scale. Active node count <= r, where r is retained true leaf count, since disjoint active subtrees each contains a genuine leaf.

Partition compressed tree into r disjoint ascending paths selecting one child at every nonleaf. On each path scales (one or two per node) increase by factor >=2 at every successive atom. Unprocessed atoms in a path form a suffix, first scale >=next global scale d_next. Sum of reciprocal scales over remaining path <=2/d_next. Consequently
    |f_N-f_j|<=2r/d_next (j<N).                              (1)
This replaces previous N/d_next. Applies directly to union of both forests. If empty then N=r=0. No bound on critical count is required.

## 3. General active-coordinate recurrence
Define for R>=1 and B>0:
    t_n^(R)(B)=0 for n<=0,
    t_n^(R)(B)=B+sum_(i=1..R) t_(n-i)^(R)(B) for n>=1.
Suppose nonnegative coordinates (at most R) start all zero, and each step adds/replaces one coordinate by a value <=B+sum of old coordinates, with arbitrary deletion of other coordinates, padding missing with zeros. If a new coordinate is born, there must be room (padded zero). On sorting decreasing, vector after j steps is coordinatewise dominated by (t_j,t_(j-1),...,t_(j-R+1)). Proof: given dominating old vector, insert its new recurrence upper bound >= old maximum, keep at most R-1 largest old entries. This dominates every valid step including a merge. Sum at j <=t_(j+1)-B. Works for arbitrary order, no bounded-width ASSUMPTION other than choosing actual width upper bound R.

General t_(j+1)<= B*2^j (use sum of ALL earlier terms). R=1: t_(j+1)=(j+1)B. R>=2: let lambda_R in (1,2) solve sum_(i=1..R) lambda_R^-i=1 (strict monotonicity). Then t_n<=B*(lambda_R^n-1)/(lambda_R-1): write t_n/B as sum of homogeneous recurrence values F_0=1,F_j=0 for j<0,F_j=sum F_(j-i) for j>=1; induction F_j<=lambda_R^j. In particular lambda_2=(1+sqrt(5))/2; tighter than 2^j for small leaf width.

## 4. Unconditional joint rational gap and weighted defects
For joint forest rho f_j-1 never vanishes because den(f_j) is 2,5-smooth but 640/939 reduced has primes 3,313. Thus
    |rho f_j-1|>=1/(640 D_act).
By (1), rho<2, |rho f_j-1|<=e^-U/5+4r/d_next. If U/5<=ln1280+ln D_act, stop. Otherwise first term is strictly less than half the lower bound; d_next<=5120 r D_act. At j=N stopping forced from final error. Define B=ln(5120 max(1,r)), R=max(1,r); active coordinates ln d. Each step prior to stop has new log scale <=B+sum old logs, removes active children or replaces existing scale. Recurrence Section 3 gives
    U <=5 t_(N+1)^(R)(B)<=5 B*2^N.                         (2)
Empty prefix handled by stop at j=0; for R=1 linear U<=5B(N+1). This is entirely elementary, no Matveev; fixed joint ratio and smooth denominators remove all zero exceptions. Compare earlier joint-rational-peeling U=X at fixed cutoff with past-scale sum and ln(N) prefactor; now arbitrary U, leaf-sensitive prefactor and recurrence.

Apply U=X>=256 and arbitrary separate integer moduli m_2,m_5>=2. For each retained color D_i=#rows c=2^(h-1)5^w !=1 mod m_i, B_i^neu=sum ln c on nontrivial congruence-neutral rows. Put T_i=D_i+floor(B_i^neu/ln(m_i+1)), T=T_2+T_5. By previous weighted-defects each color critical count <=2T_i and leaves <=T_i, hence N<=4T and r<=T. Thus
    X <= 5 ln(5120 max(1,T))*2^(4T),                        (3)
    T >= (1/4-o(1)) log_2 X.
This lower bound on combined weighted defects is stronger than adding individual Matveev estimates of order ln X/ln ln X. For fixed R it strengthens to T>=(1/(4 ln lambda_R)-o(1)) ln X for R>=2, and for R=1, X<=5 ln(5120)(4T+1). Here R is actual leaf bound for this cutoff and no assertion that R is uniformly bounded. If combined D=o(ln X) and ln(m_i+1)>=delta X for both moduli, (3) forces B_2^neu+B_5^neu >=(delta/(4 ln2)-o(1)) X ln X. The cross axes (binary w, five h-1) contribute at most X ln5+Y ln2<=2X ln5. Hence specifically OWN-axis neutral mass is Omega_delta(X ln X). This does not contradict own exponent budget.

Also for arbitrary composite m<=exp(min(a,e)) with ln m>=256, U=ln m, m_2=m_5=m, retained c< m. All nontrivial coefficients are defects, T=D_2+D_5 and (2)-(3) transfer-free:
    ln m <=5 ln(5120 max(1,T))*2^(4T).
No primality condition on modulus m, no exception set.

## 5. Individual source cancellation and own-axis-only events
For one color, D_act divides that color's total smooth A0. For binary S_2 f_j, its denominator divides 2^(Y+2+v2(D_act)): 5-adic denominators all cancel since v5(D_act)<=X. For five S_5 f_j, its denominator divides 5^(X+1+v5(D_act)): 2-adic denominators all cancel since v2(D_act)<=Y-6 and 313/160=313/(2^5*5). Put s=Y+2 for b=2 or X+1 for b=5. Identity protection A f_j integer divisible G coprime b (as prior) gives S_i f_j!=1. Hence
    |S_i f_j-1| >= exp(-s ln b - sum_active v_b(d) ln b).
By (1), S_i<3, upper gap <=e^-U/4+6r/d_next. Stop if U/4<=s ln b+sum_active v_b(d)ln b+ln2. Before stop:
    ln d_next <= B+sum_active v_b(d)ln b,
    B=s ln b+ln(12 max(1,r)).                               (4)
At final stop forced. Notice dependence only on own-axis mass; other-axis mass has canceled exactly.

Own-axis active sum never decreases. Negative event adds w ln5 (b=5) or (h-eta)ln2 (b=2), eta=1 for a nonempty modal run above base else0; positive event adds 0 (b=5) or (k+1)ln2 (b=2). All increments nonnegative. Assign each positive increment to one genuine leaf in its node's descendant set. Virtual leaf weights sum to active own-axis mass and each component mass equals sum over assigned leaves in its subtree; unstarted leaves have no increments. Any new updated virtual weight <=new active component's own-axis mass<=ln d_next<=B+sum previous weights by (4). Zero-increment steps can therefore be SKIPPED in recurrence, even if they merge components: virtual weights not merged. For five color assign instead to any terminal positively charged vertex (one with no positively charged descendant) in the charged vertex's subtree; all charged ancestors have such a terminal. Every positive increment is assigned within its own subtree, so same proof. This gives width R_b=max(1, number of designated leaves for binary or terminal positively charged marks for five), irrespective of active merging. Q_b=#positive own-axis increment events: for five EXACTLY #rows w>0 in retained forest; for binary at most N (only events described above). Then
    U <=4 t_(Q_b+1)^(R_b)(B)<=4 B*2^Q_b.                   (5)
This counts ONLY positive-charge rows in the five prefix, not zero-charge branches, not modal runs or huge exterior. Other global full-source charged-width results (projected-carry) may be stronger polynomially for fixed width; (5) is a LOCAL cutoff result, allowing arbitrarily many omitted charges and height.

In particular take U=e on five with e>=256; r<=Y-6; B<=(X+1)ln5+ln(12 max(1,Y-6)). Then retained charge count K=Q_5 necessarily satisfies e<=4 B 2^K. More generally for any 256<=U<=e, K>=log_2(U/(4B)) (or 0 if negative). For U=X^alpha (alpha>1, <=e), K>=(alpha-1-o(1)) log_2 X. For U=exp(delta X)<=e, K>=(delta/ln2-o(1))X. This counts actual charges already below exp(U) and not all off-cut forest. The old full-source polynomial marked-width cap is retained; no dominance claimed over it. Binary with arbitrary U<=a likewise obtains own-axis-event bound. These are not absolute bounds.

## 6. Local jump surcharge, arbitrary branching
Before individual stopping, (4) supplies explicit local inequalities. For a new compressed base node with h,w, completed child smooth products 2^H_child5^W_child (H_c,W_c summed), eta=1 if modal ancestors nonempty else0. Let H_out,W_out be sums of valuations of OTHER active scales, excluding its children. In five, d_next=2^(h+H_c-eta)5^(w+W_c); cancel W_c from (4):
    w ln5 + (h+H_c-eta)ln2 <= (X+1+W_out)ln5+ln(12 max(1,r)).
Binary:
    (h-eta)ln2+(w+W_c)ln5 <= (Y+2+H_out)ln2+ln(12 max(1,r)).
For a modal closing length k>=1, cancel prior active own exponent similarly: five H_top ln2<=(X+1+W_out)ln5+ln(12 max(1,r)); binary (k+1)ln2+W_top ln5<=(Y+2+H_out)ln2+ln(12 max(1,r)). These bounds are only asserted BEFORE the rational-gap stop. In particular a single growing component with bounded outside mass and fixed X has bounded own-axis incremental costs, not a global bound on its length. No hypothesis on omitted shapes. Joint version before stop with no outside active component: d_next/d_old<=5120r for a unary advance or modal closing (old scale is removed). This is a local uniform bound independent of X.

## 7. References and scope
- Previous weighted defects & two-atom identity https://github.com/miracleyacchi-lab/open-math-research/tree/78c3afe7febb84883746cf3a0265c1044fcf1287/Erdos1052/Reports/odd-index-weighted-defects-20261216
- Prior elementary combined rational peeling https://github.com/miracleyacchi-lab/open-math-research/tree/f4573c9605611c76ee4572fb25a946d40e4b435f/Erdos1052/Reports/joint-rational-peeling-20261215
- Prior omitted-forest tail https://github.com/miracleyacchi-lab/open-math-research/tree/33bb3cea34d4c89f8cac13ff88c05572f40bffbe/Erdos1052/Reports/odd-index-defect-growth-20261216
- Prior marked-width carry bounds local projected_carry/PROOF.md and parent_class/PROOF.md. These remain valid and not superseded.
- Assigned H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
All new inequalities are elementary from exact identities and prior tail lemma. No use of Matveev in this report. No unrestricted absolute X bound, no exclusion of arbitrarily many defects or charges, no Lean/official submission; finite controls are arithmetic regressions only.
