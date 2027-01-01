# Arbitrary first-axis width h, genuine one-core middle-owner duplicate rows: matched coordinate classes and exact quota transfer

2027-01-01 JST. New arbitrary-h upper-middle marked theorem, not serial h=5,6,7. Extends one-core actual duplicate chart plus large-quotient balanced degeneration with a true matching of doubled owner classes. Purely symbolic, no finite tensor enumeration. Independent math requested. No arbitrarily large t>2M/both-core, general AOP or Lean assertion.

## 1. Exact local theorem and combinatorial sufficient condition

For vector format (h,M,N) with h>=5,M<N or M=N; t ordinary actual full tangent marks where M<t<=N and t<2M. Let d=t−M>0,s=2M−t>=1, and t=h n+r, 1<=r<h, n>=4h+10. Assume
 L=M+N−2=2h f, f=n+δ, δ∈{0,1,2}.
As usual u arbitrary nonnegative true first-axis pure-core radial auxiliary fibers, no other aux.
Use h coordinate classes: r HIGH with n+1 labels, l=h−r LOW with n labels. Suppose there is a matching P of disjoint pairs of coordinate classes such that:
- each matched pair belongs to SAME type (both high or both low);
- choose an entirely UNMATCHED coordinate class g0 for designated singleton0;
- for each matched pair of classes g,g', assign nonnegative integer d_{gg'}<=n_g=n_g' (common count); sum over pairs exactly d;
- when r,l>=2, a type containing any matched pair must have size>=4 (unmatched smaller types size2/3 allowed);
- when r=1, choose special LOW L1 entirely unmatched, all matched low classes among other l−1 LOW labels; if any such pair, that remaining type set size>=4. When l=1, choose special HIGH H1 entirely unmatched, all matched high classes among other r−1, similarly.
Matching may omit classes and all assigned d can be concentrated within one pair; these are sufficient explicit physical partner/allocation conditions. No extrapolation to absent matching or odd L/h in this proof.

Then exact generic marked affine rank min(hMN,t(h+M+N−2)+hu).
At h>=7, if d<=n and r,l both >=2, at least one type size>=4 can supply one matched class pair, leave another class unmatched, all conditions satisfied. If a singleton type, choose pair among its normal other-type labels (>=5 when h>=7) and leave swap label unmatched; works likewise. More generally d bounded by capacities of any stated matching, no requirement only one pair.

## 2. Actual duplicated ordinary core and first augmentation

Create d physical doubled M rows by pairing d_{gg'} distinct actual labels from each of matched classes g and g'. Thus two labels per doubled row have DIFFERENT coordinate classes, and every doubled label in a class g has a unique possible partner class π(g) from its matching. Remaining t−2d=s actual labels are singleton M rows (distinct coordinate y). Count M=s+d. All N ordinary z labels chosen distinct coordinate cols among N. Choose designated singleton row0 from unmatched class g0 (exists entire class singleton). First-axis x owner labels generic initially. 
Use literal CP0935 duplicate row perturbation in any h: for each double row with labels p,q let y_p=e_row, y_q=e_row+ηe_0. At η≠0 true conormal includes x_q^T H(e_0,z_p)=0 and x_p^T H(e_0,z_q)=0 by subtract own A-arm and other C-arm identities, append only these genuine consequences. Specialize augmented polynomial matrix η=0.
Ordinary independent conormal cells now:
- singleton head offdiag W_i∩W_j (dim h−2), own diagonal zero; row0 to any doubled owner column j has extra partner-owner annihilation, dimension h−3;
- double row L=ann(x_p,x_q) dim h−2, nonowner head col j adds x_j (dim h−3), own two cols zero;
- free cols singleton W_i dim h−1, doubled L dim h−2.
Exact raw dimension: coordinate rows of degree P=1/2, columns degree1 at t head (0 otherwise). Before derived rows total = hMN−t(M+N)−Σ_edge(h−P−1) = hMN−t(M+N+h−2)+2d, since Σ row P²=t+2d. Each of 2d derived scalar rows kills exactly one dimension in distinct row0×double-owner column cell, x0 and both double labels independent (h>=5 enough); hence augmented dimension D=hMN−t(M+N+h−2). Chart is exact independent cells, no earlier small-h rank gate assumed.

## 3. Second actual degeneration on first-axis owner labels, partner exclusions, base-count cancellation

Now **on this η=0 augmented chart**, vary actual first labels by hierarchical coordinate classes as in even large-quotient proof:
 x_{g,i}(ε)=e_g+ε^i e_{f_{g,i}}, i=1..n_g.
Targets f_{g,i} chosen by quotas below, always f≠g and additionally f≠π(g) for any matched class g. Those forbidden partner directions used to ensure true added cell constraints independent even on a doubled row.
Within the SAME class g, each two labels i<j occupy DISTINCT physical M rows (every doubled row contains different classes) and distinct N ordinary cols. For BOTH head cells (row of i,col of j) and transpose of owner labels, the chart already requires annihilation against actual x_i and x_j (row/column constraints), hence at ε≠0 implies extra equation by (x_i−x_j)/ε^i = e_{f_{g,i}}−ε^(j−i)e_{f_{g,j}}. Append these actual chart consequences for each same-class unordered pair, then specialize ε0. They are not asserted to be ordinary consequences at arbitrary η≠0; correct two-step transfer in §5. 
At ε0 a head cell with different row/col classes (and if double row, distinct partner class) excludes exactly those coordinate axes; when head col shares one row class g, appended direction f≠g,π(g) gives independent extra exclusion, not already omitted by other owner in double row. For singleton rows only g excluded initially, same augmentation valid. Owned cell zero. Row0 double-owner heads have classes g0,g,π(g) all distinct, because g0 unmatched and no doubled labels of that class; no duplicate-extra collision there. Thus even at augmented doubly-specialized chart the cells have exact raw dimensions of §2 and independent coordinate subspaces.

For coordinate k, write d_k=#labels of class k used in double rows (equals assigned count of its matched pair, or0). n_k class labels occupy n_k distinct M rows and n_k distinct ordinary N cols. Exclude these rows and cols, leaves (M−n_k)(N−n_k) scalar cells. Own edge cell zeros: n_k own labels excluded already by row and col; also d_k partner labels own cells excluded already because their row contains a class k label (though their own class column not k). No overlap between these two counted owner sets. Thus exactly t−n_k−d_k remaining own cells removed, giving base support (M−n_k)(N−n_k)−(t−n_k)+d_k.

Now first-augmentation row0 derived constraints cancel the +d_k:
- if k=g0 no double labels of class and row0 already excluded, d_k=0.
- if k≠g0, row0 not excluded; for each doubled row containing one label of class k, row0 against its class-k owner col already excluded k, while row0 against partner owner col did not exclude k but the added independent row0 partner constraint does. Exactly one scalar position removed for k per such doubled row (all distinct cols). No other such row0 exclusion for k.
Thus after first derived rows and before same-class augmentation scalar support
 F(n_k)=(M−n_k)(N−n_k)−(t−n_k)
 is EXACTLY independent-owner base formula; cancellation relies on each class k appearing once per paired double row and designated x0 class unmatched. No negative cancellation heuristic.

Each earlier local label i in class g controls both ordered cells for each later j. The chosen f≠g and ≠π(g) (if matched) is not excluded from either cell by partner. Neither cell could be own center, and neither is a row0 double-owner extra cell for a repeated class (row0 unmatched). Therefore these additional exclusions are precisely 2(n_g−i) scalar positions in target f, disjoint cells per unordered pair, no duplicate target loss. Same actual indivisible weight items w=n_g−i∈1..n_g−1 as prior even large-quotient theorem. Desired each coordinate support D/h; required received weight quota
 (F(n_k)−D/h)/2 = n_k(n_k−1)/2 + (t/h−n_k)L/2.
For LOW desired T_L+r f, T_L=n(n−1)/2; HIGH desired T_H−l f, T_H=n(n+1)/2. Exactly prior even quotas, now with extra within-type forbidden matching partner targets. Need exact allocation respecting both prohibitions.

## 4. Legal weight assignment with forbidden partner, genuine even parity

Available disjoint weight pairs summing f or f+δ as already proved in f99e977… §3: weights1..n−1 suffice for all, n>=4h+10 yields abundant pairs, choose up to h−1 disjoint. Redirect single δ (0..2) when needed. New point forbidden pairs: since matching connects only same-type classes, every cross-type transfer in prior quota proof automatically legal. Within type/permutation of remaining normal labels, need a derangement avoiding own class AND matching partner. On size K>=4 type set with any matching, each source forbids at most2 targets (self,partner); all target slots similarly forbidden by at most2 sources. Hall: singleton neighborhood at least K−2>=2; any 2 sources union≥K−2>=2; any ≥3 sources union all K (each target omitted by at most2 sources), so permutation avoiding self and partners exists. With no matching, ordinary derangement for size≥2 valid. This is constructive finite matching (no approximate).

If r,l>=2, choose such separate derangements within types. Each LOW sends all weights to its assigned LOW target. Each HIGH sends l disjoint pairs of total f (one to each LOW, cross-type), and remaining weights to its assigned legal HIGH target. Capacities exactly T_L+r f / T_H−l f. Partner prohibited in all within-type targets. No same-type extra reroute, all cross allowed.

If r=1, choose special unmatched LOW L1 as hypothesis, H source sends all T_H to L1, other LOWs derange with partner exclusions (normal size>=4 if any matching; no matching then size>=2 as h>=5). Choose one normal LOW source redirects its δ item to L1 if δ>0 (L1 unmatched, different source). L1 source sends l−2 ordinary f pairs to normal targets except the redirect donor's assigned target X, one f+δ pair to X; all these target classes legal since L1 unmatched. Retains T_H−l f to H. Same arithmetic as prior even proof, all matches exact and cross-type legal. 
If l=1: choose special unmatched HIGH H1; LOW L source redirects δ item to suitable normal HIGH target X if positive, remainder to H1. H1 source all T_H to LOW. Other HIGHs derange with partner exclusions; assigned source of X chooses f+δ pair to LOW, other f pair, retain rest to assigned legal HIGH targets. Exact quotas prior even proof. Redirect any chosen X not H1, cross-type; H1 unmatched ensures no forbidden issue. Thus exact allocation of INTACT weights with legal targets in all stated matching cases.

## 5. Balanced actual rank mixing and correct two-parameter transfer

At η=0, ε=0 fully augmented chart now independent coordinate scalar supports. Each component receives exactly the desired exclusions, support size D/h, integer because L divisible h. For each component choose D/h actual pure radial products whose scalar evaluation matrix invertible on that coordinate support; coordinate unit y/z pairs give one witness for any support. Each determinant a nonzero polynomial in SAME physical pure mark factors. Finite intersection nonempty ⇒ one true product list simultaneously invertible, all D/h marks actual rank h each. Any prefix through saturation or append for arbitrary u.

Transfer correctly in two stages:
- At η=0 (first augmentation), second extra difference rows for same-class labels are consequences for ε≠0. Nonzero combined augmented minor at ε0 persists some ε≠0; at that ε remove second augmentation (rows implied), preserving rank LOWER for first-augmented chart at η=0. Therefore there exists a corresponding nonzero minor in first-augmented system alone (linear span rank, no need retain same row selection).
- Fix such actual ε and physical aux products; now vary η. The first-augmented polynomial system nonzero rank minor at η0 persists at some η≠0, where its row0 two-per-double constraints actual consequences of original tangent conormal by §2. Thus true original marked span rank lower matches universal raw/ambient upper.
This is genuine physical parameter deformation with both steps justified, NOT assuming independent extra coordinate rows at arbitrary simultaneous perturbation. Nonempty rank-open in unrestricted labels then establishes exact generic marked rank. No extra algebraic assumptions added to target. 
Scope h>=5 even L/h (as f defined), large quotient, legal same-type matching capacities, one-core duplicates M<t<=N, t<2M, all first-axis u. No odd parity mixing under partner restrictions or arbitrary multiplicity>2 asserted here.

## 6. True ordinary q=h perfect prescribed middle gate and unbounded arbitrary h family

For sorted perfect ordinary A<=B<=C, ell=AB/(A+B+C−2)>=1 reduced denom h>=5, t=h ell odd or any coprime h, and A<t<=B,t<2A. If local theorem of §1 holds with M=A,N=B and matching capacity d=t−A, then actual marked child (h,A,B;t;R−t,0,0) full because t(A+B−2)+hR=hAB. Since h|C split original actual C factor into width h slabs each t points, outside chosen-axis fibers true A/B pure cores; common actual nonempty rank opens on full supported label product, direct sum genuine. Full ordinary R, all r via removal/appending and unrestricted rank-open. Thus arbitrary h genuine middle-owner sufficient gate, not t<=A assumption.

EXPLICIT family of arbitrary denominator and minimum beyond independent-owner previous theorem:
Choose h>=7 (e.g. all h>=17 ensures alternative q_A>4 below); choose positive v≡1 mod h large enough, e.g. v=1+k h with k>=3 (n=(v²−1)/h=2k+k²h>=4h+10,d=v<=n). Put
 t=v²=h n+1,
 A=t−v=v(v−1),
 B=t+v=v(v+1),
 C=(h−2)(t−1).
Then A<t<B, t<2A since v≥3, d=t−A=v,Q=B−t=v; L=A+B−2=2(t−1)=2hn, f=n, δ0,r1. n>=4h+10 and d=v<=n as above. Choose L1 special unmatched low; among remaining h−2 normal LOW classes select two matched classes and allocate all d doubled row pairs between these (same n labels enough), choose designated g0 another unmatched class (exists since h>=7). High singleton unmatched. Normal size h−2>=5 allows legal derangement as §4. Thus actual local middle rank proved. 
Sorted C>=B since h>=7 and v large, perfect S=h(t−1), AB=t(t−1), ell=t/h exactly denominator h (v≡1 mod h), C divisible h, R=tC/h integer. Therefore all ordinary ranks for this arbitrary h middle family. 
Other-axis prior low-q gates: p_A=R/A=v(h−2)(v+1)/h reduced denominator h/gcd(h,4) (since v≡1, numerator≡−4 modh), >4 for h>=17. p_B=R/B=v(h−2)(v−1)/h integer, but prior width2 all-axis q1 gate needs 2p_B<=A; here 2(h−2)>h for h>=7 gives strictly >A. Largest qC=h and t>A, earlier independent-owner arbitrary h gate t<=A unavailable. This is an explicit infinite range beyond previous tested sufficient gates, no assertion other external theorem absent. Generic arbitrary h and min unbounded, no finite shape computation.

## 7. Source locks and review scope

- CP0935 actual one-core duplicated row perturbation SHA5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7 and width4 coordinate chart companion SHA e965637893e0ab1d3e5437c0f4c28b865d265d0fbbaaedad2e9d49e1a188b5ef. Here actual h generalized chart and exact count derived, not old packing beyond domain.
- Prior arbitrary-h EVEN quota assignment SHA f99e977fdf27751d3c577e51806dac4168df184eb98718f21732b52daf2d3c67. Current proof adds genuine matching/partner restriction and two-step physical deformation. No use of later odd quota theorem (partner+mix extra restriction unresolved here).
All symbolic mathematical source, no new rank seed or scan. Independent math review requested especially d_k cancellation, forbidden partner true ranks, two-step deformation and all-rank endpoint. No general h middle all-counts, arbitrary AOP, H3 or Lean completeness claim.
