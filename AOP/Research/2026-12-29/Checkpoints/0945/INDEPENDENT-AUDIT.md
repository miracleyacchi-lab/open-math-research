# Independent audit PASS: true-defect comparison corollary

Immutable source /tmp/aop-marked-exact-defect-comparison-20270101.eaQEHf/PROOF.md, observed SHA cf409aaf88c69bf3b19dae03b2ca6936edcf3bee6d9803d207bd4ec33af8e1b0. Algebraic audit only, no recomputation/rank search. Uses independently proved high-scalar and free-slot exact rank formulas with their stated predicates. No new rank witness.

Let raw columns t(c+G)+cw+Σd_j a_j and ambient cP. When n=t+w<P, r=P−n, raw corank=(cr−tG−Σd_j a_j)_+ by direct subtraction. When n≥P, generic primary radial span fills and raw ambient also full. Definition actual defect=actual corank−raw corank matches raw expected rank minus actual rank.

High scalar, r≤G: for t≥c, actual residual0 and cr≤tr≤tG gives raw0. For t<c, X=r(c−t)−Σmin(d_j,r)a_j and L=t(G−r)+Σ(d_j−r)_+a_j≥0; raw signed corank precisely X−L by expansion. Actual E=X_+. Elementary difference X_+−(X−L)_+=min(X_+,L), all signs checked (X≤0,0<X≤L,X>L). Strict defect iff X>0 and L>0, equivalently actual nonfull and at least one strictly lost ordinary/other-aux effective width contribution. L zero iff (t=0 OR r=G) and every positive auxiliary direction has d_j≤r; parenthesization explicit. Especially r<G and t>0 any actual nonfill genuinely below raw. No statement outside gate.

Free-slot exact: t≤c, sum a_j≤c−t, actual E=t(r−G)_+ +(c−t)r−Σmin(d_j,r)a_j≥0 by p_j≤r and support counts. L=t(G−r)_+ +Σ(d_j−r)_+ a_j, identity E−(raw signed corank)=L via (r−G)_+−r+G=(G−r)_+. Defect E−(E−L)_+=min(E,L), same threshold. If r>G, integer r≥G+1≥d_j EACH j, so L=0. At r=G caps may be positive if d_j=G+1, correct. Overlap r≤G and slot condition makes X nonnegative and formulas coincide.

Ordinary high-scalar region t≥P−G,t<P: E=(P−t)(c−t)_+, so for t<c actual rank t(P+c−t). Strict defect given X>0,L>0 precisely P−G<t<min(P,c); threshold equality expected. P−G≥1 because product(1+x_j)≥1+sum x_j; integer edge c=P−G or +1 has no strict intermediate t. When c≥P−G, generic rank min(c,P) by full at threshold (including t=P radial fill) and flattening matrix rank≤t excludes earlier fullness. This is known ordinary regime overlap; source expressly not global classification outside gate, and no negative parameter values.

PASS all algebra, inequalities and scope. No source modification or rank replays.
