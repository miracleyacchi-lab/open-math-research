# Symbolic matrix StrongQFrame for arbitrary q≥3 and all A,B≥q+1

2027-01-01 JST. Separate immutable source, extracted without modification of the mathematical §1 from UNIFORM-Q-FRAME-PACKET.md SHA fcb52631647cfa96afe93b8841466b42e46a62831f84a43abd44272ef0a2270d. Consumes actual symbolic one-step enlargement ADDENDUM-Q3-RESTORATION.md SHA2c311d6d88bcdf8b6327866623e58321bfe51c44ec79a7999272b529468769da. New proof requires independent audit; no Lean/full AOP claim.

## 1. All-q actual symbolic base (q+1,q+1) and matrix StrongQFrame

Let q>=3 any integer. In an actual matrix core dims A,B set P=AB,G=A+B−2,H=G+q,n=P−H. StrongQFrame means n independent real pure labels, Q=ann S dimH; each actual normal q-plane N_i=ann(S+T_i), each floor(H/q) groups direct and ceil(H/q) groups span Q. 
At A=B=q+1, H=3q,n=q²−q+1. Use coordinate bases e_a,f_b, choose 3 literal selected pure labels e_1⊗f_1,e_2⊗f_2,e_3⊗f_3. To prove their three normal spaces direct, consider any actual relation Σ_(i=1..3)F_i=0, F_i∈N_i. At each matrix cell (a,b), write coefficient vector v_ab=(F_1(a,b),F_2(a,b),F_3(a,b)) with sum0. Since F_i kills actual tangent at e_i⊗f_i, its ith coefficient zero in every cell with a=i or b=i. Also each F_i kills all radial labels, in particular the three selected diagonal cells. Thus:
- outside×outside (a,b>=4), coefficient in 2D sum-zero plane;
- exactly one selected index i: vector lies in true line L_i={v∈C³:sum0,v_i=0};
- both selected: v=0. If unequal a,b, two components forced zero by own tangent, remaining by sum; if same, selected radial kills all.
Lines L_i distinct, any two independent in sum-zero plane.

Include all (q−2)^2 literal pure labels e_a⊗f_b outside×outside; their radial vanishing kills v_ab fully. For every outside a>=4 matched b=a (same cardinality), include THREE actual pure labels
    (e_1+e_2)⊗f_b,
    e_a⊗(f_1+f_3),
    (e_3+e_a)⊗(f_b+f_2).
First imposes v_(1,b)+v_(2,b)=0, two distinct lines, so both zero. Second imposes v_(a,1)+v_(a,3)=0, likewise. Third imposes v_(3,b)+v_(3,2)+v_(a,b)+v_(a,2)=0. Crossed v_(3,2),v_(a,b) already zero by selected pair and outside radial, so remaining L_3,L_2 forces both zero. All cells now zero. Thus any relation among three genuine conormal spaces trivial, no false generic graph assumption.
Exact radial label count 3+(q−2)^2+3(q−2)=q²−q+1=n. They are linearly independent: each third mark has unique (3,b) support among this roster, eliminate; then each first mark has own selected row1/outside b support, each second mark own outside a/selected col1, independent. Then outside coordinate marks and selected diagonal independent. No disjointness assumption beyond described supports (third may spill into selected(3,2) and outside cells harmless). Therefore Q dimension H=3q. Each of 3 selected normals has dimension≥q since n radials and tangent dimension G+1 intersect at least their own radial. Direct sum already proved ⇒ all 3 exactly q and full Q. Nonselected owner dim q generic by pure-span projection modulo its own tangent (same actual proof as prior). Nonempty selected charts + all generic label rank opens intersect; label symmetry all triples. This is the symbolic base, for EVERY q, no numerical determinant.

Apply actual one-coordinate sole-pole StrongQFrame extension proved in ADDENDUM-Q3-RESTORATION §1: with H0 arbitrary, n0≥floor(H0/q)+1 and unchanged actual factor width≥3, enlarging other dimension by1 preserves both old quotient group directness/spanning, using ONLY old central graph planes. At base n0=q²−q+1>=floor(3q/q)+1=4 for q>=3. Under enlargement n0 increases fixed other width−1≥q, H0 increases one, guard persists. Interchange actual factors to enlarge each independently. Thus StrongQFrame at **all A,B>=q+1 for EVERY q>=3** (q2 min>=4 separate proven). This is a variable minimum/variable q symbolic theorem, not finitely enumerated widths. It is only subset sum rank; nondivisible Gale needs actual coupling below.

