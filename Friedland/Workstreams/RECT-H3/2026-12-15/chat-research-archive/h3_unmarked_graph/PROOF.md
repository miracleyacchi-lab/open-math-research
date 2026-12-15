# Rectangular H3: unmarked graph components via uniform rank incidence

2026-12-15 JST. Paper-level partial result, NOT unrestricted H3. Continues the exact directed-cross graph count and heterogeneous routing in h3_heterogeneous/PROOF.md and the two-target odd-bridge theorem in h3_odd_bridge/PROOF.md. Main gain: no upper bound by a or b on the TOTAL number of external graph labels (including simultaneous full transfer to many receiver quotients, and clean odd bridges), by replacing normalization of those labels with a stronger but explicit matrix-rank gate on each separate graph component. For a two-vertex bidirectional component the new gate is minimum nonzero rank >=d+2, rather than the coarse >=2d+2. All groups may use the same actual radial space; no assumption of independently generic quotient spaces. Explicit unbounded original perfect-budget family has U>b, including reduced occupancy denominator >a. No claim of all-history novelty, exhaustive archival audit, Lean verification or upstream submission.

## 1. Exact target and retained packet facts

Original strict H3: for 4<=a<=b<c<(a-1)(b-1), put L=a+b-2, n=ceil(abc/(L+c)), E=ab-n. Need n actual rank-one triples with full tangent span and integer coordinates in {0,...,2abc}. A full complex witness implies the bounded integer witness: an abc-square minor of the tangent map is a nonzero polynomial of degree <=2abc, and iterative univariate root bounds find a nonzero value on that grid.

For local mixing, retain R actual generic radial pairs (x_i,y_i), E=ab-R>=L; some labels need not have participating third factors. W = bilinear forms annihilating these R pairs. K_i is the subspace of W annihilating both the entire x_i-row and y_i-column. Then dim W=E, dim W/K_i=L. For s distinct owner labels S, dim D_S=dim intersection K_i=[E-sL+s(s-1)]_+ (s<=a). A packet of width d has a sender size s>=1, receivers t_j for 1<=j<d, and M=s+sum t_j own labels. Its d component forms H_0=F,H_1,...,H_(d-1) in W satisfy F in K_i on sender and H_j-lambda_ji F in K_i on receiver j; distinct weights within each receiver. Crossings may be component-labelled triples (i,k,j), imposing H_j(x_i,y_k)=0 on external labels. No loop or repeated triple.

Retained facts from h3_heterogeneous/PROOF.md, h3_one_axis_joint/PROOF.md:
* Normalize M own and U0 extra marked second vectors to distinct coordinates, M+U0<=b. Marked graph edges stay among the U0 extras and count N0. First-arm independence by pivot classes: before quotient each class <=a, after a marked own direction <=a-1. In a marked extra column k, the condition is owner size_j+indeg_j(k)<=a-1 for every component j. The linear dimension after all marked full/graph constraints and their d scalar radial tests per marked label is
    d(ab-M-U0)-ML+s(s-1)-N0.
  The sender covectors are parallel, giving exactly s(s-1) ordered cross loss. Receiver weights are distinct. For d>=3 use a>=s+2 max t_j and d<=a; d=2 instead s+t_1<=a; d=1 s<=a.
* On R generic retained radial labels, pure-packet nonzero solutions have FULL component rank d if E<=t_j L-t_j(t_j-1) for every receiver and R>=(d-1)(a+b-d) (for d=1 omit the radial/receiver conditions). The d=2 case only needs R>=L. This is the established lower-rank exclusion by projecting a minimal dependence onto its basis receivers and one additional receiver, counting Grassmannian parameter and column constraints; see retained proof. It is not deduced just from expected dimension. It applies with the M own labels marked, even if outside graph labels have not been marked.
* For generic R actual pairs, W's projective rank-r stratum dimension is <=r(a+b-r)-R-1. The fixed nonzero rank-r form has r(a+b-r)-1 parameters and each generic radial pair costs one. In particular, for integer 1<=r0<=a, if
    R >= (r0-1)(a+b-r0+1),                          (A)
  no nonzero form in W has rank below r0. This is a generic condition on true radial factor pairs, not a premise about a free linear W. Rank dimension is increasing on ranks <=a<=b. Also the retained common radial lemma gives codimension >=d for a freely variable pair annihilating a fixed d-component span satisfying the intrinsic rank-stratum bounds afforded by R>=(d-1)(a+b-d).

## 2. New fixed-tuple group-incidence theorem

Fix d linearly independent bilinear forms H_0,...,H_(d-1) on C^a times C^b (a<=b), every nonzero linear combination of which has matrix rank >=r0. Let a group of u freely varying pairs carry any component-labelled directed graph of N edges, with no loops or repeated labelled edges. For vertex k write g_k for total incoming edges including all component labels, Delta=max g_k, m_k=d+g_k and m=sum m_k=du+N. Impose all d radial tests at every label and all graph tests. A sufficient codimension bound on the joint zero locus in (C^a x C^b)^u is

    codim >= du+N,                                  (1)
    provided r0 >= gamma(d,G)
       = min(du+N, d+N+max(0,Delta-1)).              (2)

For an ordinary single unordered pair with both F-crossings, u=2,N=2,Delta=1, so gamma=d+2. For one directed crossing, gamma=d+1. For no edge one can simply use gamma=d. The coarse gate du+N is included in (2) for general component-labelled graphs.

Proof: fix all first vectors x=(x_1,...,x_u). In column k the imposed covectors on y_k are
    H_j(x_k,-) (all j), and H_j(x_i,-) for incoming triples (i,k,j).
Their number is m_k. Write h_k for their linear nullity, so the conditional y-dimension is ub-sum(m_k-h_k). All that is needed is a codimension >=sum h_k on the corresponding x stratum.

For h_k>0, consider the incidence of x and a projective nonzero relation coefficient in P^{m_k-1}. For fixed coefficient, the equation for the relation is a linear equation valued in (C^b)^*, of rank >=r0 on the u first vectors: at least one x_i has a nonzero combination of the independent H_j as coefficient matrix. This uses no loops or repeated triples. Therefore the incidence dimension is <=ua-r0+m_k-1. On the h_k-stratum the projective coefficient fiber has dimension h_k-1, so its x codimension is >=r0-m_k+h_k. In particular r0>=m implies this >=sum h_j, since h_j<=m_j for every j. If all h=0 the desired inequality is automatic. This proves the coarse bound.

Sharper bound: let k_i be the nullity of only the d diagonal covectors H_j(x_i,-). By the same incidence argument for one label, the locus k_i>0 has codimension >=r0-d+k_i. The k_i strata are independent products on the freely varying x_i. Also h_i<=k_i+g_i. If any k_i>0 and r0>=d+N, the codimension of this product stratum is at least sum k_i+N>=sum h_i. If all k_i=0 then h_i<=g_i, sum h_i<=N. If some h_i>0, use the preceding full relation bound at that i, giving codimension at least
    r0-d-g_i+h_i >= N
under r0>=d+N+Delta-1 and Delta>=1. If all h=0 there is nothing to charge. Combining with the conditional y dimension proves (1). For N=0 just use product diagonal strata and r0>=d; if Delta=0 the graph is empty. This proves (2). All dimension bounds concern fixed form tuples and freely varying ACTUAL factor pairs, no abstract independent linear cuts used. QED.

Note: a high-dimensional graph component may fail (2); use multiple vertex-disjoint groups and/or mark a finite collection as in Section 3. Edges whose endpoints lie in different unmarked groups are not counted by this theorem.

## 3. Hybrid marked/unmarked exact packet rank (unbounded external count)

Take the setup of Section 1. Split the external graph into one marked part with U0 labels and N0 edges, plus any number of vertex-disjoint unmarked components G_g of sizes u_g and edges N_g. No edges across these parts. Write U=U0+sum u_g, N=N0+sum N_g. Require M+U<=R (enough actual pair labels). Assume:
* All pure packet hypotheses from Section 1, M+U0<=b, and the old per-column pivot gate only on the MARKED graph.
* If there are unmarked groups, choose r0<=a such that r0>=d and r0>=gamma(d,G_g) for every g, and (A) holds. Otherwise use the old radial gate.

Then
    dim P = [dE-ML+s(s-1)-N]_+.                       (3)

In particular for any number of disjoint unordered bidirectional pair groups, with no marked graph labels, it is sufficient that M<=b, d+2<=a, and R>=(d+1)(a+b-d-1). There is NO condition M+U<=b nor any upper bound on group count besides available R labels. For wholly unmarked groups the pure size gates apply but not the previous per-column extra graph indegree gate.

Proof: use the retained marked column count after fixing actual M+U0 marked radial factors in a full-spark normalized open. The remaining group parameters are freely variable conditional on these factors. All R actual labels contribute radial tests. The lower bound (3) follows from initial dimension count followed by at most d radial equations per unmarked label and one per edge. For upper bound, use the retained pure-packet lower-rank exclusion, dropping external arms and graphs, hence only full component rank d must be counted. Restrict form tuples to component spans of minimum nonzero rank >=r0; ALL solutions over the final generic R-pair space lie there by (A), so this intrinsic condition is legitimate before varying remaining factors. For each unmarked component independently (conditioned on this form tuple), Section 2 costs at least d u_g+N_g. Each remaining ordinary radial pair costs d by the isolated-vertex version of the proof (or retained radial lemma). Count the projective incidence fiber over all freely varying factors and subtract their dimension. The upper bound is
    d(ab-M-U0)-ML+s(s-1)-N0-1
    -sum_g(d u_g+N_g)-d(R-M-U)
    =dE-ML+s(s-1)-N-1.
Together with linear lower bound this is exactly (3), with negative projective bound meaning empty. If no group is unmarked use the previous common radial lemma for remaining pairs instead. All actual labels can be in the common generic open, since every packet rank is witnessed by nonempty polynomial open conditions. QED.

The prior heterogeneous routing theorem now works with this local gate. Incoming stars from different donor groups give vertex-disjoint graph groups in a given target. A donor group can send different leading stars to different packet components exactly as before, but the graph in each target arising from that one donor group is treated as one group G_g. As long as each target's graph capacity beats its packet residual and each local hypothesis holds, appended rows at the epsilon=0 limit give zero conormal; a nonzero minor persists at some nonzero epsilon, where all appended rows are actual tangent consequences. No proof of the existence of such a routing for all H3 formats is asserted.

## 4. Odd bridges without normalizing all old external labels

Apply the clean two-target odd bridge of h3_odd_bridge/PROOF.md to packets with the hybrid graph setup (3) and one-dimensional residuals. For each packet impose its previous bridge size gates s+3<=a, t_j+2<=a, and M+U0+3<=b, M+U+3<=R instead of M+U+3<=b. Apply the unmarked graph min-rank gate (A) on R-1, not R. Use the original receiver zero-kernel gate E<=t_jL-t_j(t_j-1) (no extra one-unit slack). Retain clean labels alpha,beta,i,k outside the specified old graphs and own sets exactly as in that theorem. The bridge still kills the two residual lines.

Proof: retain R-1 freely generic radial labels outside i, specialize x_i=x_alpha+delta v, y_i=y_beta+delta w as in the bridge proof. The normalized radial tests are F_P(v,y_beta+delta w)=0, F_Q(x_alpha+delta v,w)=0, and ordinary H_j(x_i,y_i)=0 for j>=1. At delta=0, add desired P-test F_P(x_k,y_beta)=0 or Q-test F_Q(x_alpha,y_k)=0. The lower-rank exclusion from the original bridge, including its Section 6 handling of receiver boundary, does not depend on coordinate-marking of any old graph label: graph constraints were dropped in that argument, treating the R-1 retained pairs as generic, and using actual normalized special equations to rule out F=0 and proportional receiver forms. Thus all nonzero limiting solutions have full component rank.

For P mark only its M owner and U0 graph second directions plus y_beta,y_k. For Q mark only its M owner and U0 graph second directions plus y_alpha,y_k,w (w is a free extra second direction, not a radial label). The retained bridge column count now gives the dimension after those marked tests including the extra normalized special equations and the desired test:
    d(ab-M-U0-2)-ML+s(s-1)-N0-(d+1).
The marked y_beta/y_alpha, y_k and w are distinct from all old graph labels by cleanliness. The prior bridge count gave d+1 additional conditions; the same pivot lists apply because the removed unmarked components have no rows in these marked columns. Since all component forms annihilate the R-1 actual retained pairs, their spans have the minimum rank r0 by (A) for R-1. Vary the old unmarked groups conditional on these form tuples by Section 2; each costs d u_g+N_g. The remaining R-1-M-U-2 ordinary radial pairs cost d. Hence generic projective dimension <=
    d(ab-M-U0-2)-ML+s(s-1)-N0-(d+1)
       -sum(d u_g+N_g)-d(R-1-M-U-2)-1
    =dE-ML+s(s-1)-N-2=-1.
Both desired tests separately kill their limiting systems on a generic common parameter open. The limiting residual lines before the desired tests are exactly one-dimensional by polynomial specialization and generic ordinary graph residual dimension one. The two bridge crossing rows tend to precisely these separate desired tests, so the combined normalized system is full at delta=0 and hence generic actual nonzero delta. As before actual third factor perturbation by epsilon^(s-1)(e_P+e_Q) at a donor last star realizes the two bridge rows, and all finite packet/bridge opens intersect on the common actual factor space. QED.

Thus the same paired odd routing criterion works on an arbitrary number of unmarked groups. Still needs clean donors, strengthened radial budget R-1, and the new per-component rank gate; not universal.

## 5. Perfect-budget family with more external graph labels than b

For every integer h=17+30v, v>=0, define
    a=(12h-9)/5, b=3h, L=(27h-19)/5,
    E=(8L-2)/3, n=ab-E, c=(h-2)L/2,
    K=(h-2)/3.
All integers: h≡2 mod15, h odd, L even and L≡1 mod3. Also 3ab=h(4L-1), E=2(4L-1)/3, so n=K(4L-1), c=K(3L/2), and cE=nL. In particular n is exactly abc/(L+c). Strict dimensions hold: a<=b; L>5h and h>=17 imply c>b; E>=2L implies c=abL/E-L<=ab/2-L<ab-L-1=(a-1)(b-1).

Use K identical packet units, each with L/2 packets of width d=3. Every packet has two receiver groups of size t=3. Precisely ONE target packet per unit has sender size 1, every other donor packet sender size 2. Hence M_target=7, M_donor=8 and respective demands
    D_target=3E-7L=L-2,
    D_donor=3E-8L+2=0.
Each donor size 2 sends its unique last star (two ordered crossings) to the target. All L/2-1 donors fill target demand exactly. Local graph at the target is a disjoint union of (L-2)/2 unordered pairs with both directions, containing U=L-2 external labels and N=L-2 crossings. In particular
    U=L-2=a+b-4>b,
so the previous ALL-external-second-direction coordinate normalization gate is strictly impossible. New Section 3 applies with U0=0, every group gamma=d+2=5, and r0=5. Indeed a>=39>=s+2*3 for all packets, E<=3L-6 (L>=16), M<=b, n>=4(a+b-4) as required by (A) for r0=5: explicitly n=(36h^2-99h+54)/5>=4h^2 for h>=17, while 4(a+b-4)<108h/5. All graph vertices fit available actual radial labels; even the whole unit uses 7+8(L/2-1)=4L-1 owners and there are exactly n of them globally. Width count gives c. All local hypotheses hold. Heterogeneous routing yields zero conormal on actual third factors. Thus every member of this unbounded family satisfies the original H3 without finite anchors.

Moreover gcd(L,3)=1, gcd(L,3E)=gcd(L,8L-2)=2, so gcd(L,E)=2 and reduced denominator of E/L=n/c is L/2=(27h-19)/10>a=(12h-9)/5. This example has both U>b and large reduced denominator; no novelty assertion against unrelated existing architectures. First member h=17: (a,b,c,n)=(39,51,660,1755), L=88,E=234, K=5. The target in each unit receives 86 conditions from 43 different donors, using 86 actual external labels >b=51. A full two-receiver quotient is used (Q(t)=3L-E=30, while one size-three receiver has only 6 ordered crossings). The proof is genuinely on full receiver quotients and graph crossings together.

## 6. Limits, sources and testing

Sources reopened: official original H3 https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3 ; S. Friedland https://arxiv.org/abs/0805.3777 ; Abo--Ottaviani--Peterson https://arxiv.org/abs/math/0607191 . Retained local prior proofs included in the archive. Finite-field testing checks actual free-factor systems, not a proof assumption. The large original family is proved symbolically without a dense full original Jacobian calculation.

Still NOT proved: M<=b (or M+U0+3<=b for bridge) for arbitrary packet owner layout, the minimum required rank gate for every format, receiver zero-kernel constraints outside current proof, and global existence of packet routing (including clean odd sources) for all arbitrary parameters. The group theorem trades a total marked-direction count for an intrinsic rank condition; it does not claim to eliminate both at once. Connected graph components of unlimited size do not follow from the theorem unless subdividable without losing required edges. No Lean, GitHub, or official submission, and no exhaustive archive or literature audit conducted this turn.

## 7. Executed verification

* verification.log: 30 actual graph profiles with M+U>b in every case (12 positive residuals, 18 zero residuals), including 8 cases failing the coarse r0>=du+N rank gate but satisfying the sharpened gate (2), mixed component-labelled directed triangles, and mixed marked/unmarked assemblies. Exact expected ranks all passed. 1000 arithmetic instances of Section 5 passed.
* bridge_verification.log: five independent first/second-vector seeds, three values of delta each (including zero), for two width-3 packets with seven disjoint unmarked pair groups per target, 14 external vertices and b=13; both normalized kernels and coupled actual crossing rows passed. R-1 meets the sharpened rank-5 gate but not the coarse rank-8 gate. 
* literal_verification.log: actual nonzero-epsilon third-factor owner matrices, without any appended limiting rows, achieved rank 792 on width-2 unit (M_target+U=20>b=10) and rank 3108 on width-3 unit (M_target+U=33>b=16). Both retain all actual R radial labels, some not participating in the mixed third-axis unit.
* literal_block_verification.log: independently repeat the same two literal tests by exact modular donor-block elimination, using the literal finite-epsilon connection entries, not the theoretical limit graph. Each donor private block has full dE rank; its left kernel produces exactly two tests on the target variables; the target augmented by these left-kernel tests has full rank. Ranks 792 and 3108 confirmed.
* All tests use GF(1009); no finite calculation is used to prove the symbolic theorem or family. A previous transient verifier variable-shadowing error (overwriting total N with group edge count) was fixed before the final passing runs. 
