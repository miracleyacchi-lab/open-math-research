# General-a low→high obstruction as genuine divided differences, no reserved-Q support

30 December 2026 JST. Exact proposed derivative formula on actual diagonal-free residuals, extends reserved-Q high transfer to arbitrary physical Q values and yields genuine common rational-pole matrix family. No maximum rank theorem from this note.

Use the actual primal polynomial conormal source and physical reduced left pencil basis of the mixed-degree construction. Left groups: low j size n, high H size n+1; low coefficient vector polynomial G_j of degree≤d+1, d=a-n-2, with top vector g_j. Right actual kernel of degree≤d+1 interpolation is U0 (dim K), degree≤d injective, lower interpolation quotient Z0 as previous. Write w_l(G_j)=b_lᵀg_j (top of actual E_l map), with w_l zero at source's own labels when literal own diagonals vanish. Physical t_l distinct. Left X perturb only genuine free-row low→high pairs for now; one source may enter several high groups, linear superposition in first derivative. For pair (H,j), source product P_j(z) degree n, target P_H degree n+1, true low basis derivative on target rows
    U'_j(i,z)=[c(z)-x_i P_j(z)]/(z-t_i)
where c degree≤n interpolates x_i P_j(t_i) on all target labels incl free with x_f=0. Define arbitrary N_Hj(z)=c_n P_j-c, deg≤n-1, c_n leading coefficient, as earlier. Baseline low leading column indicator on I_j; derivative at target i is c_n-x_i=N_Hj(t_i)/P_j(t_i). High basis U_H unchanged. Use actual grouped generators and rational basis chart, so these derivatives genuine.

We calculate the derivative of the high interpolation obstruction in primal coordinates. It is valid on a family of actual homogeneous diagonal-free vectors (or a baseline residual whose lift maintains top diag to first order), because at a high target physical label the repeated-node formula uses this constraint. At baseline source own diagonal vanishing assumed. No source-lift terms added as independent vectors.

## 1. Exact left inhomogeneous polynomial correction

Given genuine homogeneous S0 with top A=G_top B and literal diag zero, if the residue moment obstruction vanishes then a degree-bounded polynomial S1 solving the two inhomogeneous pencil equations exists (our exact moment criterion's finite pole cancellation plus degree bound). Its G1 must satisfy
    Xᵀ(zI-D)G1=Xᵀ Qd G_top,
and actual divisibility of S1=(G1 B+C⊙A)(zI-D)^{-1}. This is the primal derivation from the prior exact module, no diagonal assumption on S1 needed for the necessary high conditions.

Let u_k be the actual left kernel coordinate of e_k in U(t_k), where U entire reduced basis. An exact polynomial particular for the left G1 equation is
    P_X(z)=(zI-D)^{-1} Qd G_top
             - Σ_k Q_k U(z) u_k G_top,k /(z-t_k).
The finite poles cancel at each t_k since U(t_k)u_k=e_k. The degree is at most μ_max-1≤a-3 in the mixed scope (μ_max=n≤a-2). First term supplies the left RHS; sum is left homogeneous. Thus G1=P_X+U H1(z), with H1 components degrees≤a-2-μ_i. At high group H that degree is d, so its rows in physical l-values lie in im E_lower.

At any physical evaluation label l, after multiplying by b_l the affine correction P_X(t_l)+diag(C_{:,l})G_top equals
    Q_l r_l - Σ_{k≠l} [Q_k/(t_l-t_k)] U(t_l) u_k (G_top,k b_l),
    (r_l)_i=(G_top,i b_l)/(t_l-t_i) for i≠l, and (r_l)_l=0.
Indeed offdiag Q_i/(t_l-t_i) from first term plus C_{il}=(Q_l-Q_i)/(t_l-t_i) gives Q_l/(t_l-t_i). The canceled k=l pole contributes -Q_l U'(t_l)u_l G_top,l b_l=0 because literal top diagonal zero; its row-l Cdiag part likewise vanishes. By Xᵀ G_top=0 and top diagonal, L_X(t_l)r_l=0, so r_l lies in actual U(t_l) basis; let a_l denote its coordinates. Therefore the true high interpolation necessary forcing row at H is
    O_{H,l}=Q_l (a_l)_H - Σ_{k≠l} Q_k (u_k)_H (G_top,k b_l)/(t_l-t_k).
If a degree-bounded S1 exists, then Z0 of each H-row vector O_H must vanish. No assumption of independent rank of these rows. At baseline grouped X high projections zero for all low-source tuples. Consequently lifting a diagonal-free residual source along X does not add a high first derivative from its coefficient variation (baseline map zero on the corresponding low module).

## 2. Differentiate for a single source→high pair at outside labels

For source low polynomial G_j, let g=g_j top and w_l=b_lᵀg. Its contribution to G_top is (U_j^mathrm{lead}otimes g), leading indicator on I_j plus high target derivative (c_n−x_i) on i∈I_H. For l outside both I_j,I_H, the high coordinate derivative of the normalized r_l is exactly
    [N_Hj(t_l)/(P_j(t_l)P_H(t_l))] w_l.
This follows by comparing diag(1/(t_l−t_i)) of the leading column with U_j(t_l)/P_j(t_l), using U'_j formula: difference in target entries (c_n−c(t_l)/P_j(t_l))/(t_l−t_i), proportional to U_H(t_l). For k∈I_j, the derivative of (u_k)_H is
    -c(t_k)/(P_H(t_k) P_j'(t_k))
      = N_Hj(t_k)/(P_H(t_k)P_j'(t_k)).
Indeed at z=t_k the moving U_j contributes its high component c(t_k)/(t_k−t_i), to cancel in the basis expansion of the literal e_k/P_j'(t_k). For k∈I_H, baseline (u_k)_H=1/P_H'(t_k), and leading U_j derivative there is c_n−x_k=N_Hj(t_k)/P_j(t_k). Other k give no first-order term for this pair. Thus with P=P_j P_H (degree 2n+1) the actual derivative outside both groups is exactly
    w_l [ Q_l N(t_l)/P(t_l) − Σ_{k∈I_j∪I_H} Q_k N(t_k)/(P'(t_k)(t_l-t_k)) ],
    N=N_Hj.
This is precisely the divided difference Qpoly·N on the node multiset I_j∪I_H plus t_l, order 2n+1, for any polynomial Qpoly taking the physical Q_l values. At outside nodes it's ordinary distinct-node divided difference (Lagrange remainder).

## 3. Source and target coincident labels, true aggregate correction

At l∈I_j, own E_l vanish on source residual (all polynomial coefficients), hence its w_l=0. This pair contributes zero to the first derivative; baseline high row zero even if coefficient lift varies. At l∈I_H the aggregate top diagonal constraint must be retained: for all source pairs into this high group,
    Σ_j (c_{n,j}-x_{j,l}) w_l(G_j)
      = Σ_j N_Hj(t_l)/P_j(t_l) w_l(G_j)=0
on the actual first-order diag-free residual. This follows from derivative of top diagonal at high label; baseline U_j leading zero there. It allows repeated-node formula below without assuming independent top constraints per pair.

For l a target high label, in r_l physical row l the value is by definition zero. The source left-coordinate of r_l is w_l/P_j(t_l) on that source (since its own low support unchanged); subtracting these moving source vectors at physical high row l gives high coordinate derivative
    - U'_j(l,t_l) w_l/[P_j(t_l) P_H'(t_l)]
    = [(N_Hj/P_j)'(t_l)/P_H'(t_l)] w_l.
Here U'_j(l,t_l)=c'(t_l)-x_l P_j'(t_l); substitute c=c_n P_j-N and x_l=c_n-N(t_l)/P_j(t_l). The high basis has only row l nonzero at t_l, value P_H'(t_l), so this projection exact. Other high groups disjoint and contribute no first-order to this pair. The second sum in O_H,l has the same contributions as outside labels but excludes k=l by definition. Thus actual coefficient for this source pair is
    w_l [Q_l (N/P_j)'(t_l)/P_H'(t_l)
         −Σ_{k∈I_j∪I_H,k≠l} Q_k N(t_k)/(P'(t_k)(t_l-t_k))].
Compare with the confluent divided difference Qpoly·N at the same multiset containing t_l twice. Its ordinary-node remainder formula has limit as evaluation z→t_l:
    (Qpoly·N)'(t_l)/P'(t_l)
      − Q_l N(t_l) P''(t_l)/(2P'(t_l)^2)
      − Σ_{k≠l} Q_k N(t_k)/(P'(t_k)(t_l-t_k)).
Since P''/(2P')=P_j'/P_j+P_H''/(2P_H') at t_l, the actual coefficient minus this confluent formula is exactly
    w_l · N(t_l)/P'(t_l) · [ -Qpoly'(t_l) + Q_l P_H''(t_l)/(2P_H'(t_l)) ].
On summing all donor-pair contributions to high H this cancels by the true aggregate top diagonal condition above (P'(t_l)=P_j(t_l) P_H'(t_l), common latter and common bracket). Thus the confluent formula is valid on the actual diag-free leading residual for the summed high target. No choice of individual top-zero donors at target required. It also shows derivative interpolation of Qpoly at repeated nodes arbitrary but cancels in aggregate. Other source groups unrelated to H have no contribution to its first-order high coordinate (their perturbation only within their own chosen target).

The true necessary high interpolation obstruction to first order, projected by actual Z0, is therefore the coupled linear map
    for target H:  Z0 ( Σ_j [Qpoly N_Hj][I_j ∪ I_H ∪ {t_l}] · w_l(G_j) )_{l=1}^r.
At labels in own source J define divided differences with repetition if desired via a polynomial extension; they multiply zero w_l and have no effect. This formula is on the physical diag-free residual (or an appropriate first-order lift) and does not assert off-domain independent coefficients. All index sets physical and actual X coefficients determine N freely deg≤n-1 as earlier.

## 4. Genuine rational-pole specialization and useful structure

Take Q_i=1/(t_i-ζ), ζ not any physical node; for repeated divided differences use derivative of this rational function (legitimate because that derivative's arbitrary extension contribution cancelled above). Since N degree≤n-1, polynomial division gives N(t)/(t-ζ)=poly degree≤n-2 + N(ζ)/(t-ζ). The polynomial term has zero divided difference of order2n+1. The reciprocal divided difference equals (-1)^(2n+1)/∏(nodes-ζ); the first 2n+1 nodes contribute -P_j(ζ)P_H(ζ), so the two signs cancel. Thus the actual pole contribution of this Q to the high transfer is
    Σ_j [ N_Hj(ζ)/(P_j(ζ)P_H(ζ)) ] · Z0 diag(1/(t_l-ζ)) Wtop(G_j),
where Wtop maps G to the vector (b_lᵀG_top)_l of actual top coefficient evaluations. For a sum of poles (with arbitrary common scalar weights) sum these literal maps. This is an arbitrary-a nonintegral-degree generalization of the a3 rational coupling, with a single shared right projection and left scalar rational factors. For up to n distinct pole nodes the values of each N_Hj may be prescribed independently by polynomial interpolation, but actual diag residual conditions still constrain their allowed joint use. With more poles they are linked polynomials. Right M_ζ share same actual B and Z0, and top vector constrained by true Vpoly; no independent abstract factors.

No proof of joint max rank with arbitrary Q mixtures supplied here. This formula avoids artificial Q-support exclusion at the high obstruction algebra level, but does NOT automatically remove the previous allocation hypotheses (one must still prove a full transfer after literal diagonals and source/target constraints). No AOP closure, no finite scan.
