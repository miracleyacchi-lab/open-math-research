# Special d=1 §7.80 — literal deleted-pair complement, actual cofactors and one common monomial parameter
Status: exact mathematical reduction / source roadmap, **not yet a kernel-accepted theorem**. Ordinary all-variable-length §7.34/7.35 symbolic closure remains first priority. No FA residual membership/closure claim.

Original V24 §§7.77–7.81, especially §7.80, uses extra ordinary relations (55) to pay w new columns from a (w+2)-point special group centered at one point, with d_i=1 and sum w <= max(0,-X_f), f=i+1. The following literal matrix route avoids formalizing rational (57) quotient directly.

## 1. Real baseline complement surjects at source successor
Fix cyclic owner i with d_i=1, f=next(i), M_i=K_f+1, K_f=b-M_f. Fix actual disjoint special groups G, each on w_G+2 owner marks, distinct center o_G, w_G>=1, all other marks leaves. Let J be ALL directed off-diagonal ordered pair columns (center, leaf) and (leaf, center) inside these groups. All are actual div0 columns supported in f. Delete precisely these from the component-f baseline matrix, retaining all original base tangent columns supported in f and all other genuine predecessor div0 pairs. Suppose M_f<=b, fixedBound M_i+M_f<=c, ell_f=c-M_i-M_f and sum_G w_G<=N_f-K_f ell_f. Here N_f=r-M_i-M_f. All original owner-label injections and physical points remain unchanged.

Choose Y_f,Z_f independent and predecessor Z_i independent modulo Z_f, possible by fixedBound. Mod out own actual Y_f⊗C and B⊗Z_f. For predecessor Y_i choose P_fY_i with all K_f-subsets independent (actual lifted Vandermonde columns); each u has:
- at any nonspecial eval, all M_i pair columns remain (diagonal may also be genuine first-arm); rank K_f,
- at a special noncenter leaf eval, all except its center pair remain: M_i-1=K_f columns of full projected rank,
- at a special center eval, the w_G+1 leaf pairs were deleted: K_f-w_G remaining projected columns independent.
These use independent true Z_i fibers, with only deficiency exactly sum_G w_G. Allocate that many DISTINCT actual exterior labels. For each center allocate w_G labels with Z=z_center and projected Y directions completing that center's genuine remaining columns. This is possible because exterior labels are actual free Y,Z marks, not predecessor or f. There remain N_f-sum w>=K_f ell_f other actual exterior labels. Give them coordinate product lifts after quotient by Z_f,Z_i; they span the remaining quotient. Thus actual restricted baseline M_f has rank b*c. All special groups' deficits paid simultaneously, no fictitious separate components of one ordinary relation.

Fix ONE square full-rank column minor C_f of the remaining baseline columns (row size b*c). All columns are actual original base tangent / div0 columns with tag f. Its determinant is a nonzero polynomial in actual common Y,Z. Different f may choose their fixed minor using different witnesses; common opens later impose all determinants nonzero. No demand to make this special f-witness compatible with other receiver witnesses simultaneously.

## 2. Polynomial actual cancellation for every deleted directed pair
For each q in J, let m_q be its actual div0 baseline column in f. Form literal coefficients
   V_q = det(C_f) e_q - embed_Cf(adj(C_f) * m_q).
Here e_q is the coordinate of actual divided q column in baseline, and embed_Cf carries fixed minor index to original retained baseline columns, none in J. Embed component-f relation into entire actual baseline matrix M=baseTangent.fromCols div0. Ordinary/Div0 pieces give explicit B_q/W_q; M V_q=0 by C_f adj(C_f)=det I. No rank assumption is needed for cancellation identity, and entries polynomial in Y,Z. Crucially q-coordinate det(C_f), all other J-coordinates zero. This is exact physical column relation, not independently projected rows.

## 3. One uniform monomial parameter, special target isolation
Keep standard §7.34 ordinary group monomial slopes/velocities from local rate lemmas, with finite provisional rates alpha0,beta0 and each ordinary cofactor's A0,B0. For each special group choose distinct integer beta(u) in [0,p-1] at its actual p marks, alpha(u)=0, velocity v(u)=E_g at center and zero at every leaf (recipient g outside i,f). Globally let H>max beta(u) over all groups. Put alpha(u)=alpha0(u)+H at normal groups, beta=beta0 unchanged. Normal packet cofactor normalization A=A0+H,B=B0 (so denominator/leading comparison unchanged). Let G>max all actual A scales, positive. Group centers pairwise distinct.

Use genuine chart
   s_u(t)=center_group(u)+t^(G+beta(u)),
   v_u(t)=t^(G+alpha(u)) v(u).
For t→0 punctured, different group centers separate; within every group beta distinct, so actual denominators separate. Normalize normal cofactor columns by t^B/t^A as in existing FAV24; within same group all balances unchanged by adding H to numerator exponents and A, cross groups vanish by G>A, true support/owner coefficient unchanged as existing normal packet leads. Normal cofactor selected/complement support may include marks from special groups, but cross-group vanishing still holds since alpha>=0. No selected basis for normal cofactor uses an assumed special rank.

For each special deleted directed q=(j,u), normalize W_q from §2 by t^B with B=min(beta(j),beta(u)), A=0. Its own q term has limit ±E_g * det(C_f) because single nonzero center velocity exponent G and denominator leading exponent G+B. Every retained complementary divided pair q' is physically among owner i (source f's unique predecessor):
- within a special group it is retained, hence not center↔leaf; both velocities zero (or diagonal, div1 zero), numerator identically zero, even if formal exponent negative;
- within a normal group its numerator order at least G+H and denominator order G+min beta; H>max beta and B>=0 imply resulting power strictly positive, vanishes;
- across groups denominator tends to nonzero center difference, numerator order at least G; normalize t^B, hence vanishes.
B/base-tangent coefficients make exact cancellation in baseline M but have no div1 contribution. Thus every special pair gives a genuine limiting physical column only in its one designated recipient: ±det(C_f) e_g⊗y_j⊗z_u. No other component counted; no old W_i and extra relation double-count. Full 2(w_G+1) directed pair columns per special group obtained, replacing old W_i+extra family. One common t avoids multivariate limit order. Existing grid_of_cyclicLimit2039 handles arbitrary actual fixed B,W matrices, exact cancellation and per-column normalization. Build direct combined normal/special coefficient identity; zero-numerator special cases handled separately rather than false global order inequality.

## 4. Genuine same-owner receiver seats and common opens
Reserve entire special group if it sends to receiver. Its p actual labels have injective seats as ordinary groups. At leaf eval own ordinary row plus singleton center pivot; at center own ordinary row plus all distinct leaf pivots. Distinct original owner positions in that group only. Across disjoint groups and unused filler labels no support collision. With exact K seat capacity, reverse-owner proof applies unchanged; special rows are singleton actual Y rows, no kernel mask/selection swap. Ignore det factors in local receiver rank witnesses, then multiply by nonzero det(C_f) only after common specialization. Form common polynomial matrix for ordinary cofactor leads plus unscaled actual special singleton columns. Each per-receiver full rank follows from literal seat specialization. Contact.Generic intersection combines these receiver minors and all fixed M_f complement determinant opens. Then scale special columns by nonzero determinants, consume combined actual cancellation+limit. Do not impose M_f complement nonsingularity on each receiver's separate specialized Y,Z witness.

## 5. Remaining exact implementation obligations
1. Finish ordinary symbolic grid_of_symbolic_seats and finite seat existence.
2. Extend group partition type with normal groups and special groups w>=1,d_i=1; transfer index disjoint normal chosen Fin d per ordinary eval, special directed center↔leaf pair. Do not count old normal W columns for special groups.
3. Formal actual baseline complement witness (own/predecessor projected quotients, exterior marks). Existing PacketQuotient, baseline kernels and finite subset embeddings, fixed minor via polynomial generic rank.
4. Embedded adjugate B/W cancellation identity, use existing actual div0/div1 in grid_of_cyclicLimit2039; ordinary cofactor cancellation already verified.
5. Exact monomial leading lemma special q, zero numerator within retained special group, H and G separation; no individual format checks.
6. Extend row code compatibility to special singleton families; capacity true weights 1+sent (center w+2, leaf2), reserve p. Pure arithmetic sum w and original per-seat conditions exactly.
