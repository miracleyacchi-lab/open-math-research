# Three actual factors: many-donor/many-receiver binary-slab Schur repair by shared special columns

2027-01-01. Mathematical candidate, independent audit required. This is a new finite actual rank criterion for arbitrary prescribed three-factor formats, not an assumption of arbitrary independent owner subspaces. It handles simultaneous many-to-many mixed repair and both true adjacent nonperfect ranks, with explicit all-rank families (§8). It does not assert all AOP, Lean formalization, novelty relative to all publications, or the frozen H3 project's Lean closure.

## 1. Exact type and finite gates

Consider an ordinary Segre format with vector dimensions (A,B,C), over C, and an actual number R of ordinary physical points. We split the C factor into binary blocks; within a packet take P donor blocks of population t each and Q receiver blocks of population t-1 each, P,Q≥1, t≥4. Thus the packet has width 2(P+Q), total T=P t+Q(t-1) literal owners, all other R-T labels physically outside the packet. Put

 L=A+B-2, H=AB-R, kappa=t L-2H>0, delta=2H-(t-1)L>0.
 tau=t mod 2, h=ceil(t/2), beta=1+tau=2h-(t-1).

Assume R≤AB, C≥2(P+Q), and R≥T. In the common quotient by the R actual core products, a binary donor has raw surplus kappa and a receiver raw room delta. Choose an integer g≥1 of special B columns with A≥t, B-g≥t, and beta g≤delta. For each donor D and special column r∈{1,…,g}, choose integer mode quota u_Dr with

 0≤u_Dr≤t-2, u_Dr≡tau (mod 2).
 alpha_D=Σ_r u_Dr≤kappa.
 Σ_{D:u_Dr>0}(u_Dr+1) ≤ A-h       for every r.                 (G1)

When tau=1 every donor is active in every special column. When tau=0 a zero quota means no active bin. Define b_Dr=(tau+u_Dr)/2, E_D=Σ_r b_Dr and F=g(A-h). Require

 R-T≥F+max_D E_D,   R-F≤A(B-g).                              (G2)

The first bound reserves literal exterior labels, not merely dimension. Both R-F-E_D and R-F are at least T and therefore positive; both are at most A(B-g). There is no restriction on arbitrary aspect beyond these displayed conditions.

Lower packet: alpha_D=kappa for each donor, and Σ_D u_Dr≤beta Q for every r. Upper packet: beta g=delta and Σ_D u_Dr≥beta Q for every r. Then the actual packet projected ordinary-arm span in its 2(P+Q)-dimensional C subspace times the common H-dimensional core quotient is respectively injective on the entire raw nonradial domain, or full. The corresponding raw/ambient relation follows also by summing the conditions: lower P kappa≤Q delta, upper Q delta≤P kappa. At equality either criterion proves both. This theorem is used at the literal R, not an ideal or rounded surrogate.

Proof §§2–6. Dependency only the independently accepted complete actual binary marked oracle CP0883, PROOF SHA 1e2cce34be76a0473a3f3c1537dd5f3e328c7527169106454a60dd15405c143a (/tmp/aop-cp0883/source/PROOF.md), central branch with own count s∈[2,min(A',B')], exterior split-axis radial fibers arbitrary, other auxiliary counts zero. Its actual rank is min(2A'B', 2n+s(A'+B'-2)) for n total own+radial labels. We use this only with s=t or t-1 and A'=A,B'=B-g. Actual radial and tangent decomposition and Schur proof below are explicit.

## 2. Actual common constrained parameter space; shared radial labels

Let U,V be the true A- and B-dimensional core factor spaces, with V=V_vert⊕span(z_1,…,z_g), all selected z_r independent and V_vert dimension B-g. Every packet owner will have its own actual V label in V_vert. In donor D take its t actual U-factor labels y_Di independent (for each donor separately; NOT all donors' U labels together). Also take the actual binary first-factor vectors x_Di unrestricted, requiring any two distinct vectors within one donor independent. Every receiver's own first factor unrestricted in its own binary block, with free U labels. Packet and other vertical V labels are independently variable actual vectors (nonzero), not generic substitute tangent subspaces.

For each active (D,r) choose a prescribed subset I_Dr of u_Dr+2 own donor indices (subsets can overlap between DIFFERENT r; no need private disjoint owners across columns), with a distinguished first index i0. Let L_Dr be span of the actual u_Dr+1 differences y_Di-y_Di0 over the other indices. For each r, let L_r be sum of these spaces over its active donors. On a nonempty Zariski open of the product of all actual donor U labels, the dimensions are u_Dr+1 and dim L_r=Σ_active(u_Dr+1). Indeed the first follows from independence within donor; for any one r the differences can be assigned as any independent vectors in U as a family by choosing each group's common base vector and extending the actual t owner vectors to independence, since the total count ≤A-h<A and each group length≤t≤A. Independence across donors of those DIFFERENCES is sufficient; donor bases themselves need not independent across donors. For all r intersect the individual opens. This permits arbitrary overlaps of one donor's chosen index subsets across r, since each separate r condition is nonempty on the same irreducible row-label product.

Choose an (A-h)-dimensional subspace K_r⊂U containing L_r, for each special column independently. Choose a basis of K_r; assign its literal pure products with z_r to A-h distinct *exterior* physical radial labels. Thus F=g(A-h) actual exterior labels fixed to these roles. These bases, donor core vectors, receiver core vectors and all remaining freely variable exterior labels form an irreducible parameter space: over the above irreducible open of donor U vectors, the choices of K_r are Grassmann bundles Gr(A-h-dim L_r,U/L_r); bases are frame bundles. Each locally trivial bundle has irreducible fibers and total space; product over the common base is irreducible. The other factor-vector and free pure-label variables are irreducible products. This description preserves the actual sharing of K_r and all physical labels across donor/receiver tests. In any single witness we may additionally require the actual bin common vector y_Di0 not in K_r for every active D,r. Each such nonempty open follows by taking all active difference directions independent in K_r, choosing these base vectors outside K_r (they may share a direction) and extending each group independently. Intersect with the preceding opens; no cross-column genericity imposed by fiat.

Let S be span of all actual R individual core pure labels. We will prove actual rank witnesses with dim S=R. At final constrained tuple S need not split by columns, but it always includes K_r⊗z_r. Thus for i∈I_Dr the projected pure core vectors y_Di⊗z_r have the same class modulo S, regardless of all remaining free labels. In the raw nonradial ordinary tangent domain, use the B-factor replacement z_r as a literal basis arm for every packet owner (its own V label is vertical). Other arms can be framed in the vertical directions and the U factor on local rational charts. For active (D,r), the genuine coefficient relation space

 K_Dr^mode={ (lambda_i)_{i∈I_Dr}: Σ_i lambda_i x_Di=0 }

has dimension u_Dr, because any two x_Di independent. Its coefficients on the physical z_r arms give raw donor kernel vectors modulo S, since their weighted sums are x-weight zero after the shared core projection. Different r have distinct actual B-arm coordinates, so these modes give an alpha_D-dimensional subspace of the raw donor kernel; this is independence as coefficient tuples regardless of a possible ultra-special projected arm loss. Each bin's coordinate functionals span its true coefficient-space dual, and any u_Dr selected indices give a basis since setting those coefficients zero leaves just two independent x vectors. All these identities hold on the common constrained parameter space, not merely on a particular rank test. We will use these RAW coefficient modes, not a hypothetical direct sum of independently generic projected U_i.

## 3. Each true donor saturation witness, without mutually incompatible specialization

Fix donor D. In addition to the common F exterior labels, use E_D more exterior labels (G2), with b_Dr placed in column r as a basis of additional row vectors, to enlarge K_r to K'_r of dimension A-h+b_Dr. This special additional placement is for the witness of D only; these E_D labels are among the unrestricted exterior labels on the common parameter space. The remaining R-F-E_D labels, including all packet owners, lie in U⊗V_vert. We require the donor projected image full in every special column after quotient by K'_r, and all its prescribed active bin vectors there have nonzero common class.

For each r separately this is a nonempty rank-open condition on the extended parameter space with K'_r containing K_r and the extra exterior basis vectors. A literal witness:
- Fix the donor's t rows as distinct coordinate vectors. If it is active, collapse I_Dr to ONE nonzero row quotient basis vector, and partition the other t-(u_Dr+2) rows into pairs, collapsing each pair to another independent quotient vector. If no active bin (tau=0), simply partition all t rows into pairs. The number of surviving quotient basis vectors is (t-u_Dr)/2=h-b_Dr.
- The kernel of this actual row quotient is K'_r, dim A-h+b_Dr. It contains this donor's own u_Dr+1 active differences if active. Choose the other active donors' differences inside K'_r independent of these and of one another. This is feasible by (G1), even if a large other donor: each can choose an independent difference family, add a base vector outside K'_r, and extend its t actual U labels independently. Their differences need not be independent of all of D's complete row labels, only of its specified differences. Choose K_r inside K'_r dim A-h containing the total L_r, and take literal bases/extensions. All active bin common vectors can be nonzero modulo K_r; for D'≠D freely choose its base outside K'_r (and hence K_r). For D the quotient images already nonzero.
- The donor's true ordinary row contributions at z_r are x_Di⊗(y_Di mod K'_r). Every collapsed group has at least two actual independent binary x labels, giving both binary directions at each of the (t-u_Dr)/2 independent row quotient coordinates. Thus this column is full, with exactly u_Dr raw z_r-arm relations. In particular its active bin relation has precisely the stated dimension and is the only loss in that column.

The one-column witness suffices for a nonempty open on the common multi-column extended space. More explicitly first prove it on the irreducible base requiring only this column's difference-space independence (and generic t-row independence). Adding all other columns' difference-space independence restricts the base to a dense open; its preimage under the surjective Grassmann/frame bundles remains dense open. It intersects the above nonempty rank-open. Other K and K' choices are freely available on those bundles. Intersect these finitely many nonempty opens, with the same x_Di and donor core labels in every test. No need to force this column's convenient fixed rows or other-donor coordinates in every column simultaneously. For this witness computation the K'_r choices can equivalently be flags, or freely chosen extra independent exterior row vectors modulo K_r; both define irreducible parameter spaces.

In the vertical part let R_D=R-F-E_D actual radial count. Their pure core labels are free on U×V_vert; the donor has t ordinary marks and R_D-t exterior split-axis radial aux. The underlying donor/other-packet row-label conditions are just the nonempty open described in §2; the Grassmann/flag choices over that base project surjectively to it. Therefore CP0883's actual vertical full-rank open pulls back nonempty (and intersects all special-column conditions), since A,B-g≥t and R_D≤A(B-g). In fact its raw quotient surplus is exactly

 t(L-g)-2(A(B-g)-R_D)
 = kappa + g(2h-t) - 2 E_D
 = kappa-alpha_D ≥0.

The R_D vertical radial labels can be independent since their count≤ambient and their core coordinates are free; this additional nonempty open also intersects. Thus S has rank R, being the direct sum of special radial spaces and vertical ones at this donor witness. The true donor projected raw space fills the core quotient in its binary block. Its raw kernel dimension is kappa; the persistent bin coefficient modes are actual independent members, exactly the full kernel if alpha_D=kappa. This yields a nonempty donor-fullness open in the original common parameter space (§2), since added extra labels were unrestricted there, and actual rank and independence are nonzero minors on charts. No assumption that those specially placed E_D labels remain fixed when testing another donor or a receiver.

## 4. Receiver witness: true simultaneous special-column quotients

Instead put ALL R-F free radial labels into the vertical core (including every packet owner), so S is direct by vertical and all K_r⊗z_r. Here R_Q=R-F≤A(B-g), and its vertical core labels remain free apart from the nonempty difference-space/radial opens. At every receiver j, CP0883 with own t-1 ordinary and R_Q-(t-1) split-axis exterior radial labels supplies actual raw independence vertically, because its exact vertical raw room is

 2(A(B-g)-R_Q) - (t-1)(L-g)
 = delta - g(2h-(t-1))
 = delta-beta g ≥0.

These individual actual rank opens lift to the SAME common product and can be intersected; all other packet and exterior core labels are freely variable in vertical coordinates. Require actual radial independence as well. Special radial bases choices are bundles over the same donor row parameters and do not restrict generic free vertical labels.

For each receiver j and special column r, the true special quotient row space U/K_r dimension h. Since every receiver own V label vertical, in this column its actual nonradial tangent contributes just the t-1 pure vectors x'_ji⊗(y'_ji mod K_r), one B-arm per ordinary owner. They are generically independent (actual pure vectors span every quotient product), leaving exact coker Q_jr of dimension beta=2h-(t-1), with beta∈{1,2}. For each actual bin common vector e_Dr=y_Di0 mod K_r nonzero, the genuine map E_j⊗e_Dr→Q_jr is onto. Proof: project the t-1 actual pure vectors to (E_j⊗(U/K_r))/(E_j⊗e_Dr), dimension 2h-2. Pure products span the quotient, and t-1=2h-beta≥2h-2, so their generic images span it. Hence the indicated actual 2-dimensional subspace surjects to the beta-dimensional coker. All of these actual rank conditions are nonempty opens for the literal free receiver labels on the same donor/Grassmann choices; intersect for all bins, columns, receivers and vertical ranks. Neither the bin common vectors nor coker rows are independent invented variables.

Consequently each true receiver raw map is independent and its coker is the direct sum of its special column cokers and its vertical residual of dimension delta-beta g. This is a witness for the original constrained parameter space, not a generic assertion that every completed S is direct by columns.

## 5. Genuine many-to-many actual transfer; common owner controls

Tilt each actual donor split vector x_Di by epsilon times a sum of vectors y_Dij in the corresponding recipient binary blocks, independently chosen for each physical donor owner and recipient. The core pure labels, and hence S and the radial C-arm span, do not move. The derivative on a persistent mode in active (D,r) with true coefficients (lambda_i) has image in receiver j exactly

  [ Σ_{i∈I_Dr} lambda_i y_Dij ⊗ e_Dr ] in Q_jr.

Here e_Dr stands for its genuine common projected row vector at column r. The fixed coefficient functions lambda_i span the dual of K_Dr^mode. Because each E_j⊗e_Dr→Q_jr is onto (§4), varying the actual y_Dij realizes EVERY linear map from this bin's true coefficient space to Q_jr. In a single column distinct active donors have disjoint physical owner labels; for different receivers their y_Dij are literally different allowed target coordinate blocks of each physical owner. Thus for ONE fixed column r the available controls realize all of

 Hom( ⊕_D K_Dr^mode, ⊕_{j=1}^Q Q_jr ).

This full Hom statement is ONLY for one special column. For DIFFERENT columns a donor's bin may reuse the same physical owner indices, hence the controls there are tied. We do NOT assign them independently. For each column there is a nonempty polynomial maximal-rank open in the SAME full array of actual control coordinates y_Dij (by the preceding onto map). Finite intersection in that irreducible affine space realizes all column ranks simultaneously. At the receiver witness S is the direct sum by special and vertical factors, so every mode derivative lands in its corresponding column's true cokers and nowhere else. Thus the actual total mode transfer rank is exactly

 Σ_r min(Σ_D u_Dr, beta Q).

For lower this equals Σ_D alpha_D=P kappa, and the whole donor kernel is used, sinc alpha_D=kappa at saturation. For upper it equals beta g Q=delta Q, onto the whole receiver coker (vertical room zero). For intermediate capacities the formula is a legitimate partial rank gain on those modes; no automatic total closure.

The above nonzero minors in the actual moving raw-arm coefficient matrices, after quotient by the true receiver images, prove a nonempty transfer-rank open in the original common constrained space times the control array. Persistent mode bases are rational on full-spark x charts and live in true raw kernels for every completion (§2). Intersect this open with each independent donor-fullness open (§3), the receiver-raw-independent opens and S-rank open. This is permissible on ONE irreducible common space, regardless of differences between the convenient witnesses. On the intersection each donor has exactly its raw surplus as kernel dimension and each receiver exactly its raw deficit as coker dimension. In lower packet the specified modes exhaust actual donor kernels. In upper a specified subspace suffices for surjectivity. Actual rank statements persist on the common tuple; do not demand that its S still splits into special/vertical parts.

Finally actual Schur perturbation: at epsilon=0 the projected nonradial matrix of the packet is direct by its binary blocks. Choose a nonzero maximal-rank pivot and invert that analytic local block. The complementary Schur block at epsilon=0 is zero, with its first derivative precisely the induced raw-kernel→true-coker map computed above under regular charts. A rank-k derivative minor has lowest coefficient a nonzero multiple of epsilon^k. Therefore for some finite nonzero epsilon the original actual matrix gains at least k in rank. Compare with total raw/ambient upper: full-source injection gives raw independence for lower, full-coker surjection gives ambient fullness for upper. This proof does not assume arbitrary transfer matrices or post-hoc generic tying of the per-column coordinates. It also does not require checking any additional directional derivative of the radial S, since only the split-factor vectors move.

## 6. Actual global use with disjoint packets and exterior labels

For an even-dimensional actual split factor C, distribute all R ordinary marks among binary blocks. For the usual balanced roster put n=C/2, t-1=floor(R/n), n_D=R-n(t-1), n_Q=n-n_D. If n_D=0 or local signs already uniform, ordinary same-sign binary marked splitting works whenever corresponding owner counts are within core widths and ≥2. In genuine mixed case use P/Q packet groups of the actual donor/receiver blocks, with any leftover same-sign individual blocks. For a lower proof every leftover must be raw-independent (underfull or perfect), and for upper every leftover full (overfull or perfect), verified by CP0883. For each packet use §1 at THIS R; exterior labels are all points in other packets/blocks, irrespective of their role in another packet's separate witness. We never require a simultaneous specialization of exterior rows across different packets. Each packet certificate is a nonempty rank-open in its actual split-vector variables confined to its own C-subspace and all R unrestricted core label variables. These opens pull back to the same irreducible physical global space. Finite intersection gives rank for all packets at once; projected nonradial spans have disjoint actual split-factor supports, and the common C-arm radial space has rank CR. Thus lower raw independence or upper full actual rank at the stated critical. For BOTH adjacent true criticals separately, lower deletion of entire real points and upper adjoining points proves every ordinary secant rank; for a perfect rank one full-square proof suffices.

This method does NOT automatically handle a packet encompassing all ordinary labels (G2 requires exterior labels). It also does not make an arbitrary floor/ceiling population ratio packable: exact packet allocation is a separate finite integer guard. A failed guard is a proof-route residual, not a secant defect.

## 7. Simple no-search arithmetic allocator for the finite gate

When t even, beta=1, kappa even. At every packet choose g≤delta (upper g=delta), and round receiver capacity Q down to largest even Q_- for lower or up to smallest even Q_+ for upper. Let M denote the corresponding even number. If M≥2, kappa≥M, M≤t-2, M+2≤A-h, then:
- lower if P kappa≤g M: traverse the donor budgets kappa sequentially, fill g columns each to at most M, keeping all allocations even. A column meets at most two active donors since each full donor budget≥M, and only the first may begin partially. Stop when all donor budgets exhausted.
- upper if g M≤P kappa: same traversal, fill each column exactly M and stop (unused donor budget allowed).
Thus u_Dr even, at most M≤t-2, and total active difference dimension ≤M+2≤A-h. Receiver total capacity per col ≥M for lower, ≤M for upper. Require G2 with E_D≤kappa/2. If M=0 lower no claim except trivial no donors. The allocation uses no arithmetic survey and no tensor rank computation.

For odd t, beta=2 and every donor must be active at every column. Allocate baseline one mode per donor per column; remaining increments are even. Let lower incremental per-column cap M_-=2 floor((2Q-P)/2)≥0, and require g≤delta/2, kappa≥g, kappa≡g mod2, P(kappa-g)≤g M_-. Traverse remaining donor budgets in even increments as above (the two-active bound unnecessary since all donors have baseline). Require 1+M_-≤t-2 and 2P+M_-≤A-h. Upper take g=delta/2 integer (delta even because t-1 even), incremental per-column demand M_+=2 ceil(max(2Q-P,0)/2), and available even donor capacities 2 floor((kappa-g)/2) if kappa≥g. Require g M_+≤2P floor((kappa-g)/2), 1+M_+≤t-2, 2P+M_+≤A-h. Fill those demands in even increments atop baseline. Both prove (G1). For G2 use E_D=(g+alpha_D)/2≤(g+kappa)/2. These are sufficient, not necessary, arithmetic tests. Arbitrary t even or odd and any prescribed A,B,C are already covered by §1 when exact individual quota gates pass.

## 8. Actual nonperfect all-rank prescribed three-factor families

The following arithmetic is exact; no inference from neighboring shapes or finite tensor sampling. In the first family the minimum starts at 38 and C>2B, so it is not simply the previously stated a≥161 strict balanced lower or c<2b near threshold. Both families have true reduced population denominator greater than four. No claim the families were absent from all prior published results; the new independent actual lower AND upper proof uses no inherited paper ceiling or V24 result.

### A. Medium/far rectangular ray, three donors/eight receivers
For any integer j≥0, set

 A=38+110j, B=50+110j, C=134+264j,
 t=18+50j, h=9+25j, L=86+220j, S_total=L+C=220+484j,
 D=11t-8=190+550j=5A, n=C/2=11(6+12j)+1.

Since S_total=22B/5, 2AB/S_total=D/11=t-1+3/11 exactly. Therefore R*=ABC/S_total=(6+12j)D+(t-1)+3/11, a genuinely nonperfect rank. Lower R_-=(6+12j)D+t-1 and upper R_+=R_-+1. The balanced binary roster has 3(6+12j) donors,8(6+12j) receivers plus one extra receiver at lower, or one extra donor at upper. Partition into (6+12j) disjoint 3-donor/8-receiver packets; the extra lower receiver is underfull independent, extra upper donor overfull full via CP0883. The literal actual rooms and chosen number of special columns are:

 lower delta=g=24+60j, kappa=62+160j, 8delta-3kappa=6;
 upper delta=g=22+60j, kappa=64+160j, 8delta-3kappa=-16.

Indeed delta=L*3/11+2(R*-R); kappa=L-delta. Apply §7 even t, M=8, P=3,Q=8, T=D. For every j≥0, kappa≥8, 8≤t-2, 10≤A-h=(29+85j), A-t=20+60j. At lower B-g-t=8, upper 10. The exact remaining count/capacity polynomials (constant, linear, quadratic coefficients) are:

                                     lower                    upper
 R                                   (1157,5630,6600)         (1158,5630,6600)
 F=g(A-h)                            (696,3780,5100)          (638,3610,5100)
 R-T-F-kappa/2                       (240,1220,1500)          (298,1390,1500)
 A(B-g)-(R-F)                        (527,2910,4000)           (544,2960,4000)
 AB-R                                (743,4050,5500)          (742,4050,5500)

Each polynomial has nonnegative coefficients, positive constant; hence all count hypotheses strict, in particular exterior labels sufficient before any rank witness. The extra labels reserved for each donor can use any distinct exterior labels beyond the common F, per its own saturation witness. The column greedy allocator and actual simultaneous transfer give the respective true adjacent critical rank; all ordinary ranks follow §6.

### B. Near-balanced rectangular ray, three donors/twenty receivers
For any integer j≥0 set A=612+690j, B=630+690j, C=692+736j, t=400+450j, h=200+225j, D=23t-20=9180+10350j=15A. We have L=1240+1380j, S_total=L+C=46B/15, n=C/2=23(15+16j)+1, exact 2AB/S_total=t-1+3/23. Thus R*=(15+16j)D+t-1+3/23, true integer neighbors analogous above. The (15+16j) packets each have P=3,Q=20,T=D, one leftover receiver lower or donor upper. Lower delta=g=162+180j,kappa=1078+1200j, true packet room 20delta-3kappa=6. Upper delta=g=160+180j,kappa=1080+1200j, packet room=-40. Use M=20, kappa≥20, M≤t-2, 22≤A-h=412+465j, A-t=212+240j, B-g-t=68+60j lower,70+60j upper. Remaining exact polynomials:
                                     lower                    upper
 R                                   (138099,302580,165600)   (138100,302580,165600)
 F                                   (66744,149490,83700)     (65920,148560,83700)
 R-T-F-kappa/2                       (61636,142140,81900)     (62460,143070,81900)
 A(B-g)-(R-F)                        (215061,481950,270000)   (215460,482400,270000)
 AB-R                                (247461,554400,310500)   (247460,554400,310500)
All positive. Hence both literal adjacent criticals and all ordinary ranks by the same actual packet theorem. This is not merely a near-equal extrapolation or use of a high-order product theorem (only three true factors).

### Arithmetic validation and scope
The displayed coefficients are direct identities from the linear formulas; they can be checked by integer polynomial multiplication and no sampled extrapolation. The only used prior local rank oracle is CP0883 with exact physical counts, and ordinary Terracini's rank interpretation. No finite matrix seeds, new rank sweep, arbitrary common owner replacement, or H3 modifications. Previous one-to-one actual binned mixed pair source SHA d815c1de080aa125fb9ba04a4948503380c71647396f8f89fce74ae2196c5871 and its balanced consumer SHA 5ba11f10c326f3e0343c93d68752ffe83de1bf7d780f659f86008436f14b04a5 are immutable; the current argument replaces the pair-specific specialization by shared difference-space Grassmann bundles and simultaneous per-column Hom. The odd-t extension is an exact finite conditional gate; no explicit odd-t global family claimed here. Independent mathematical review of shared K/K' flags, physical mode bases, the one-column common control argument, exact vertical counts and complete consumer requested.
