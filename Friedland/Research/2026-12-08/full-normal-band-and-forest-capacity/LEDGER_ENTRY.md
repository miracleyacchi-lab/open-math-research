<!-- full-normal-band-and-forest-capacity-20261208 -->
## 2026-12-08 — Full actual normal band, sharp fixed-factor image, and closed forest capacity

M (general paper proofs, separate final-hash mathematical reviews), C (root-replayed exact actual raw and integer controls), O (assigned square parent remains OPEN).
[Full continuation](Research/2026-12-08/full-normal-band-and-forest-capacity/README.md).
Math baseline 39dc908de1d23f08c059553cccf172e05e1c4dc0; the preceding 342a8bb→39dc908 update was read, including actual forest transfer, exact receiver allocation and the root-reduction merge. These are inherited results. Later concurrent changes are preserved in the package integration record. No active Lean source or official submission is added here.

### Actual normal-map image: all w<=q<=w(w-1), all p,k

[Proof](Research/2026-12-08/full-normal-band-and-forest-capacity/normal/PROOF.md), SHA256 84bf156d72afd622eafe57040324d81e8e5ac1eb078d2ff80b09233ae9c3dbd8.
Over C, p,k>=1,w>=2,d=p+q,dim B=k+w,t=dw-q. For generic FIXED actual rank-one pairs spanning P and generic fixed y*, the map Y->ev_y*((P+A tensor Y)^perp), Gr(k,B)-->Gr(q,A*), has image dimension I=min(kw,pq) for the ENTIRE w<=q<=w(w-1). The old gcd restriction is removed. The previously missing w3q5, w4q11, w5q17/18/19 and w6q28/29 are covered for all p,k. The old min(p,q)<=w-1 and high-q source-full cases are retained rather than counted again.

For fixed full-spark ell_alpha in V of dimension w, dim E=u and q=wu-c, the Grassmann span map of ell_alpha tensor v_alpha is dominant iff c<u. To prove sufficiency, for each label beta put it in a full w-label slot, use c deficient (w-1)-label slots and u-c full slots; then ell_beta tensor E surjects onto the quotient. All label conditions are nonempty opens on the SAME irreducible E^q, hence hold simultaneously. Its Grassmann differential is onto.

An elementary common-quotient lemma constructs q-planes in V tensor E_j whose images under ONE L:sum E_j->Y0 have total dimension min(pq,wk), using full-spark restrictions of pc local equations to V tensor ker L. Pull back that nonempty rank-open condition through product dominance with the SAME fixed ell across roots. The inherited actual zero-sum lifts realize all resulting rows ell_alpha tensor v_alpha,j. This covers c<=u-1 with u=w-1; the earlier direct shared-slot proof covers the consecutive lower strip. The nonzero actual minor and its coefficient in the Grassmann chart give the generic-fixed-pair quantifier. This is not a substitution of unconstrained generic rows.

### Exact fixed-factor image, birational reconstruction and fibers

[Sharp supplement](Research/2026-12-08/full-normal-band-and-forest-capacity/normal/SHARP_FIXED_NORMAL_IMAGE.md), SHA256 7b0eee2a46fd26bbbbeff7180930580fda3d9695f81a13430dc4a4d203448466.
For every w>=2,u>=1,1<=q<=wu,c=wu-q and ANY fixed ordered full-spark ell list, the projective map (P(E))^q --> Gr(q,V tensor E) has image dimension q min(u-1,c). Its general S satisfies dim(S intersect (ell_alpha tensor E))=max(1,u-c) for every alpha. The literal differential rank is the sum of u minus these intersection dimensions. A low-band slot construction and the preceding high-band quotient construction attain the minimum intersections simultaneously.

For c>=u-1, recovering each ordered intersection line gives a rational inverse onto the image; at c=u-1 it is birational onto the Grassmannian. For c<u the general fiber is exactly the nonzero-wedge open subset of product_alpha P^(u-c-1), of dimension q(u-c-1). The joint wedge condition and nonemptiness are proved, not inferred from dimensions. No global literature-priority claim; Friedland Theorem6.3 gives generic rank-one spanning but does not state this prescribed shared-first-factor quantifier.

### Exact forest cluster optimization for every fixed donor count

[Capacity theorem](Research/2026-12-08/full-normal-band-and-forest-capacity/forest/FOREST_CLUSTER_CAPACITY.md), SHA256 9c0ec8eb9bb2cde95c0c24098e76d8632302b0d0d548d30bdd004cc9e65982f6.
For t>=2 and budget b>=0, retain the actual donor balances 2max k_j<=t, 2max binom(k_j,2)<=C, where C=sum binom(k_j,2), P=t-s, M=sum floor(k_j/2). Put b0=min(b,binom(t,2)), z=1+floor(2b0/t), s0=ceil((zt-b0)/binom(z+1,2)). Start s=max(s0,2+(t mod2)); if s=t-1 set s=t; if t7,s3,b<6 set s4. Then P_star=t-s is the exact largest forest supply under C<=b. A balanced partition realizes it except t7,s3, where (3,3,1) realizes cost6. The proof uses smoothing, the integer quadratic lower bound (k-z)(k-z-1)/2>=0, and a complete balance classification. t1 has no admissible partition.

With fixed donor counts t_i, budgets b_i=(m-1)t_i-(m²-r)>=0, let S=sum P_star and let M_star be the one-color capacity of those explicit partitions. Demand W=sum w_g is possible only if W<=S; W<=S and max w_g<=M_star suffice by the actual retained forest transfer. Since M_star>=S/2, under max w_g<=W/2 cluster existence is EXACTLY W<=S. This includes equal demands at at least two receivers. Donor count allocation and receiver eligibility are retained obligations.

[Concentrated-demand scope](Research/2026-12-08/full-normal-band-and-forest-capacity/forest/CONCENTRATED_DEMAND_SCOPE.md): maximizing P does not maximize the separate single-color objective. At t7,b6, (3,3,1) has P4,M2, while (2,2,2,1) has P=M=3. Parity-only minimum costs can violate actual balances; the full Pareto optimization is not claimed.

### Original-tensor bridge and remaining exact obligation

[Bridge](Research/2026-12-08/full-normal-band-and-forest-capacity/normal/BRIDGE_TO_ORIGINAL.md), final SHA256 aa448135a043d952094085df012586149f4725b75701c7cce04eb83266b7a133.
The existing marked/free composition still requires marked-only exactness at BOTH floor/ceil thresholds and independent marked columns c_width>=t. If its actual local formula applies in the square with E=r-t, it gives [dH-(2m-2)t]+. Making each block zero and using common-factor nonempty opens would prove the full original tangent. But the unshifted range d>=3,m>=4,1<=h0<d has t>m, so the independent-column premise fails. Dependent-marked-column composition is still needed.

The scalar determinant on sum U_i->A tensor ((B tensor C)/R), U_i inside the actual long-arm images, is another exact bridge. The new normal theorem has not identified its parameter family with these actual U_i. Cut feasibility or semistability alone cannot replace that scalar noncancellation. The forest route retains its actual tagged cross-evaluation injection and global count gates. No all-format feasibility, tensor defect from a failed model gate, or complete original conjecture is asserted.

### Verification, provenance and submission status

Root replayed the actual normal controls from the saved final code: 41 literal normalized systems and 118307 entry comparisons all agree with independently assembled rows. The 18 prescribed shapes each have one common rational maximal-rank configuration at both GF1000003/GF1000033; three fully rational solves give ranks15,20,44. The initial w2q2p2k3 fixed seed had a zero coefficient and rank3/4 at both primes; both records remain, and a separate explicit coordinate construction gives4/4. No random resampling. All43 JSON result files match the root replay after excluding elapsed measurements. [Controls](Research/2026-12-08/full-normal-band-and-forest-capacity/controls/actual_normal/README.md).

Root also replayed all28628 partitions t1..30,465 fixed-supply minima,4585 budget maxima and4582 inverse-formula comparisons. Finite controls check transcription and actual-map interfaces; the universal statements have symbolic proofs.

Direct dependencies13 and latest changed-source records19 were read back at their fixed git blobs with zero bytes/SHA/blob mismatches. The prior indexed archive audit remains at its documented baseline, not an independent reproof of every historical argument. [History comparison](Research/2026-12-08/full-normal-band-and-forest-capacity/history/LITERATURE_HISTORY_COMPARE.md), [primary-source applicability](Research/2026-12-08/full-normal-band-and-forest-capacity/history/ROW_RANK_PRIMARY_SOURCES.md), and separate final-hash reviews are saved.

Read-only GitHub REST reconfirmed [PR169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) merged at2026-12-08 16:11:06 JST, merge b9b49a39aca29b69856b326d8e727f00147a13fb. This accepts the root REDUCTION, not all children or the original theorem. No new formal acceptance or geometric Lean verification is claimed.
