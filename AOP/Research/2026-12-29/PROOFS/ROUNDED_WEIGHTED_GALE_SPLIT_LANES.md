
# Split-axis extension of rounded weighted Gale capacity theorem

Mathematical corollary extending the actual graph-pole construction of AOP-Rounded-Weighted-Gale-Component-Packing-20261229.md. That one-axis theorem and its LCM component proof have passed independent mathematical audit. This new split-axis argument is not independently audited or Lean-checked yet. It does not solve all AOP.

Fix k≥3, q≥2, 0<s<q, g=gcd(q,s), p=q−s. Suppose old dimensions d,b≥k and d+b−2=(k−1)q. Write r0=db−kq. Split s=s_A+s_B, each nonnegative integer. Set a=d+s_A,b'=b+s_B,r=ab'−kq−s. Assume
- r0≥(kq+s)/g;
- if s|p then p/s≤k, otherwise ceil(p/s)+1≤k;
- when s_A>0 require q≤d−1 and b−1≥(q+s)/g;
- when s_B>0 require q≤b−1 and d−1≥(q+s)/g.
Then for every c≥1 the affine tangent sum at r general pure triples of format (a,b',c) has expected rank min(ab'c,r(a+b'+c−2)).

The novelty relative to the one-axis proof's scope is the ability to subtract s from both axes when building the matched anchor. The same LCM component and Schur derivative arguments apply without change, once combined graphs into C^s are established. We prove that geometric step explicitly.

## Combined actual lane chart

Take a general old actual pair tuple on A0×B0. By the matched theorem V0 has dimension kq and each k old actual normals sum directly to V0. Write A=A0⊕U_A of dimension increment s_A, B'=B0⊕U_B of dimension increment s_B. First add the B-lane: choose χ_A on A0 and f_A with χ_A(f_A)=1, basis w_l^A of its kernel, and basis e_n^B of U_B. Add all pure pairs (w_l^A,e_n^B−v^B_{n,l}), with v^B_{n,l}∈B0. This prescribes F_1(w_l^A,e_n^B)=F_0(w_l^A,v^B_{n,l}), leaving s_B free values H^B_n=F_1(f_A,e_n^B). The exact conormal becomes V1=V0⊕C^{s_B}, with all scalar mark equations independent by the explicit coordinate chart. For any old label where χ_A(x_i)≠0, its actual normal is the old N_i^0 graph of an s_B-vector P_i^B(F_0) exactly as in the transposed one-axis chart.

Second add the A-lane. Choose χ_B on B0 and extend by zero on U_B; choose f_B∈B0 with χ_B(f_B)=1 and a kernel basis w_l^B in B0. Augment that basis by the e_n^B to give a basis of the extended kernel. Add all pure pairs (e_m^A−v^A_{m,l},w_l), with w_l from this entire kernel basis, where v^A_{m,l}∈A0 and we set v^A_{m,l}=0 on basis vectors e_n^B. This prescribes F_2(e_m^A,w_l)=F_1(v^A_{m,l},w_l), leaving H^A_m=F_2(e_m^A,f_B) free. Because the actual old y_i are in B0, only the B0 basis coefficients appear in their graph formula. Evaluations F_1(v^A_{m,l},w_l^B) lie completely on the old chart and are exactly F_0(v^A_{m,l},w_l^B). Thus the second graph is an s_A-vector P_i^A(F_0) independent of the H^B coordinates, not an artificial independent matrix extension. The normal on the final actual enlarged format is exactly the graph of (P_i^B,P_i^A) over its old N_i^0 whenever the two relevant scalar denominators are nonzero. Killing the old row uses only F_1; killing old column on the new A-lane fixes precisely H^A. The corner U_A⊗U_B is forced zero by the added-coordinate marks, as required by our explicit witness.

There are s_B(d−1)+s_A(b+s_B−1)=ab'−db−s new equations, all independent by the successive chart parametrizations. Hence the final scalar mark rank is exactly r0+ab'−db−s=ab'−kq−s, and final V is exactly V0⊕C^s. This establishes every selected old normal dimension q. Full-list generic normal dimensions are imposed by the usual nonempty opens after specialization, so no assertion is made at arbitrary new labels in the special tuple.

## Joint poles in both orientations

Use exactly the source bins and positive edge amounts of a bounded LCM component of the earlier rounded theorem. The total number T of pole labels plus reservoirs is at most (q+s)/g−1, and the source degree bound and old label count are identical, so the same disjoint labels can be used in the old configuration.

For the A-lane require independent pole y_i plus one common auxiliary w_B, no other old y_i in their span, and evaluation F_i(-,w_B) injective on each selected old normal. These are nonempty opens by b−1≥(q+s)/g and q≤d−1. For the B-lane transpose, requiring independent pole x_i plus one common auxiliary w_A and injective F_i(w_A,-), justified by d−1≥(q+s)/g and q≤b−1. Every condition lives on the one common old factor and auxiliary point parameter space. Hence impose both sets simultaneously by irreducibility/nonzero-minor products, not independent sampling of the old factors.

For each used orientation separately choose χ_0, f, χ_1 and the moving kernel basis including the auxiliary w and all pole factor vectors minus w, exactly as in the one-axis construction. Let the deformation in both orientations use the same τ. Use independent v^A and v^B for their respective new row/column slots. The selected pole graph leading residue in each slot is an arbitrary linear functional on that source's old q-dimensional relation Z_B: projection to the selected actual old normal is isomorphic, evaluation at its auxiliary vector is injective, and the independent old-factor vector v is the dual test. For old labels the A-lane graph depends only on F_0 through the old B0 basis, so these leading residues are independent of B-lane choices; there is no extra product pole from crossing the two extensions. Off-pole old graphs, and hence old underbin graph sums, stay bounded in τ. Independent choices for the s vector coordinates realize the entire capacity component's edge and reservoir leading forms as in the one-axis proof, and the same regular relation-kernel chart and target quotient arguments apply. The resulting transfer rank is at least the sum of edge capacities on a single actual final pair configuration.

Permutations, actual normal pivot charts and common nonempty opens give the local component ranks simultaneously at a general r-pair tuple. Then use the exact LCM capacity grouping (with g and p unchanged), induced ΔG derivative, Schur rank-lift and nonzero physical last-vector open exactly as in the independently audited rounded theorem. Nonzero last axes follow by intersecting a nonzero G rank-minor with full row rank and every coordinate vector outside its row span; h<r. This yields rank min(rq,h(kq+s)) for all c<r, and c≥r follows directly by independent last axes. The stated tangent and projective secant ranks follow.

## Example

k=3, q=6, s=3, d=b=7, s_A=1, s_B=2 yields format (8,9,c), r0=31, final r=51, D=21. All split gates pass: q=6≤d−1=b−1, (q+s)/g=3, degree p/s=1≤3, and (kq+s)/g=7≤31. For c=37, ambient=2664 and affine rank is 2652, a true critical floor with slack 12 (less than T=52), and 9 does not divide r=51. The one-axis rounded theorem's old enlarged axis after subtracting all s from a or b' is respectively 5 or 6 and therefore violates its q≤d−1 assumption in either orientation. This is a meaningful extension of that theorem's verified gate, not a literature-priority assertion.

No additional modular arithmetic, older H3 assumptions, Lean run, or repository change was used for this proof.
