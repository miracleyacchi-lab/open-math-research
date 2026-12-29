# Five factors (2,2,2,a,a+3): exact generic ranks for every positive integer a

Research proof for independent audit. This is a mathematical result (not Lean verification), conditional only on the already proved four-factor lower family (2,2,a,a+3) for a >= 8 in the upper-bound step. There is no claim of priority or of full AOP. Main new step: a genuine one-relation interior repair in an exact tangent degeneration, uniformly increasing both large dimensions by one; no generic second-jet assumption.

## 1. Statement and arithmetic

Work over C with affine cone tangent spaces. Put W=(C^2)^(tensor 3), A=C^a, B=C^(a+3). For a>=3 define N=8a(a+3), D=2a+5. The two critical ranks are s=4a+1 and s+1=4a+2, since N=(4a+2)D-10 and 0<10<D. The codimension of an independent s-tangent span is N-sD=2a-5>0. We prove that the first critical rank is independent, and the second fills, for every a>=3. Cases a=1,2 (the factor of dimension one is harmless) are direct certificates. By deletion of independent tangent blocks and addition after filling, all ranks have expected dimension.

## 2. First-order rank lemma

For a matrix M(h) of columns polynomial in h with values in a fixed vector space V, put K=ker M(0) and S=im M(0). If K -> V/S, x -> [M'(0)x] is injective, M(h) has independent columns for generic h. Indeed, choose a complement to K in the domain whose zero-order images are a basis of S. Replace kernel-direction columns by M(h)x/h, polynomial because their constant coefficient vanishes. At zero these modified columns and the complement columns are independent. Thus a maximal minor is a nonzero polynomial. For h!=0 the modifications are invertible column operations and scalings.

## 3. Pure mark component-spanning lemma

Let a>=1 and identify W=C^2 tensor H, where H=C^2 tensor C^2 has coordinate basis z in {00,01,10,11}. A parity frame is the tensor product of bases in the three binary factors. U(g) is the span of its four even-parity coordinate words and Q(g) the quotient W/U(g). Let M be the span of 4a+1 actual pure marks w_l tensor alpha_l in W tensor A. For a generic such mark tuple, M has dimension 4a+1, and there exists a finite list of parity frames g for which:

1. M -> Q(g) tensor A has rank 4a, with kernel a line.
2. Write a nonzero vector on that line as R(g)=sum_i e_i(g) tensor R_i(g), using the four even-parity words e_i(g). The individual vectors e_i(g) tensor R_i(g), over the finite list of frames and i, span W tensor A.

Only a single line is decomposed; its common scaling does not change the span.

### Explicit witness for the lemma

Choose the basis a_j for A, j=1,...,a. For each j choose diagonal D_j in H with four distinct entries d_{j,z}, all 4a entries distinct (e.g. consecutive integers). The graph M_j={(x,D_j x):x in H} subset C^2 tensor H is spanned by the four pure vectors (1,d_{j,z}) tensor z. Include all 4a marks ((1,d_{j,z}) tensor z) tensor a_j, and one extra w_0 tensor(sum_j a_j), where w_0=(1,h) tensor x_0 and x_0 is a pure point of H. We will choose h and x_0 generically subject to finitely many nonzero conditions. The resulting M has dimension 4a+1, since w_0 does not belong to the graph of any D_j if h differs from all entries.

Fix Hadamard bases (1,1), (1,-1) in each factor of H. Let H_E be their two even-parity words and H_O their two odd-parity words, and P_E,P_O the corresponding linear projections. Let J swap 00 with 11 and 01 with 10 in the original coordinate basis. Then P_E=(I+J)/2 and P_O=(I-J)/2, as seen by applying the coordinate swap to each Hadamard word.

Use first-factor basis (1,t),(1,u), t!=u. Its three-factor even parity U(t,u) is exactly the graph of
T=t P_E+u P_O=(t+u)I/2+(t-u)J/2.
For generic t,u each M_j is a complement to U(t,u). The line M intersect (U(t,u) tensor A) is represented by
R(t,u)=sum_j (x_j,T x_j) tensor a_j,
where (T-D_j)x_j=(hI-D_j)x_0;
this follows by decomposing w_0 into its U and M_j components for each j. In particular the line is nonzero since the extra mark is not in the direct sum of M_j tensor a_j.

The determinant of each two-by-two coordinate-pair block of D_j-T, with entries d_1,d_2 in the pair, is
d_1 d_2-(d_1+d_2)(t+u)/2+tu.
For fixed u it has root
t=((d_1+d_2)u-2d_1d_2)/(2u-d_1-d_2).
The 2a root functions are distinct nonconstant fractional-linear functions: the fixed points of each are precisely its two distinct d entries. Hence choose two distinct values u_1,u_2 avoiding finitely many equalities and poles, so for either value all 2a roots are distinct finite simple roots, and each root t differs from u (avoid u equal to any d). At a root for a given j and pair, D_j-T has a one-dimensional kernel supported on this pair, and every other block of every D_l-T is invertible. The two kernel coordinates are nonzero and neither equal nor opposite: the off-diagonal entry (t-u)/2 is nonzero, and a kernel vector proportional to (1,1) or (1,-1) would force d_1=d_2. Consequently the four components of this kernel vector in the Hadamard basis of H are all nonzero; each is proportional to one of the sum and difference of the two kernel coordinates.

The inverse matrix of the singular block has a simple pole with nonzero rank-one residue (its adjugate is nonzero and the determinant root simple). Choose h different from all d entries; the right-hand factor hI-D_j is invertible. For each of the finitely many poles, the residue of x_j is nonzero for generic pure x_0: the annihilating condition is a nonzero linear functional on H, and pure points span H. The irreducibility of the pure-point parameter space allows one x_0 satisfying all conditions simultaneously. No other x_l has a pole there.

Suppose F in (W tensor A)^* annihilates all the individual even-word components of R(t,u) for both u=u_1,u_2 and generic t. For a fixed u and an even word e_i(t,u), the coefficient in A is the list of the corresponding Hadamard-basis coordinates of x_j. Thus F(e_i(t,u) tensor R_i(t,u)) is a rational scalar function of t identically zero. At the pole belonging to j its residue is a nonzero scalar times F(e_i(t_root,u) tensor a_j). It follows that these latter evaluations vanish for all four i at every one of j's two roots.

For either u, the two distinct t roots for that j imply vanishing on the whole C^2 tensor H_E tensor a_j: the two first-factor vectors (1,t_1),(1,t_2) form a basis and each H_E Hadamard word is included. The odd H words instead carry the vector (1,u), so using the two distinct u values implies vanishing on C^2 tensor H_O tensor a_j. Varying j yields F=0. This proves that the individual component vectors span W tensor A. Since this space is finite-dimensional, a finite subcollection of frames at admissible t values (not poles, t!=u) suffices.

Finally, keep these finitely many parity frames fixed and vary the actual 4a+1 W,A marks. Full rank of M and of all the projections is open, and holds at our explicit witness. On the relevant nonzero-minor charts the kernel lines and their individual even-word components are rational in the point entries (solve linear systems), so the spanning property is a nonempty Zariski-open condition. The parameter space of actual pure marks is irreducible. This proves the generic assertion.

## 4. Induction: repair all nine zero-order dependencies

Assume independent s=4a+1 actual tangents for a>=3. Write A'=A plus C a_* and B'=B plus C b_*; here dim A'=a+1, dim B'=a+4. Embed s old actual points p_l=w_l tensor alpha_l tensor beta_l in the old W tensor A tensor B block. Choose a parity frame g in W, with U the four even words and Q=W/U represented by the four odd words. Add four new pure corner points
p_i(h)=e_i tensor a_* tensor (b_*+h eta_i),
for the four even words e_i; each eta_i belongs to old B. All points are actual Segre points for every h.

Use ordinary normalized tangent columns: at each old point, old tangent columns (assumed independent), plus its new A and B derivative columns. At each new point use the four W tangent directions (radial e_i and three adjacent odd words), the a old-A derivative directions and the b=a+3 old-B derivative directions. These are exactly D'=D+2 columns per point, independent within that point. Their coefficients are polynomial in h.

At h=0, use direct blocks:
- interior W tensor A tensor B: the old span S, dimension sD;
- A-edge W tensor a_* tensor B: old marks w_l tensor beta_l and corner B derivative columns U tensor B;
- B-edge W tensor A tensor b_*: old marks w_l tensor alpha_l and corner A derivative columns U tensor A;
- new corner W tensor a_* tensor b_*: four W tangent blocks.

For generic old points and parity frames, the projected A-edge marks in Q tensor B are independent, since dim Q tensor B =4(a+3)=s+11. For generic old points the B-edge projection onto Q tensor A has full rank 4a=s-1 (proved above). The B-edge zero-order kernel is precisely one-dimensional, represented by a relation lifting to R=sum_i e_i tensor R_i in M intersect (U tensor A): choose coefficients on old B-new derivative columns whose sum is R, and subtract the corresponding corner A derivative columns. M has dimension s, so this relation uses a nonzero R.

In the corner block the four radial even words are independent. For each of the four odd words o, three W derivative columns from its three neighboring even words coincide at h=0. Their sum-zero relations give a two-dimensional kernel. Thus the corner kernel K_0 has dimension 8, and these plus the B-edge relation are all nine zero-order dependencies.

### 4a. Injective deformation of K_0 into the A-edge quotient

The first-order images of K_0 are in W tensor a_* tensor B, with odd-coordinate component at o equal to
sum_{i~o} lambda_{o,i} eta_i, with sum lambda_{o,i}=0.
They are viewed modulo the original A-edge span, i.e. in (Q tensor B)/span(projected old marks). This has dimension 11.

Injectivity of this map is a nonempty open condition on actual old points, parity frame and eta. Here is a witness without any presumed old interior rank: use a fixed parity frame, and for each odd word choose a old projected marks with this odd word in W and first a distinct B basis marks (4a total). Use one extra old projected mark on one odd word with the next B basis mark. A labels may be any nonzero actual pure labels. These A-edge projected marks are independent. The quotient decomposes by odd words into dimensions 3,3,3,2. For each odd word the differences of its three neighboring eta vectors have rank 2 in its quotient for a nonempty open set of eta: the quotient has dimension >=2, so take two independent differences. These four nonempty opens in the shared eta parameter space intersect by irreducibility. The blocks for different odd words are direct, giving injectivity on all eight dimensions. Therefore this is genuinely nonempty on the irreducible full parameter space.

### 4b. Nonzero deformation of B-edge relation into the interior quotient

The old B-edge relation is held constant in the coefficient domain. Under the corner movement, the corner A derivative e_i tensor R_i tensor b_* gains h e_i tensor R_i tensor eta_i, so the first-order image of the relation, modulo S, is
-[sum_i e_i tensor R_i tensor eta_i] in (W tensor A tensor B)/S.

This vector is nonzero for a nonempty open set of actual old points, parity frames, and eta. To prove nonemptiness rigorously, first choose old points simultaneously in the nonempty independent-interior-tangent locus (induction hypothesis), and the pure-mark component-spanning locus of section 3. Both are open, and the old point parameter space is irreducible (the latter locus is pulled back from W,A marks; arbitrary nonzero B coordinates are allowed). Since S is proper (codimension 2a-5>0), not all vectors e_i(g) tensor R_i(g) tensor B can lie in S when g ranges over the finite frames of section 3: those individual components span W tensor A, so their B products span the entire interior. Choose one frame and one i for which the B product space is not contained in S. Choose eta_i giving nonzero image and set the other eta's zero. This proves nonemptiness, not simultaneous injectivity yet. Nonvanishing is open where the B-edge projection has rank 4a, M full rank and the old interior has rank sD, because all relation coordinates can be chosen via rational kernel charts, and image noncontainment is a rank test.

### 4c. Combine actual conditions and apply the rank lemma

The full parameter space consists of the old actual pure-factor tuples, a parity frame (three invertible 2x2 matrices) and four eta vectors. It is irreducible. The old interior independence, A-edge projected independence, B-edge projected surjectivity and M full rank, K_0 injectivity of 4a, and B-relation nonzero image of 4b are nonempty Zariski-open conditions, as demonstrated separately with actual point witnesses. Hence they hold simultaneously for some actual tuple.

The zero-order cokernel decomposes by the four ambient blocks. The eight-dimensional K_0 maps injectively into the A-edge quotient and the one-dimensional B-edge kernel maps nontrivially into the separate interior quotient. Therefore the full first-order kernel-to-cokernel map is injective. The rank lemma proves independence of all (s+4)(D+2) columns at a generic nonzero h. Since s+4=4(a+1)+1, this proves the exact lower-floor induction without increasing any prior rank, without second-order geometry, and without replacing points by arbitrary tangent subspaces.

## 5. Base certificates and upper bound

The literal points and verifier included with the package certify both critical ranks for a=1,...,7 over GF(101). All normalized factor vectors are integer lifts with leading coordinate one. The tangent columns are integer products of physical coordinates and basis-direction derivative entries. A nonzero minor modulo 101 is a nonzero integer minor, and hence nonzero over C. For a=3 the lower rank is 143 of 144 ambient, providing the seed for section 4.

For a>=8, use the previously proved all-rank four-factor format (2,2,a,a+3), in particular independence of t=2a+1 tangents. Its dimension counts are N_Y=4a(a+3) and D_Y=2a+4. Split the additional binary factor into two one-dimensional coordinate summands. Place t actual Y points in each summand. Each slice then receives t full Y tangents from its own points and t radial Y lines from the other. After selecting an independent t-tangent span for the first set, pure Y points span the ambient, so generic choices of t opposite radials fill: tD_Y+t=N_Y+5, greater than N_Y. This filling condition is a nonempty open in the two point tuples; the analogous filling in the other slice is also a nonempty open, so both hold simultaneously by irreducibility. The full 2t=4a+2 tangent span fills. The four-factor lower lemma is the exact residue-four/line-pole result already supplied by the four-factor lane, note AOP-Symbolic-Residue4-Mixed-Square-K22-Line-Poles.md (scope a>=8); use its audited/published version when integrating.

This proves both critical ranks for every a>=1, hence the expected dimension for every rank in this format. The older gcd-progression proof and restricted-quadratic collision diagnostics are superseded as routes to the lower rank, but remain valid partial observations. No conclusion about other gaps or all AOP follows.

## 6. Future Lean decomposition

Finite field minor: original physical point list, product-coordinate matrix, affine chart row/column identities, independent modular determinant. General geometry: (i) pure marks span; (ii) nonempty opens on irreducible actual parameter products, proved via polynomial nonzero; (iii) graph direct sums and the explicit 2x2 determinant/pole formula; (iv) simple-pole residue identity via adjugate and rational functions (can instead clear denominators and specialize at each root); (v) first-order rank lemma via kernel/complement basis and h-divisibility; (vi) explicit block matrix and eight+one kernel decomposition. No new axioms and no Lean run undertaken.
