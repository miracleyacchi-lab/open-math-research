# Exact k-normal growth under matched rank, and the complete four-normal band

AOP three-factor research, 29 December 2026. Over C. This note proves a new uniform sufficient construction for a specific rank band, not all of AOP and not a Lean-verified theorem. It uses the exact Gale rank-nullity bridge from THREE_NORMAL_FLOOR.md. First maintain the notation L=a+b-2, D=ab-r, q=D-L, B0=(a-1)(b-1), and the actual spaces
W=span{x_j tensor y_j}, V=W^perp,
N_i={F in V:F(x_i,-)=F(-,y_i)=0}.
For 3<=r<=B0 independent scalar product evaluations give dim V=D, and generic normal dimension q. See [the pinned F044 note](https://github.com/miracleyacchi-lab/open-math-research/blob/bc1d81d8fc7d682cf829aa767a37f898dbeffad2/Friedland/Research/undated/f044-global-research/THEOREM.md), [AOP 2009 §2–3](https://arxiv.org/pdf/math/0607191), and the same-directory setup.

## 1. Uniform k-normal growth lemma

Fix an integer k>=3. Let a,b>=k and assume q=(a+b-2)/(k-1) is a positive integer, r=ab-kq>=k. Suppose there exists an actual configuration of r pairs for which
- the r rank-one products are independent;
- the first k distinguished pairs are (e_i,f_i), for 1<=i<=k;
- the corresponding N_i form a direct sum equal to V and each has dimension q.

Then the same assertion holds upon replacing a by a+k-1, or b by b+k-1, with q replaced by q+1 and r by the rank demanded by the same formula. This is a geometric growth rule for genuine shared factors, not an entrywise model where unrelated rank-one rows are assumed independent.

### A-axis proof

Write A'=A direct sum U, dim U=k-1, with basis u_1,...,u_{k-1}. Decompose B into the marked B_M=span(f_1,...,f_k) and a complement B_0. Keep all old pairs in A tensor B. Add two groups of actual pairs.

- For every basis u_l of U and each complementary B basis vector, add their coordinate pair. The new conormal vanishes on U tensor B_0.
- Choose v_1=u_1,...,v_{k-1}=u_{k-1}, and v_k=sum_l u_l. Any k-1 of the v_j form a basis. For each j=1,...,k, fix i0(j) in {1,...,k}\{j}. For each i in {1,...,k}\{j,i0(j)}, add the pair (v_j, f_i-f_{i0(j)}).

All the equations from the second group say that the values F(v_j,f_i) are the same for all i distinct from j; write that common value z_j. For each i, the k-1 vectors v_j with j≠i form a basis. Hence any scalars z_1,...,z_k specify a unique bilinear form on U tensor B_M by defining each marked column separately, and conversely every admissible form arises this way. In particular the exact new conormal is V direct sum C^k, under the old restriction and the new coordinate z. The old and new pieces have disjoint A supports. The additional number of equations is (k-1)(b-k)+k(k-2)=(k-1)b-k. Thus the new count is
r' = r+(k-1)b-k = (a+k-1)b-k(q+1).
The newly computed conormal dimension is D+k = a'b-r', proving independence of all r' products themselves. This checks the scalar mark-rank hypothesis rather than assuming it after extension.

The normal of distinguished mark i imposes F(e_i,-)=F(-,f_i)=0. Its old component is N_i. The first condition uses only A, and the new component of the second condition says the i-th marked column is zero; equivalently z_j=0 for every j≠i. Hence the new N_i equals the old N_i direct sum the coordinate line C e_i in the z-space. The k normals therefore form an independent direct sum equal to V direct sum C^k and each has dimension q+1. All auxiliary labels are actual tensor products with nonzero factors. No rank-dependent search is involved. The B-axis proof is the transpose construction.

## 2. Finite residue reduction and the four-normal bases

For fixed k, reduce a,b by multiples of k-1 down to a0,b0 in {k,...,2k-2}. Then a0+b0-2 remains divisible by k-1. Once an actual certified base at each possible residue pair is known, the growth lemma proves the claim for all sizes in the matched band. This is a reduction, not a claim of universal base closure for all k.

At k=4, n mod 3 residues of 4,5,6 are 1,2,0, respectively. The congruence a0+b0≡2 mod 3 leaves exactly (4,4), (5,6), (6,5); transpose identifies the last two. The fixed integer data in four-normal-bases.json contain an actual configuration for each of the two required bases; the first four pairs are (e_i,f_i) and the remaining t=r-4 factors are the literal arrays x_j,y_j. The checker verify-four-normal-bases.mjs does not search for pivots or alter those factors, and uses exact BigInt integer determinants only. Run: node verify-four-normal-bases.mjs. The arithmetic logic underlying the checker was executed for both fixed configurations, independently reconstructing the normal rows using modular pivot solves and then testing the stored rows by the separate fixed-minor verifier.

Let S be the integer matrix of the t extra pair evaluations on all a*b-4 nondistinguished cells of V0. For each i, E_i is the subspace of V0 supported outside row/column i. The following are actual nonzero residues modulo p=1009 of the stored minors.

| format | r | q | scalar S minor | four S restricted to E_i minors | stacked normal basis minor |
|---|---:|---:|---:|---|---:|
| 4 x 4 | 8 | 2 | 80 | 648, 650, 771, 531 | 290 |
| 5 x 6 | 18 | 3 | 442 | 249, 554, 78, 775 | 960 |

The scalar S minors of order t give rank S=t in characteristic zero and therefore dim V=ab-r. The S restrictions have exactly t rows; the indicated pivot matrices have nonzero integral determinants that are units in the localization Z_(1009). For each i, the q remaining free-coordinate kernel basis vectors over Q are obtained by solving the fixed pivot equations and have denominators units at 1009. Their reductions are precisely the stored q modular rows: this uses both the Kronecker free coordinates and the verified annihilation of every row of S (the solution is unique modulo p). The nonzero modular minor of all kq=ab-r rows then implies independence over Q, and over C. The lifted rows lie in V; equality follows by dimensions. This certifies the actual simultaneous configuration, not just an abstract finite-field rank count or a substitution of unrelated N_i.

## 3. Genericity and all-c maximal rank for the four-normal band

For every a,b>=4 with L divisible by 3, set q=L/3 and r=ab-4q. One has r>=8: r=ab-4(a+b-2)/3 is increasing in each argument for these sizes, and (4,4) gives 8. Also r<=B0 because q>=2 and B0=ab-L-1. The bases and growth construct normed distinguished factors satisfying the hypotheses of Section 1. Independence of products, correct normal dimensions and directness of the distinguished normals are Zariski-open in the full pair space: local bases for normals are rational after selecting nonzero evaluation pivots, as in Section 2; multiply nonzero minors on the actual common parameter space. Permute labels to witness each distinguished four-subset, and intersect the finitely many nonempty opens. Thus for a generic common pair list, ANY four normal spaces form a direct sum equal to V. A specific specialized witness is not claimed to have all subsets independent.

For c<r let h=r-c, and take G columns a standard basis vector per nonempty group of labels. If r<=4h, partition labels into h groups of at most four; the corresponding weighted normal sum has independent source blocks of rank rq. If r>=4h, allocate four disjoint labels to each of the h rows, with leftover labels anywhere; the map is onto V^h and has rank hD. In either case the chosen G has full row rank, so it is realizable as a basis of ker Z in the true third-axis map. Thus the exact Gale formula gives
dim T_r = abc-rq+min(rq,hD) = min(abc,r(L+c)).
For c>=r use independent third factors, as before. This is an exact dimension theorem for all c at this r. The two (directness, filling) implications for smaller or larger secant rank at a fixed format are exactly as in THREE_NORMAL_FLOOR.md. More generally, the same G argument works for any k in the matched band if its finite bases are certified.

### A truly subabundant family with r not a multiple of b

Set a=12l+4, b=12j+4, b>2(a-2), with l,j>=0; set c=3ab/4-L+1 and r=ab-4L/3. We have a,b divisible by 4 and L divisible by 3, so r divisible by 4 and c0=c-1=3r/4. For a,b>=4, b<c because c-b=(3a/4-2)b-a+3>0. Also B0-c=ab/4-2>0. At c0 the rank count is perfect. At c the slack equals D=4L/3>0 and D<L+c=3ab/4+1, since 16L<9ab+12 holds at (4,4) and its right-minus-left difference increases in each a,b. Therefore r is the critical floor and the ceiling is r+1. Because b>2(a-2), r/b=a-4/3-4(a-2)/(3b) is strictly between a-2 and a-4/3, hence not integral. These are actual mixed remainders in the rectangular region. Example (4,16,31;r40): ambient 1984, affine rank 1960. This does not settle critical quantities not in the stated band.

## 4. Lean translation and exact limitations

A Lean realization can split into independent lemmas for the literal two-part conormal direct sum, the finite basis of v_j excluding j, and the rank-nullity conversion to actual Jacobian rank. Finite bases can confirm nonzero integer/modular minors via an exact checker with characteristic-zero lifting and use no external oracle. Use identically recorded source factors/row and column indices rather than broad search. There is no claim that this proof has already been formalized. Fixing any k allows a finite backbone via the growth lemma; the matched bands q=L/(k−1) leave intermediate q, rounding/mixed k, all unrestricted exceptional classifications, and the general AOP split coverage open. The previous project's target is a ceiling proof and none of its official artifacts was modified.
