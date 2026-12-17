# Kahn: coordinate-ratio removal of endpoint resonance, a stationary-point obstruction, and diagonal plus rank-one matrices

2026-12-17 JST. Partial paper proofs. Not a complete unrestricted solution, not Lean-checked, no priority claim. The diagonal-plus-rank-one theorem is independent of the geometric route and all earlier fixed-order paper claims.

## 1. Dependencies and sources

Previous notes: KAHN-GEOMETRIC-NONRESONANCE-LOCAL-CONDUCTOR-20261217.md (blob b4ec70ad3ed718ac44874f23f04a7d8ab7e4e648), KAHN-RESONANT-POINT-PRIMITIVES-20261217.md (blob 4585330c6bdd6effc8012843ba96d4656fa046cc), and the minimum-deficit audit KAHN-MINIMAL-DEFICIT-AUDIT-DUAL-LOCAL-20261217.md (blob e409baeea3b370406235c8898270113443d0e3cf). We use the earlier geometric nonresonance argument and homogeneous local primitive theorem with their stated hypotheses, not an assumed proof of the remaining resonant cases. We retain the audit: every minimum-order counterexample has doubled permanent rank n-1.

Kahn's original conjecture: M. DeVos, Matrix Choosability, JCTA 90 (2000), 197–209, Conjecture 3.3, DOI 10.1006/jcta.1999.3026, https://www.openproblemgarden.org/op/the_permanent_conjecture . The exact Left to Solve step https://lefttosolve.com/p/opg-the-permanent-conjecture.R2.H2 was rechecked in this run and still requires the unrestricted independent-form nonvanishing. No official submission.

The geometric proof relies on Ruizhen Liu, Vanishing theorems on wonderful varieties, arXiv:2511.00696v1, https://arxiv.org/html/2511.00696v1 , Theorem A and Corollary 4.11 (arbitrary building sets), whose precise statements were rechecked. Credit Cinna Davis/OpenAI Codex, A logarithmic period for the Saxton–Yu permanent conjecture, 14 Dec 2026, https://itsdavis.com/solved-conjectures/results/saxton-yu/proof/ , for the logarithmic-period strategy in characteristic zero. No claim that their proof addresses positive characteristic. The new argument changes the representative of the torus class while preserving its residue, and checks the divisor bounds. No unproved arithmetic-tensor-geometry transfer is assumed. The Friedland methodology of local rank/quotient elimination and discrete cancellation inspires the approach but is not a premise. Earlier order-seven paper claims were not independently reaudited. Literature review was targeted, not a priority certification.

## 2. An elementary pair cancellation theorem (every order)

For a square matrix A, let a_i denote column i. In characteristic different from 2 suppose two distinct columns satisfy
    a_i - lambda a_j = alpha e_s + beta e_t,
where lambda,alpha,beta are nonzero, s!=t, and e_s,e_t are standard coordinate vectors. Let C be any list of n-2 columns from the other n-2 column labels, each occurring at most twice; C_hat is obtained by removing rows s,t. By symmetry and multilinearity of the permanent,
    per(C,a_i,a_i) + lambda^2 per(C,a_j,a_j)
      - 2 lambda per(C,a_i,a_j)
       = per(C,a_i-lambda a_j,a_i-lambda a_j)
       = 2 alpha beta per(C_hat).
The last equality follows by the two possible assignments of the two sparse columns to rows s,t. All three terms on the left are legitimate selections from [A A]. Consequently a nonzero smaller doubled permanent on the complement rows/columns yields one for A.

Theorem A. In a minimum-order counterexample over any field of characteristic !=2, a pair satisfying this sparse difference must have
    det A[[n] minus {s,t}, [n] minus {i,j}] = 0.
Indeed a nonsingular complementary matrix has a nonzero doubled maximal permanent by minimum-order minimality. Equivalently, by Jacobi's complementary-minor identity,
    det (A^-1)[{i,j},{s,t}] = 0.
The n=2 case is interpreted with empty permanent and determinant 1. This does not require any previous fixed-order Kahn proof.

## 3. Full theorem for diagonal plus rank-one matrices over every field

Theorem B. If A=D+u v^T is invertible, where D is diagonal, over any field and in any dimension, then Kahn's conclusion holds.

Proof. In char2 use det=per. In other characteristics, if u_i=0 or v_i=0, row i or column i has only its diagonal entry. Invertibility implies that entry is nonzero and the complementary principal submatrix is invertible (expand the determinant). Use one copy of the column i together with a doubled permanent selection of the smaller diagonal-plus-rank-one matrix, by induction. Expansion along the singleton row or column proves the result. This removes all zero entries of u or v when needed. The base n=1 is immediate.

Now suppose u and v have full support. Scale rows and columns by their inverse entries; this preserves the Kahn property and puts A in the form
    J+diag(d_1,...,d_n),
where J is all ones. Since a rank-one update increases rank by at most one, at most one d_i is zero. For any pair of distinct nonzero d_i,d_j, the difference of their columns is d_i e_i-d_j e_j. The pair identity in Section 2 shows that any successful doubled selection from the principal matrix after removing the pair gives one for the original matrix, with nonzero factor -2 d_i d_j. For multiple disjoint pairs, iterate the same identity: these are linear combinations of legitimate doubled selections because the column pairs are disjoint. The residual principal matrix need not itself be invertible; it suffices to exhibit a nonzero permanent there.

If no d_i is zero and n is even, pair all indices; residual empty permanent is 1. If no d_i is zero and n is odd, and some d_i != -1, leave that singleton unpaired; its permanent is 1+d_i!=0. Otherwise all d_i=-1, and n>=3 (n=1 would be singular); leave three indices unpaired. Their principal matrix is J_3-I_3, and selecting the first column twice and the second once has permanent 2. Pair the remaining n-3 indices.

If exactly one d_i is zero, and n is odd, leave that index unpaired, giving residual permanent 1. If n is even, leave that index and one nonzero d_j unpaired, and select two copies of the zero-diagonal-perturbation index column: its entries on these two rows are both 1, giving permanent 2. Pair the remaining indices. These are all possibilities and 2 is invertible. QED.

In particular if V=A^-1=J-I, and V is invertible, then A=-I+J/(n-1) is diagonal plus rank one. This closes the symmetric critical example for which the geometric criterion in Section 5 below is not automatic. The theorem holds without the endpoint characteristic restriction.

## 4. Additional endpoint inverse support restriction

Let p=2n-5 be a prime >=5, and suppose the remaining endpoint matrix after the previous geometric reduction has V=A^-1 with zero diagonal and all off-diagonal entries nonzero. Any two distinct columns of V must be nonproportional after restriction to the rows outside their two indices in a hypothetical counterexample.

In fact if columns a,b are proportional outside {a,b}, there is a vector w=alpha e_a+beta e_b with both coefficients nonzero and Vw supported on {a,b}. The diagonal-zero/off-diagonal-nonzero premise makes both coefficients of Vw nonzero. Hence a nonzero linear combination of columns a,b of A has support exactly {a,b}. Also det V[{a,b},{a,b}]=-V_ab V_ba!=0, so the complementary matrix of A is nonsingular. All orders less than n satisfy the earlier large-characteristic theorem p>=2m-3, so the pair identity proves the Kahn conclusion. Equivalently one can apply Theorem A in a minimum-order analysis. This is a new necessary support condition, separate from the local scalar condition.

## 5. New geometric endpoint theorem: coordinate-ratio correction

Work in characteristic p=2n-5>=5, n>=5, and take V=A^-1 with zero diagonal and nonzero off-diagonal entries (the exact remaining case in the earlier endpoint reduction). For each i take the normalized matrix
    B^(i)_(a,k)=V_(k,a)/(V_(k,i)V_(i,a)),  a,k!=i.
Let d=n-1, m=n-3=d-2, g_a(z)=1+sum_k B_(a,k)z_k and G=prod_a g_a^-1. For homogeneous degree m define Lambda_m(z^e)=prod e_k!. Put
    sigma_i=Lambda_m([G]_m),
    tau_i(a,b)=Lambda_m([G g_a/g_b]_m), a!=b, a,b!=i.
Theorem C. If sigma_i=0 for any i, or tau_i(a,b)!=0 for some such i,a,b, the Kahn conclusion follows. The first branch is the previous scalar criterion; the second is new.

Proof. Fix i. Use the minimal wonderful compactification of the arrangement of coordinate hyperplanes y_a=0 and column hyperplanes l_j=0. Let Phi_i have one copy rather than two of column i in its numerator and one copy rather than two of coordinate i in its denominator:
    Phi_i=prod_j l_j^2 /( l_i y_i prod_(a!=i)y_a^2).
For a flat with coordinate-label set S and column-label set J, set s=|S|, c=|J|, and let r be its normal-span rank (proper nonempty projective flat, r<n). In the basis of the l_j, the coordinate normal coefficients are the columns of V, so
    r=c+rank V[J^c,S].
The weight M_G of Phi_i along the divisor is
    M_G=2(c-s)-1_(i in J)+1_(i in S).
The log volume omega in the chart y_i=1 has logarithmic top order r-s. The previous endpoint theorem proves that the only possible positive resonance with these reduced weights is the circuit point P_i (all l_j=0 except l_i), with M_P=2n-3=p+2, r-s=n-2=d-1. At the other endpoint points M=p. There are no zero-weight crossings with the original omega; the following argument verifies this also with the changed representative.

If sigma_i=0, the preceding local primitive criterion applies. Otherwise choose a!=b, both different from i, with tau_i(a,b)!=0 and put
    f=1 - (sigma_i/tau_i(a,b)) (V_ib/V_ia) y_a/y_b.
Its Laurent residue against omega in chart y_i=1 is 1: the nonconstant Laurent monomial y_a/y_b contributes zero to the constant coefficient. At P_i it is regular (b!=i); in the local affine chart l_i=1 and coordinates z_k=V_ki l_k/l_i, the ratio (V_ib/V_ia)y_a/y_b equals g_a/g_b. Thus the resonant homogeneous degree-m coefficient of f omega, after writing omega as a nonzero constant times G vol/(sum z_k), has Lambda_m equal to sigma_i-(sigma_i/tau_i(a,b))*tau_i(a,b)=0.

It remains crucial to verify the divisor bounds for this new representative. Along any flat divisor the order of f is at least -1_(b in S). Set
    b'_G=min(M_G, r-s-1_(b in S)).
Then f omega is a global top section of the weighted log complex K(b'). There is no zero-weight contraction to perform:
- For r=s, equality c=s would require V[J^c,S]=0. Each column of V has support n-1, so c>=n-1; then s=c=n-1>=2, impossible because two distinct columns have different zero positions and their union support is all n. Thus c<=s-1 and M_G<=-1. This covers all tight-coordinate concerns without any assumption of generic coefficients.
- For r=s+1, b in S, and M_G>0, we need exclude a divisor with b'_G=0. If c=r=s+1, rank V[J^c,S]=0 again gives c>=n-1, s=n-2>=2, impossible by the same support argument. If c=s, positivity forces i in S and i notin J, and rank V[J^c,S]=1. If s>=2, the zero V_ii in this rectangular block is in a nonzero row and a nonzero column (|J^c|=n-s>=2); this cannot occur in a rank-one matrix. If s=1, the two containing normals are independent (r=2), and their normal arrangement is decomposable, so that flat is not in the minimal building set. If c<=s-1 then M_G<0. Therefore no such positive divisor with r-s=1 and b in S exists.
- At r-s>=2, the new lower weight remains at least one whenever the upper weight is positive. For b notin S, weights are unchanged. Rank-one strict transforms also cause no issue: a column-only hyperplane has s=0, and a coordinate-only hyperplane has r=s=1 and nonpositive weight.

All new contraction steps at other divisors have positive integer weights strictly below p, because their upper weights M_G<=p. Negative weights occur only when b'=M, or, if r-s=0, the preceding M<=-1 guarantees equality. At P_i, b notin S={i}, so the lower weight is unchanged. The only multiple of p crossed there is p, and f is regular there and has the local scalar zero just shown. The earlier homogeneous primitive lemma applies because m=d-2<(d-1)(p-1). Euler contractions handle the nonresonant Taylor terms. On a neighborhood of the exceptional divisor the only boundary hyperplanes are the d independent column hyperplanes and the single coordinate hyperplane in their full circuit. The constructed primitives have log order at least 1 on the strict column hyperplanes and >=0 on the strict coordinate, exactly the needed lower bounds. The other coordinate y_b is nonvanishing in that neighborhood, so the changed weights introduce no extra local pole there.

For explicit gluing use the earlier isolated-point proof: set c'_P=M_P and c'_G=b'_G elsewhere. The inclusion K(M)->K(c') is a quasi-isomorphism by the nonresonant contraction. The quotient K(b')/K(c') is supported only on the exceptional divisor over P_i. The local finite Taylor primitive shows that the class of f omega maps to zero in its quotient hypercohomology; restriction to a neighborhood containing this closed support suffices. The long exact hypercohomology sequence lifts the class to K(c'), hence K(M). Multiplication by Phi_i identifies the terms with the untwisted logarithmic sheaves; Liu's theorem gives higher acyclicity and global sections generated by logarithmic wedges. Thus the lifted class is Phi_i eta, with eta a global logarithmic top form. On the affine arrangement complement it differs from f omega by an exact form. Formal iterated Laurent residue annihilates exact forms over any field, so Res(Phi_i eta)=1. The previous one-deletion extraction now applies unchanged: every nonzero wedge residue detects a product of selected labeled columns with exponent 1 at the chart coordinate i and exponents 1 or 2 on the others. Differentiating once in the exponent-2 variables produces a nonzero squarefree coefficient, since 2 is invertible, hence a nonzero n-column permanent of [A A]. This is why changing the class, rather than deleting two column copies, avoids the missing-row problem. QED.

## 6. Exact stationary-point characterization of the remaining scalar obstruction

Treat sigma=S_m(B)=Lambda_m([prod g_a^-1]_m) as a polynomial in all d^2 entries of B, and let D_(b,k)=partial sigma/partial B_(b,k). Differentiation of the formal truncated expansion gives
    tau(a,b) = sigma - sum_k (B_(a,k)-B_(b,k)) D_(b,k).
The rows of D sum to zero: sum_k D_(b,k)=-Lambda_m(ell [G/g_b]_(m-1)), and
    Lambda_m(ell H)=(m+d-1)Lambda_(m-1)(H)=p Lambda_(m-1)(H)=0
by monomial factorial evaluation. The columns also sum to zero by the previously proved transpose symmetry of sigma.

Define the invertible bordered matrix
    M=[[0,1^T],[1,B]],
and let C be the bottom-right d-by-d block of M^-1. Its invertibility follows from V^T by rescaling rows and columns and placing index i first. From block multiplication C has kernel exactly span(1), with 1^T C=0, and BC=I-1 q^T for some row q^T.

Theorem D. All tau(a,b)=0 for a!=b iff D^T=-sigma C.
Indeed the off-diagonal vanishing says that the b-th column of BD^T is a constant vector minus sigma e_b. Since that column of D^T has sum zero, the unique vector with these properties is -sigma C e_b. Uniqueness follows from invertibility of M, since any difference u has 1^T u=0 and Bu proportional to 1. Conversely this identity gives the vanishing of all off-diagonal tau by subtracting the diagonal entry from the off-diagonal entry of BD^T.

Equivalently, at such an invertible M,
    grad_B (det(M) sigma(B))=0,
by the ordinary determinant derivative and the inverse-block formula. This is a full d-by-d gradient, evaluated on the special normalized matrix B, including derivative entries corresponding to its zero diagonal. In a hypothetical remaining endpoint counterexample this stationarity, sigma!=0, and rank D=d-1 hold at every index i. This is considerably stronger than the previous condition that all sigma_i!=0. It is not an assertion that these critical points do not exist. In fact V=J-I satisfies the stationarity with nonzero sigma in the checked examples. Section 3 handles this family independently.

## 7. Actual verification and limitations

The following exact modular Python 3 calculations were executed in the current container, using direct polynomial/linear-algebra arithmetic, not guessed counts:
    Previous nonautomatic example (n=6,p=7): sigma=(6,3,5,6,4,6). At each of all six points there is an off-diagonal tau!=0; all six are nonstationary.
    matrix regression 58 local scalar cases 339 old covered 31 new covered 27 unresolved 0 PASS
    normal-span rank cases 87066 PASS
    J-I example 5 5 4 True
    J-I example 6 7 3 True
    J-I example 8 11 7 True
    pair cancellation identities 200 PASS
    invertible J+diagonal matrices 5171 singular skipped 1897 PASS

The 58 endpoint inverses are seeded random matrices over F5,F7,F11 of orders 5,6,8 respectively, with the specified zero diagonal and nonzero other entries. All 27 not covered by the old sigma-zero condition pass the new ratio condition, but this sampling is not a proof of universal success. The normal-span rank checks enumerate indicated coordinate and column subsets on one tested matrix of each size. The J+diagonal calculation exhausts all diagonal tuples over F3 through order 5, F5 through order 5, and F7 through order 4, testing every invertible instance using exact permanent arithmetic. An initial sign error in the pair test assertion (not the final multilinearity identity) was corrected, and the full pair and rank-one test was rerun successfully. These computations do not verify Liu's theorem or the entire geometric argument.

Local executed script and log hashes:
    2ba1de897f57a17c44759eb045817ba18c3e30c426798c0b6659ac87c53530d5  check.py
    e1450bdebba0b20dc5fb80022e341729e45513cc11de5cfd2bc58ee25a486967  check_pairs.py
    d6a186515edaa636a2edbe7483a6000985ed95eaa601366781a81572b7500498  check.log
    2a0e719e00d72f553e46cd50d0f11f73f667b5e5b2bba694f4a432369533cbee  check_pairs.log

Remaining: all endpoint matrices with nonzero sigma and stationary normalized scalar at every point, no proportional inverse column pairs, and outside the diagonal-plus-rank-one family; also the general positive-dimensional resonant flats and p<2n-5. We have not established that the remaining stationary locus is empty or consists of the elementary family. No full proof, Lean verification, official submission, or historical novelty certification.
