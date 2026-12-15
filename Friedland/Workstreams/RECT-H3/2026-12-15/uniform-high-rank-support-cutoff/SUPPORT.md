# Joint supports: joint supports, restricted marks, and extreme intersections

This is a paper argument for RECT-H3 at higher generic Gale rank, not a full proof of H3. Use the notation and irreducible generic-kernel projective bundle of main b5bda8ab801f839a459c3b5f35025f9b87a5179a. Set S=a+b, L=S−2, r=ceil(abc/(L+c)), h=r−c, 4≤a≤b<c<(a−1)(b−1). At a generic defective point, p=dim P for P=span(F_i), every p of the labelled F_i are independent, and all F_i have common matrix rank k with k(L−k)≥r. All rank conditions indexed by equally sized configurations of distinct labels may be taken uniform by irreducibility and permutation symmetry. The following deductions are for this generic point only.

## A support inequality without assumptions on p or complementary blocks

Write C_i=column(F_i), R_i=row(F_i). Let T=dim Σ C_i, U=dim Σ R_i, and D=T(a−T)+U(b−U). Write e_B=dim(Pᵗx_i+R_i)−k, e_A=dim(Py_i+C_i)−k. These do not depend on i. Then

(k+max(e_A,e_B))(r−TU+p) ≤ D.                                      (1)

Indeed choose both supports for D parameters, project the marked points to the dual supports as α_i,β_i, and choose q independent projected tensors α_i⊗β_i spanning all of them. Necessarily q≤TU−p. Those q original pairs may be charged at their full ambient cost. Their annihilator H in the supported matrix space is now fixed, contains P and thus each F_i. Each of the other pairs must satisfy αᵗHβ=0 and admit an F∈H of rank k with Fᵗα=Fβ=0 and dim(Hᵗα+row F)≥k+e_B. These conditions on the pair alone are constructible.

Stratify by d=dim Hᵗα. At such α, the differential of the rank≤d determinantal locus for H→U, G↦Gᵗα, requires Fᵗδα to be in Hᵗα because F is in the kernel of this map. This costs at least k+e_B−d conditions on α: the quotient map has rank dim(Hᵗα+row F)−d. This is a bound on the local dimension of the α-locus even if F is not unique; one uses a witnessing F at the point only. For fixed α, orthogonality to Hᵗα costs d on β. Thus each remaining pair costs ≥k+e_B, and transposition gives ≥k+e_A as well. The omitted coordinates outside the supports cost nothing extra. Summation proves (1).

For general unrestricted complementary blocks, U≤ae_B+k(k+1)/2. Indeed let Q_i=Pᵗx_i+R_i. For each fixed j, the x_iᵗF_j for i≠j span R_j since the x_i span even after dropping one label. By symmetry any k are independent. Adding Q_1,...,Q_a in order, at step j the span already contains min(j−1,k) independent vectors of R_j⊆Q_j. The total span is the full joint row support as x_1,...,x_a form a basis. Symmetrically T≤be_A+k(k+1)/2. One may instead use the first p labels since F_1,...,F_p span P, obtaining U≤p(k+e_B)−Σ_{j=1}^p min(j−1,k), and its transpose.

## If all complementary restrictions vanish

Assume ℓ=dim(P restricted to ker F_iᵗ × ker F_i)=0. Define u=dim(C_i+C_j)−k, v=dim(R_i+R_j)−k for distinct i,j. Then u,v≥1 since common supports contradict the generic marks spanning. We have u+v≤k: the image of C_i^⊥ by F_jᵗ has dimension u and is contained in R_i∩R_j by the restriction. Also

T≤k+u(u+1)/2,   U≤k+v(v+1)/2.                                (2)

For fixed j, the subspaces R_i∩R_j⊆R_j have dimension k−v and collectively span R_j since they contain x_iᵗF_j. Symmetry makes the dimension of every sum of s of these subspaces depend only on s. It therefore strictly increases until k: if adding one subspace never enlarges an s-fold sum then all subspaces are already inside it. Thus the s-fold sum has dimension ≥min(k,k−v+s−1). Adding labelled R_j in order, the first costs k, and further increments are at most v,v−1,...,1,0,... . This proves (2); truncate after p−1 increments if useful. Transpose for columns.

A further labelled basis saving applies at every p. After choosing the supports C_i,R_i of the first p, all restrictions impose at least min(p−1,k)max(u,v) independent linear equations on EACH of the p internal k×k matrices. For fixed i, select m=min(p−1,k) of the other labels j. The projections of x_j to C_i* are independent by symmetry. Given only C_i,R_i one can use any such witnessing choices of x_j in C_j^⊥; the restriction forces F_i to kill all x_j⊗R_j^⊥. After projection these are m independent blocks of size v (the image of R_j^⊥ in R_i* has dimension v). Transpose and take the maximum. The restrictions are independent between different F_i once supports are fixed. Thus one may use the basis cost D+p[k(T+U−k)−m max(u,v)], plus p(r−p) coefficients and subtract hp+2kr and common projectivization as usual.

## Extreme intersection steps, all p

Consider u=1,v=k−1, k≥3. Then T=k+1. Let [α_i] be the projected marks in the dual of this support; they are precisely the left null lines of the supported matrices, and every k+1 are independent by symmetry. For each i≠j, α_iᵗF_j and α_jᵗF_i are nonzero proportional vectors in the one-dimensional R_i∩R_j.

When p≤k+1, count the common column support for (k+1)(a−k−1); the first p projected normals for kp. Extend these normals to a basis by a fixed chart. The first p matrices then cost binom(p,2)(b+1) for proportional pairs of row vectors and p(k+1−p)b for the remaining unconstrained rows. Other labelled matrices cost p each. Subtract hp for Γ and 2kr for marked pairs as usual. Before projectivization, the resulting relative dimension bound is

V(p)=(k+1)(a−k−1)+p[k+c−(p+1)/2]+p(2k+1−p)b/2−2kr.

For p≤k, V(p+1)−V(p)=k+c−p−1+(k−p)b>0. Thus V(k+1) suffices. For p≥k+1 count the first k+1 as just described. Each further F_s costs at most k+1 even without forcing membership in their span: choose its projected [α_s] for k parameters. Then α_iᵗF_s is proportional to α_sᵗF_i for i=1,...,k+1. These vectors span R_s with any k independent, so this support is determined. The induced isomorphism from the quotient by α_s to R_s is projectively determined by k+1 frame points; only one scale remains. Since hp≥(k+1)h this again gives V(k+1). If u=k−1,v=1, transpose; the resulting bound is smaller since a≤b and k≥3.

It remains to show V(k+1)=(k+1)(a−2−k/2+kb/2+c)−2kr≤0. Necessarily b≥2k−1. For k≥4 put G(c)=2kabc/(S−2+c)−(k+1)(a−2−k/2+kb/2+c), concave. At Z=ab−S the real-valued rank abc/(S−2+c)>Z+1, so G(Z)>(k−1)Z−(k+1)(a−2−k/2+kb/2)+2k≥[k(k−3)b−3k²+5k+4]/2>0, using a≥k+1,b≥2k−1. At c=b+1, G is concave in a. At a=k+1, 2(k+2b)G/(k+1)=2(k−2)b²−k²(b+1)>0. At a=b, 2(3b−1)G=[4kb+4k−3(k+1)(k+4)]b²+(k+1)[(4k+10)b−k−2]>0 since the bracket on b² is ≥5k²−15k−12. This proves the claim.

For k=3 we need 3r≥2a+3b−7+2c. The previously proved 2r≥3S+c−14 suffices if c≤5a+3b−28. For a≥6 this follows from c≤r−1≤3S−16. For a=5 it follows from r≤3b and thus c≤3(b+3)/2. For a=4,b≥5 use r≤3(b−1), hence c≤3b−6+12/(b+3)≤3b−5 after rounding. The remaining values c=3b−7,3b−6,3b−5 satisfy r≥3b−3 directly for b≥7 (substitute c=3b−7); directly at b=6 the respective ranks are 14,15,15 and the first still satisfies the required inequality. At b=5 they are r=11,12,12 respectively. All satisfy the inequality. The case a=b=4 cannot have v=2 because two row supports would require dimension 5.

For k=2, ℓ=0 forces u=v=1 and T=U=3. Project both sets of normal directions to [α_i],[β_i] in projective planes; every triple is independent by symmetry. Each F_j gives a projectivity of the pencil of lines through [β_j] onto the pencil through [α_j] matching all other labels, by identifying each F_jβ_i with the line annihilated by α_i and α_j. Choose the projectivity between the planes matching labels 1–4. Its pencil maps at 1 and 2 agree on three lines with those of F_1,F_2, hence agree everywhere. Intersection of two lines therefore identifies all labels. In these common coordinates F_j has the same left/right kernel and its binary quotient quadratic form vanishes on at least three distinct projective directions. Thus each F_j is alternating, whence p≤3, already excluded.

## Consequence

If ℓ=0 and any generic defect survives, both u and v are at most k−2. Thus U≤M=(k²−k+2)/2 by (2), and T≤a<6k by k(L−k)≥r≥ab/3. The lower bound r≥(k+1)b/2−(k+1)(k−2)/4 follows from c≥b+1,a≥k+1. In (1) use D≤a²/4+Mb and kTU≤6k²M to obtain

(k−1)b < 6k²M+9k²+k(k+1)(k−2)/4.

Thus all such branches require b=O(k³), uniformly in p. This is not a full proof for unbounded k.

For k=3 only u=v=1 remains and T=U=4. The exact closure for this branch is in [SMALL_SLICE.md](SMALL_SLICE.md).
