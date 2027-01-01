
# Exact six rank-one points in a 5-dimensional subspace of 3-by-3 matrices

Scope: a finite physical seed for an ordinary/source-owner packing proposal in the uniform star portal, not a proof of that proposal, not Lean. The code verifies rank transversality over GF1009; the integer matrix entries lift the lower bounds to characteristic zero. The cyclic equations below give an exact characteristic-zero description of ALL pure points in this particular subspace.

Let e1,e2,e3 be the standard basis, and let G be the integer Vandermonde matrix

    [1,1,1]
    [1,2,3]
    [1,4,9].

Its determinant is 2 and its adjugate J is [6,-5,1];[-6,8,-2];[2,-3,1]. Take six rank-one matrices, the first three P_i=e_i tensor e_i and the other three P_(3+j)=g_j tensor v_j, with g_j column j of G and v_j row j of J. The exact relation from GJ=2I is -2(P_1+P_2+P_3)+(P_4+P_5+P_6)=0. The deterministic GF1009 elimination obtains rank5 for their span L, rank5 for each set with one of the six omitted, rank5 for each affine matrix-Segre tangent T_i=(K³ tensor v_i)+(g_i tensor K³), and rank9 for L+T_i, all six i. The output records pivot columns, rows, and nonzero normalized elimination products. These ranks give characteristic-zero ranks by nonzero integer minors and the exact upper bounds dim L<=5 (displayed relation), dim T_i=5 (two dimension-three spaces intersect in their common radial line), dim ambient=9. In particular L intersect T_i has dimension 5+5-9=1, and is exactly the radial line K P_i. Since any five rank-one matrices span L, any source point can be supplied by the linear span of the remaining five, with no redundant coefficients.

For each i, the projection L to the quotient by K g_i tensor K³ has kernel precisely K P_i, since this ambient row-factor space lies inside T_i. The analogous column-factor quotient has the same kernel. The simultaneous quotient by T_i also has precisely this kernel, and induced L/K P_i -> (K³/Kg_i) tensor (K³/Kv_i), four-dimensional, is an isomorphism. This is the precise meaning of injectivity after removing a mark's own row, column, or both, with its required radial removal. It is not a claim of injectivity on the span including that nonzero radial.

## Exact intersection of L with the rank-one locus
Write elements of L=diagonal + t g_1 tensor v_1 + s g_2 tensor v_2. Their offdiagonal entries are

    M12=-5t+8s, M13=t-2s, M21=6(t-2s),
    M23=t-4s, M31=6(t-4s), M32=-5t+32s.

The necessary equality of cyclic products M12 M23 M31=M13 M21 M32 reduces, after division by 6, to

    (-5t+8s)(t-4s)^2-(t-2s)^2(-5t+32s)=-4 t s (t-s)=0.

For the three nonzero projective parameter ratios (1,0),(0,1),(1,1), all six offdiagonal entries are nonzero. If such a matrix is rank one, its diagonal entry is forced by M_ii=M_ij M_li/M_lj for distinct i,j,l. Therefore there is at most one projective rank-one point for each ratio, and the existing three G/J products achieve them (the third has t=s=-1 up to scale by the exact relation). For t=s=0, the diagonal rank-one matrices are exactly the three coordinate diagonal projective points. This proves the intersection consists of precisely those six points over characteristic zero, not just that six known points occur.

Each point is transverse: in projective dimensions, its tangent and P(L) meet only in that projective point, equivalent to the proved affine radial intersection. The Segre P² x P² has degree6, because the Segre hyperplane class is h1+h2 and the coefficient of h1²h2² in (h1+h2)^4 is6; a general codimension-four linear section is finite transverse. This particular L already has six distinct transverse points. Hence its incidence fiber is in the open region of finite reduced degree-six intersections; on that region dependence of any five points is also a closed condition (use the finite projective incidence cover and the determinant vanishing locus on distinct ordered fibers). The explicit L lies in the desired nonempty open.

One may also justify the genericity of taking five rank-one points first. The labelled map from the open set of independent five Segre points to Grass(5,9) sends the tuple to its vector span. Its differential at any of the five-member subsets above sends variation of basis point P_i, modulo its radial, to its tangent class in the quotient of matrices by L. The map T_i/(K P_i) -> W/L is an isomorphism by rank9. The five independently varying basis points thus give every element of Hom(L,W/L), the Grassmann tangent space, so this map has surjective differential at this point and is dominant in characteristic zero. A generic tuple spans a general L as above, and there is a sixth reduced rank-one point, with the stated open independence and transversality properties. Finally GL(3) x GL(3) on A and B transports any designated source pure matrix to any prescribed nonzero pure matrix (or corresponding projective point); all ranks above invariant under this change of basis. This is an existence and open-condition argument, not permission to make unrelated arbitrary overlapping sextuples share extra geometric constraints without verification.

Run `node replay.cjs > new.json` and `cmp new.json replay.json`; the SHA manifest seals source, exact output and proof. All calculations use integer modular arithmetic; the cubic equality also checked as exact coefficient multiplication over the integers. No external dependencies.

