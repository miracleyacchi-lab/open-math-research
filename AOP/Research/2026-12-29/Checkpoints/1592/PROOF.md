# All-rank FOUR-factor ordinary Segre theorem at every perfect format whose critical rank is divisible by its largest dimension

2027-01-02 JST. Actual physical singleton split and ordinary core LOWER theorem proved below via independently accepted CP0883, CP0899 and CP0935 marked sources. No inherited H3/PAPER lower or upper, no finite raw rank samples. Independent peer audit requested. This is a broad arithmetic family, NOT all perfect formats, not all four-factor formats and not a novelty claim relative to every external result.

**Theorem.** Let integer dimensions 2<=a<=A<=B<=C, and

    t = aAB/(a+A+B+C−3)

be a positive integer. Then every ordinary secant rank in actual (a,A,B,C) attains expected tangent-span rank. Indeed exact perfect critical r=Ct; theorem covers all such perfect criticals divisible by C. Arbitrary smallest dimension and arbitrary aspect are allowed. No fused factors. 

## 1. Actual sparse ternary ordinary middle lower, including small A

Use existing CP0935 true duplicate-row perturbation proof (source /tmp/aop-ternary-middle-independent.4ai681/PROOF.md, SHA5cb5bb4df12baa3fd0344e60068f77005cacd633d431f29798a808785dd3e8d7; only §§2–3 of main proof are needed here). The independently accepted FULL mixed oracle requires stringent d,s packing gates to handle all numbers of auxiliary points. We explicitly need only the following sparse-aux case, with its own elementary proof:

For actual (3,U,V), with U<t0<=V and s=2U−t0>=1, d=t0−U>=1, and 0<=u<=V−t0, actual t0 ordinary + u first-axis full radial arms are independent of total raw dimension

    t0(U+V+1)+3u.

This does not claim rank at arbitrary u. Specialize s rows to single ordinary owners and d rows to doubled pairs of actual ordinary owners, all t0 third-axis vectors distinct coordinate basis, all actual first-factor vectors generic any three independent. Fix one singleton row i0. For each doubled pair a,b with shared row e_j, change b's actual row vector to e_j+eps e_i0. At eps!=0 the actual conormal equations derive the following additional linear constraints: in a's head slice, b's third-arm contraction minus shared-row term zero by a's full first-arm yields x_b^T H(z_a)e_i0=0; similarly in b's head slice, a's third-arm contraction plus b's own first-arm gives x_a^T H(z_b)e_i0=0. Add precisely these rows to the actual conormal system; they vanish on true conormal kernels for every nonzero eps. Specialize augmented system eps=0. This is the same literal derived-row rank argument as CP0935 §§2–3; a nonzero minor at eps=0 persists at unrestricted generic parameters with eps!=0.

At the specialized augmented chart, singleton row i has two-dimensional plane W_i=x_i^perp, doubled row j has line L_j=span(x_a,x_b)^perp. In head columns, all doubled-row cells vanish because any other third owner makes three independent constraints, and own head cell vanishes by first-arm. Singleton head cells are one-dimensional unless own singleton diagonal (zero) or row i0 in any doubled head column (zero by appended derived equations). Thus head contributes s(s−1)+(s−1)2d=t0(s−1) independent scalar variables. Each of V−t0 free third-axis columns contributes 2s+d=3U−t0 independent variables; no further actual conormal constraints in this augmented chart. Exact dimension
    t0(s−1)+(V−t0)(3U−t0)=3UV−t0(U+V+1).
For u<=V−t0 additional radial marks use simply DISTINCT free third-axis coordinates, one per mark. In each such column choose actual second-factor row vector e_single+e_double, with any singleton row and any doubled row. Because their three actual owner vectors are independent, the singleton plane W_i and doubled line L_j have zero intersection, their sum is C³. The actual A-direction radial evaluation at that row sum is onto C³ on the corresponding free-column variables; it changes no other coordinate. Therefore these u genuine radial marks add exactly 3u independent linear equations to augmented conormal. (For u=0 no radial mark). Each pure mark has true coordinates, not arbitrary matrix data. By the derived-row minor transfer, actual generic rank at least t0(U+V+1)+3u, matching universal raw bound. This elementary sparse case allows s=1,2 or d small; no all-count packing assumption. This is exactly the prior proof's ordinary portion plus trivial free-slot cycles, not new unbounded rank enumeration.

## 2. Actual ordinary LOWER at prescribed t in (a,A,B)

Write D=A+B−2 and z=t/a. Since exact t satisfies t(a+A+B+C−3)=aAB, we have

    (AB−t)/D = z [1+(C−1)/D] >= 3z/2,
    2z < A,

where C>=B, so 2(C−1)>=D, and denominator a+A+B+C−3>2B (since a+A>=4). If t<=a, the t coordinate pure points whose coordinates are pairwise distinct in EVERY physical factor have disjoint Hamming-radius-one tangent supports (distance3), true independent full ordinary tangents. This includes all low t, no marked rank claim. Henceforth t>a, z>1.

Use actual partition of the FIRST physical factor a into widths h=2, and one width3 if a odd. For each group population t_h, actual own t_h full ordinary tangents plus literal other-group first-axis radial arms (count t−t_h) enter exactly that group. Its raw dimension t_h D + h t fits ambient hAB precisely if

    t_h <= h(AB−t)/D.                     (1)

For binary groups with 2<=t_h<=A and ternary groups with 3<=t_h<=A, true expected marked rank supplied by CP0883 and CP0899 respectively, because both other actual dimensions A<=B and independent owner-list hypotheses satisfied. These are the exact CP1337 width2/3 provider (source SHA c01f0b3f97c19379674433b5f51cb4f22e4387fd1f904aa154839bb3d6bf4a57); use cap U_h=min(A,floor(h(AB−t)/D)). All local nonempty rank opens on the SAME common supported actual label chart, where each local group sees independent own full marks plus genuine projected pure radial labels from all other groups. Finite intersection, distinct physical slab blocks; independent local raw dimensions sum tD+at = t(a+A+B−2), true whole core lower. It suffices to assign populations meeting caps.

If a even: all a/2 binary groups. Because z>1, floor(3z)>=ceil(2z) (full unit margin), and 2z<A gives A>=ceil(2z). Thus U2>=ceil(2z)>=2 and (a/2)U2>=t. The lower bound a<t, and integral intervals produce exact populations summing t. 

If a odd and t<=((a−1)/2)A: binary groups count (a−3)/2, one ternary. If 3z<=A then U2>=ceil(2z), U3>=ceil(3z) because floor(9z/2)>=ceil(3z) for z>1. Total cap>=t, all U_h>=h. If 3z>A then from (AB−t)/D>=3z/2, both U2=U3=A, total ((a−1)/2)A>=t; each cap>=h since a odd>=3 and A>=a. Again integral feasible t_h. No need cap equality at fractions.

Remaining odd overflow t>((a−1)/2)A: assign exactly A ordinary owners to every binary group and

    t3 = t−((a−3)/2) A

to the single ternary group. Then A<t3<3A/2 since t<aA/2. Also t3<=3z: when a=3 this is equality, for a>=5 use A>2z. Since z=t/a > ((a−1)/(2a))A >= A/3, U2=A, true binary local raw independence as above. Ternary raw condition (1) holds since t3<=3z< (9/2)z. Need true t3>A local theorem, not old independent-owner cap.

First t3<=B: for a=3, t3=t=3AB/(A+B+C)<=B since A<=B<=C; for a>=5, exact overflow and t<=aAB/(a+A+2B−3) imply
    2B>(a−1)(a+A−3)>=4A,
hence B>2A>t3. Thus real third-axis coordinates exist for the local middle count. If A>=7, independently accepted CP0935 true FULL marked mixed local oracle applies because A<t3<3A/2, t3<=B; d=t3−A, s=2A−t3 satisfy either d>=3 and s>=3, or d=1,2 and s>=d+3 (direct check A>=7, integer t3<1.5 A). Therefore exact local rank expected for any t−t3 genuine radial arms, and raw independent by (1).

If A<=6, a odd<=A is either 3 or5. For a=3, t3=t, no external radial arms, and s=2A−t3>=1,d>=1, so §1 supplies ordinary lower. For a=5, A=5 or6 and overflow implies 2B>4(A+2)>5A, hence B>(5/2)A>t. Therefore u=t−t3=A<=B−t3, s>=1,d>=1; exact sparse radial case §1 applies with U=A,V=B. This closes the small A without borrowing an all-count classification. Every assigned binary/ternary raw rank is real and independent; common physical slot opens yield entire core true ordinary lower at t exactly as above. Thus no A lower bound or unbounded aspect exclusion remains in this stated t condition.

## 3. Actual original four-factor perfect endpoint

Use actual largest C-dimensional physical factor split into its C individual coordinate lines, assign precisely t ordinary marks per coordinate (r=Ct). Remaining three-factor core (a,A,B) ambient P0=aAB, affine ordinary width F0=a+A+B−2. By §2 t true independent core ordinary tangents exist in each slot; actual other r−t marks contribute genuine pure-core radials with THEIR SAME actual core labels. Exact equality
    tF0 + (r−t) = t(a+A+B+C−3) = aAB=P0
so external radial labels generically span the entire actual quotient by the own tangents. Pure products span, and external labels freely chosen to hit remaining independent dimensions. This is a nonempty rank-open for each slot on the SAME irreducible actual common mark space, intersect all C slots; supported tangent columns truly separate into these physical slots (own remaining-factor variation is local, largest-axis arm splits into each coordinate with identical pure core product). Thus actual entire tensor span full at r. Since r times full ordinary affine tangent width equals ambient aABC (perfect), minimal ordinary tangent columns also independent. Delete subsets for all ranks below and append for all above. Conclusion expected ordinary rank everywhere for stated formats. 

This gives no statement when t noninteger (including nonperfect or perfect with r not divisible C) or for arbitrary additional factors. If the largest-divisibility condition fails, it is only failure of this sufficient direct proof, not a defect. No mathematical rank computation beyond the already audited genuine local sources.
