# A unified true-floor hidden-dependency theorem for t=7, 8, 9

30 December 2026 JST. Paper proof, secondary audit requested. For integers 400≤a≤b and t∈{7,8,9}, set L=a+b−2, c=L+t and r=floor(abc/(L+c)). The true affine tangent rank is r(L+c), with no aspect or parity restriction and no numerical seed. This corrected copy retains the earlier proof and uses the exact common slot bound e_g≥a+2. This extends the independently audited t=9 result (which separately holds at a≥200) from AOP-Arbitrary-MinAxis-Signed-First-Gap-t9-Actual-Overflow-20261230.md. Its verified actual FIRST_GAP §1 d=3 lift, full and partial row normalizations, copied unit-dependency rank-open witness, real split-ladder receiver conditioning and global row counts are used below; all altered numerical and packet assumptions are checked explicitly.

## 1. Owner arithmetic: common signed-geometric case partition

Write θ=a/b, λ=r/a−b/2, M_i=balanced increments of r/a, take p=M_g−b/2,q=M_(g−1)−b/2. Then
  t b/[2(2a+2b+t−4)]−1/a < λ < t/[4(1+θ)],
  X_g= (b/2)(t−p−q) − a(p+λ) + p(p+q−t+3)+q.
Across the present three t, .87<λ<2.25, m=min M_i≥b/2, 1≤d=min d_i≤D=max d_i≤5, and e_g=a−2+t−d_(g−1)∈[a,a+6]. Use the sign-independent cyclic prefix identity of HALL_WINDOW §2 and the geometric signed Hall criterion previously audited. The final additive term of X_g is greater than −15 whenever 0≤p,q≤3 (these are all possible labels here). The subtracted leading θ(p+λ) is bounded by θ(p+t/[4(1+θ)]), increasing in θ for every p≥0.

**Regular even b.** If λ<1 use p,q≤1, which gives leading X_g/b≥(t−2)/2−(1+t/8)≥5/8. If 3/2≤λ<2 then θ≤t/6−1, p,q≤2 and leading ≥(t−4)/2−(7/2)(t/6−1)> .58. If λ≥2, then θ≤1/8 and isolated high counts give p+q≤5,p≤3; leading ≥(t−5)/2−5/8≥3/8. The even interval 1≤λ<3/2 is treated separately in §2 because it may overflow.

**Regular odd b.** If λ<1, high counts are isolated, so p+q≤2 and p≤3/2; leading ≥(t−2)/2−(3/2+t/8)≥1/8. If 1≤λ<3/2, p,q≤3/2. At t=7, θ≤3/4 and leading ≥2−(3/4)(5/2)=1/8. At t=9, θ≤1 and leading ≥3−(3/2+9/8)=3/8. At t=8, for θ<3/4 use leading ≥5/2−(3/4)(3/2+8/7)>1/2. For θ≥3/4 all cases with p+q≤2 have leading ≥1/2. A high-high pair requires λ>1, hence a≤b−3 because λ≤2b/(a+b+2). With p=q=3/2 the leading unscaled X_g is at least (5/2)b−(b−3)(5/2+1/(2b−1))>7, and the exact remaining term is −3/2, so integer X_g≥6. Here any balanced σ_g has absolute value <3+8/3+5/a<6, so the signed demand remains positive. If 3/2≤λ≤2, p+q≤4,p≤5/2 because the high fraction is ≤1/2, and θ≤t/6−1 gives leading ≥(t−4)/2−4(t/6−1)≥1/2. If λ>2 necessarily t=9 and θ≤1/8; p+q≤5,p≤5/2 give leading ≥2−(1/8)(9/2)>1. 

In every regular case except the separately resolved odd t=8 high-high branch, leading X_g≥b/8. Uniform balanced σ_g satisfies |σ_g|<3+2b/a+5/a≤3+.005b+.0125. Therefore Z_g=X_g+σ_g>0 at b≥400, using the −15 bound. Use H=8 potential visitors: (H−1) min S_i≥3.5b>2b+a+t, and Hall applies. Senders satisfy M_i≥b/2≥7(d_i+2), group lengths fit as a≥4H+12, and the signed slot inequality follows from
  (e_g−1)D≤5(a+5)<(a−10)b/2≤N_g−Σ_visiting M_i−σ_g.
This proves every regular format by the original exact signed Hall geometry.

## 2. The only additional case: even b, 1≤λ<3/2

Use p=1 or 2, with high labels isolated by balance; thus d_i=2 or 3. A low owner p=1 has X_g≥b/8−3 and X_g≤(7/2)b. Indeed p+q≤3 and θ(1+λ)≤1+t/8. A high owner has p=2,q=1 and
  X_g=b(t−3)/2−a(2+λ)+13−2t.
Set O_g=(−X_g)_+; only a high owner can require this genuine overflow, and its full-pivot donor i=g−1 has d_i=3. Using θ≤min(1,t/4−1), at t=7 the leading overflow is at most b/4, at t=8 at most b/2, and at t=9 at most b/8. In all cases O_g≤b/2+5.

Fuse the same checked d=3 FIRST_GAP (4) genuine unit-dependency construction as in the t9 proof. A size-seven filled all-distinct-color packet has six pure cross directions at each evaluation and assigns all to a single receiver: 42 derivative rows, of which 21 are overflow after the three own-kernel rows at each evaluation. This is within the same coefficient target ⊕ C^(J_v)/(W_i|_(J_v)); full spark gives rank 3 on each six-element J_v. A size-five all-distinct packet similarly uses five overflow and 20 derivative rows, and size-five colors (2,2,1) use one overflow and 16 derivative rows. Divide O_g first by 21, its remainder by 5, and fill the residual 0..4 units with the size-five one-overflow packets. Their label count P≤O_g/3+40 leaves M_i−P≥b/3−41, so at b≥400 the actual plain remainder has at least 92 labels. All exact source coefficient tests are for **all** overflow directions, with no missing parity bits. The t9 actual source witness still works verbatim: at f=i+1 use one separate exterior unit dependency z_α=z_(iv), P_f y_α=F_i e_j per quotient basis coordinate, retain K_f e_f other ordinary labels for the base, and intersect that genuine rank open with the common receiver tests. Superseding the size bound in that witness is just the full-spark C^(J_v) rank for cardinal six, not a new incidence assertion.

Choose balanced σ_g only among low owners, zero at high, and set
  Z_g^+=max(0,X_g)+σ_g,   S_i^+=S_i+O_(i+1).
There are more than a/2 low owners; their σ_g loss is <5+.01b+.025, so Z_g^+>0 for every low. No overfull owner is sent new rows, and total supplies equal total demands. Use H=5 visitors. Over any cyclic interval the low count is within one of its balanced fraction, so the σ subsequence's sum differs from the uniform original σ subsequence by less than 6+.01b+.025. The extra O terms telescope as O_(i+1)−O_(i+2), adding at most b/2+5 to the original prefix range 2b+a+t. Hence new range <3.51b+21<4b, while (H−1) min S_i^+≥4b. The HALL interval cuts hold exactly.

Place filled packets first in the five margins of each donor: each packet delivers at most 42 rows, and the remaining total margin at each step is at least 3(M_i−P)≥276>210, so some margin can accept it. For the remaining whole labels apply the actual ANCHOR_SPLIT arbitrary-margin theorem with H=5; d_i=3 for an overflow donor and at most 3 elsewhere. Its size bound is at most five on at least 92 labels. Every filled length ≤7 fits since e_g≥a+2 throughout this mixed branch (a+3 at t=8, a+4 at t=9).

At an overfull receiver retain its genuine ordinary basis and lift its O_g dependencies. All other receivers must keep all their N_g ordinary labels. Reserve entire visiting packets (at most 5(b/2+2) labels); their maximum local load including ordinary is seven and Z_g^+≤4b. The slot condition holds since
  5(b/2+2)+4b+6(a+5) ≤ (b/2−2)(a+2) ≤ K_g e_g.
Reverse cyclic conditioning of actual ordinary/filled pure lists and plain genuine combinations is unchanged, as all M_(i+1)≥K_g. The rest of the true-row independence proof is exactly the earlier t9 argument: common receiver and coefficient opens, total retained residual rows ΣN_g−ΣO_g+ΣS_i^+=ΣN_g+ΣS_i, then restoration of all actual full pivots. Hence this mixed case and every t∈{7,8,9} in the claimed dimensions are settled by one signed proof family.

Nothing here asserts t≤6 or rewrites the official H3 case count.
