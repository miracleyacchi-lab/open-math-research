# Stronger mixed Gram rank strata with linear a*h gate; generic section cross improvement

Status: exact standalone proposed strengthening of independently accepted mixed Gram/MixedSpan lemmas; independent audit requested. No syzygy generalization.

Let V direct sum original blocks, total L, max block dimension h. For frame X in Mat_{L×a} of full column rank, let e(X) be rank of Y↦mixed(XY^T+YX^T). This is also rank of mixed compression H→H|_{span(X)×V} by linear duality (factors 2 harmless). If L>=5 a h+a, there is a finite constructible rank-stratification (in full-rank frames, equivalently Gr(a,V)) with
codim S+e(X)>=a L-binomial(a,2)
on every stratum. In contrast to the earlier recursive removal proof, only one rank drop is needed, and the remaining outside kernel is bounded directly by MixedSpan.

Proof. If the original blocks contain 3 disjoint aggregate rank-a groups, each can be enlarged to partition all blocks. Across groups G,H their mixed equations X_G Y_H^T+Y_G X_H^T=0, after projecting onto quotient by col X_G and using rank a of X_H, force Y_G=X_G S_G; likewise for all groups. Equations S_G+S_H^T=0 for each pair of 3 groups force all S_G one common skew matrix. Kernel exactly binomial(a,2).

Otherwise choose a maximal family of 1 or 2 disjoint aggregate full-rank groups (each witnessed by <=a blocks via independent coordinate rows), remove union G, dim s<=2 a h. Complement aggregate rank b<a by maximality. There are finitely many such choices; outside rank b gives codim in full L×a matrix frames >=(L-s-b)(a-b) (same in Gr by constant frame GL_a fibers).
Use column basis change to split X=[A,B] with B_out=0, A_out full rank b, B_G full rank a-b. Write direction [Z_A,Z_B]. Outside mixed equations constrain Z_A,out only. The audited MixedSpan lemma on the b independent outside columns with Z=V_out gives rank>=b((L-s)-h)-binomial(b,2), hence outside kernel dimension<=b h+binomial(b,2) (b=0 zero). Fix such outside direction. Cross G/outside equations
A_G Z_A,out^T + B_G Z_B,out^T + Z_A,G A_out^T =0.
Their solutions (if any) in Z_A,G,Z_B,out form an affine space with homogeneous difference Z_A,G=B_G T, Z_B,out=-A_out T^T, T arbitrary (a-b)×b, because both B_G and A_out full rank and quotient by col B_G. Thus <=b(a-b) additional parameters. Remaining Z_B,G free s(a-b), ignoring within-G further equations only enlarges kernel. Total kernel<=binomial(b,2)+b h+b(a-b)+s(a-b)<=binomial(a,2)+b h+s(a-b). So
e+codim >= aL-binomial(a,2)+(L-2s-b)(a-b)-b h
>=aL-binomial(a,2),
using L-2s-b>=L-4 a h-a>=a h, a-b>=1, and b<=a. Finite block choices and exact rank strata. This uses no assumption that outside rank-b blocks themselves satisfy three-group criterion. Frame/Grassmann codim same because e and rank conditions invariant under full column basis change. b=0 case also valid (outside cross forces direction out zero, total kernel sa).

As immediate scalar corank consequence: generic r<=L mixed symmetric row tuples all nonzero scalar combinations have corank<a if a(a+1)/2>r-1 and L>=5 a h+a, by summing kernel incidence codim and Gr(a,L) dimension. More useful for small a, corank-d>=a stratum codim>=a d-a(a-1)/2 by Gr(a,d) fibers (as in previous proof). This is a stronger gate than direct MixedSpan using ahi term.

## Generic section relative version and shifted cross rank bound

For a fixed general r-plane E in V, finite rank strata S above intersect Gr(a,E) in codim at least codim(S) (or empty). Indeed flag incidence of W in S and E containing W has dimension dim S+(r-a)(L-r), and E-space dim r(L-r); generic E fiber dimension<=dimS-a(L-r)=dimGr(a,E)-codim(S). This applies to arbitrary constructible strata, finite simultaneous, no assumption of their irreducibility. Hence for such E, mixed evaluation e(W)+relative codim in Gr(a,E)>=aL-binomial(a,2).

Fix an invertible input map from an r-plane Z onto E, arbitrary fixed shifted L×r matrix T. Requiring cross form (H A+T)|_Z rank<=p<r, a=r-p kernel plane W maps into E. For each W the condition prescribes mixed H|_{W×V}, e(W) independent coefficient equations (inconsistent allowed). Variation of W in Gr(a,E) with the preceding relative stratum count yields codim>=aL-binomial(a,2)-a(r-a)=a(L-r)+a(a+1)/2. **No -a h loss.** This is uniform all A iso onto this E and shifts. For generic row Q and independent scalar lambda tests costs add. If E is an additional free generic right-inverse section chosen independently of actual Q and other conditioned jet data, as in b1 one-shared double excluded-site gauge, this relative genericity is genuine and compatible with being a complement of actual kernel (both nonempty opens in the free section choice). If E is not freely generic, cannot infer this stronger bound.

Application at h<=L/(20c), c=j+2 one-shared b1, j>=5: for scalar corank a<=2(j+1)<2c, L>=5 a h+a (RHS <=L/2+2c). Gauge excluding both source l and target i places A_il image in free generic r-plane E_i, rank r; choose independent coordinate columns onto E_i. Then small-a cross codim loses no h, preserving delicate endpoint margins. For larger a revert ordinary MixedSpan bound a(L-r-h)+a²/2. Full relaxed h theorem separately requires the remaining spectrum/base proofs.
