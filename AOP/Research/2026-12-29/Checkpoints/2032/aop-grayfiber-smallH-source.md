# Four-state rotating palette and signed-prefix refinement of actual Gray-fiber ordinary induction

This paper-level theorem materially removes the previous large off-axis population requirement, to cover off-axis total excess H as small as 3, with arbitrary number of actual off-axis factors and an entire interval of independent macro widths. It consumes the actual scalar block geometry and Schur proof of source ad0fd0465aa1471f4500e21f1d50411f36e78d4c8e7546f810c66276e0792675 (Gray-fiber theorem). All differences to its proof are given below, in particular new population/flow/rate guards. No Lean, no tensor numerics; peer audit pending.

## 1. Exact new theorem

Use the same notation: X actual Segre core, ambient P, affine tangent dimension F0=L0+1. Adjoin one actual axis of width d and any nonempty list of actual further widths c_j≥2. Set M=product c_j, H=sum(c_j−1), F=L0+d+H, z=P/F. Assume actual generic core ordinary tangent independence at t0=ceil(z+5) (hence all lower counts). Suppose

  d≥32, d≤L0/16, H≤L0/200, MH≤F/20,
  z≥100, d z≥16F, H z≥11F/4.

Then the full literal Segre has expected ordinary affine secant dimension min(rF,dMP) at every rank r.

This strengthens the off-axis capacity from Hz≥400F to Hz≥(11/4)F, enough to address a truly different small-H regime. The older theorem remains independently useful in its less restricted d and H relative to L0. No claim is made for the omitted H=1,2 high-aspect regime.

## 2. Exact signed-prefix balancing

Use the actual Hamilton Hamming-path of M off-axis words, and each physical word (i,j). For p=floor(dMP/F) or ceil(dMP/F), Ω=dMP−Fp and |Ω|<F. Define nearest-integer convention R(x)=floor(x+1/2); for any real x its error is in (−1/2,1/2]. Set

  s_j=R(jp/M)−R((j−1)p/M), 
  ω_j=R(jΩ/M)−R((j−1)Ω/M), δ_j=s_j−p/M,
  x_j=s_j/d.

Then sum s_j=p, sum ω_j=Ω, every ω_j has the sign of Ω or is zero because R is nondecreasing, |δ_j|<1, |x_j−z|<2/d. Every prefix discrepancy for s and for ω has magnitude ≤1/2 by telescoping. As before

  e_j=dP−(L0+d)s_j−sum_{j'~j} s_j'
     =Ω/M−(L0+d)δ_j−sum_{j'~j}δ_j', 
  sum e_j=Ω, |e_j|≤2F.

Now route signed amount −T_k along path edge k→k+1 with T_k=Σ_{j≤k}(e_j−ω_j), rather than leave all net room at the last fiber. Exact integer flows adjust fiber net room to ω_j. Since the two centered cumulative errors have magnitude ≤1/2 and off-axis graph degree H, the prefix bound is

  |T_k| ≤ (L0+d)/2+MH+1/2 ≤ 0.56F.

Indeed L0+d≤F, MH≤F/20 and F≥d+16d≥544, so the last half unit is <F/100. Every fiber has at most two edge incidents and total outgoing/incoming ≤1.12F. Each adjusted residual fiber will thus have the same signed imbalance as the whole ordinary root (or zero).

## 3. Four-state cyclic palette and exact small-deviation populations

Put m=ceil(d/2), n=d−m. Use m−2 fixed persistent donor states and four further distinct palette states numbered cyclically 0,1,2,3. In fiber j the variable donor pair is two cyclically adjacent palette states, rotating by one per path step, so it is {j mod4,(j+1) mod4}. Its full donor set I_j has size m. All other states are recipients. There are d−m−2 persistent recipients outside the fixed donors and the four-state palette, at least d/4 since d≥32.

Two adjacent fibers exchange exactly one donor and one recipient. Critically the outgoing swapped donor state toward the predecessor and that toward the successor of any interior fiber are DISTINCT (the two members of its variable pair), and likewise the swapped recipient states for those two edges are distinct (the other two variable palette states). Consequently each individual word can receive or send horizontal scalar units for at most one adjacent path edge; there is no additive two-edge demand on one source/target word, independent of the orientations of the signed flows.

We next assign populations to maintain all desired donor/recipient signs with small exact deviations. Write a=floor(x_j), r=s_j−da (an integer 0≤r<d), f=r/d. Start all m donors at a+2 and all n recipients at a−1. The total is d a+r0 with r0=2m−n. If r≥r0, increment precisely r−r0 distinct donors by one, leaving recipients unchanged. This is feasible: if d even, r0=m and r−r0≤m−1; if d odd d=2n+1, m=n+1, r0=n+2, r−r0≤n−2<m. In this branch f≥1/2, so all donor deviations from x_j are ≤3−f≤5/2 and >1, recipient absolute deviations between 1 and 2. If r<r0, decrement r0−r distinct recipients by one where that number is ≤n. Otherwise necessarily d odd and r=0 or1 (r0=n+2); decrement all n recipients by one, then a further 2−r distinct recipients by one. This is feasible since n≥16. Donors remain at a+2, absolute deviation between 1 and 2. Normal recipients have deviation at most 2+f<2.55 (for odd d, r<r0 implies f<(d+3)/(2d)); the additionally decremented recipients have deviation 3+f≤3+1/d<25/8. All recipients' deviations are at least one. Thus the exact populations t_ij have

  sum_i t_ij=s_j,
  1≤t_ij−x_j≤5/2 on donors,
  −25/8≤t_ij−x_j≤−1 on recipients,
  z−5≤t_ij≤ceil(z+5)=t0.

No fractional owner, rounded total error or missing case. Here |x_j−z|<2/d≤1/16 and z≥100 guarantee positivity.

By the pure distinct-label rank-open fact in the original Gray proof §2, each coordinate-word block has actual maximal rank from the core ordinary input, including all named scalar deletion/insertion ranks. Its signed room E_ij still satisfies

  E_ij=e_j/d−L0(t_ij−x_j)−sum_{j'~j}(t_i,j'−x_j').

The donor or recipient sign is as chosen and its magnitude is at least

  L0−(25/8)H−2F/d
    ≥ (9/10)F−(25/8)(F/200)−F/16 >0.82F >0.56F.

For the first inequality F≤(1+1/16+1/200)L0< (10/9)L0. Thus each active word accommodates the horizontal demand of its one incident edge. The original donor kernel dimension is at most

  (5/2)L0+(25/8)H+2F/d
   ≤ (5/2)F+(5/8)(F/200)+F/16 < (13/5)F.

This is the only needed upper room bound: recipient room may be larger, since each receives from the total donor pool in the fiber.

## 4. Literal physical horizontal/vertical completion

Consume the actual geometry of the original Gray proof §§4–6, with the following exact capacity and routing substitutions; we restate the important logical features.

For every oriented horizontal path edge, select distinct original moving owners in persistent recipient states of its source fiber, different across its outgoing edges. They have at least (d/4)(z−5)≥(19/80)dz≥3.8F labels, exceeding 1.12F needed. Move each in the literal single changed off-axis coordinate. Its own tangent and all off-axis arms have supports only at a persistent recipient state, never in a donor block; its designated-axis scalar arms into donor states move to corresponding states of the adjacent fiber. Exactly ONE of these states is a recipient there (one swapped palette value); all other donor-arm derivatives hit full blocks, hence zero cokernel. Each mover yields exactly one physical scalar map from the original source donor incoming scalar coefficient to the new pure label q at the target recipient state. Source coefficients are distinct, target probes fresh/distinct, and counts ≤0.56F within each genuine donor/recipient room. The generic finite shared-label deletion/insertion opens guarantee rank exactly number of horizontal scalar units, kernel and image split by literal word as deleted coordinates and added pure probes, respectively.

After this first map, true donor sizes and recipient room magnitudes can only decrease: each transmission deletes one donor degree of freedom and fills one recipient degree of freedom. Therefore remaining donor kernels are <(13/5)F. Every fiber's remaining signed net room equals ω_j.

Now match donor residual scalar units to recipient units anywhere within each fiber (one physical designated axis), using all units on the smaller side. At any fixed donor word, choose that many distinct actual incoming scalar labels from owners in its SAME state and DIFFERENT neighboring off-axis fibers. There are at least

  H(z−5)≥(19/20)H z≥(209/80)F > (13/5)F.

None was deleted by horizontal motion, whose chosen coefficients all belong to same-fiber persistent-recipient owners. For a fixed fiber witness choose only these selected owners' actual designated-axis motions toward their matched recipient states. In that fiber each original outside owner contributes precisely one scalar column; it moves into the matched word, a genuinely fresh pure probe (the owner's original state and off-axis fiber both differ). These probes are distinct inside this fixed fiber, and none is a horizontal probe, whose original state is persistent recipient in every fiber. As before true deletion/insertion opens give simultaneously all required source-coordinate ranks on the residual kernel and target pure ranks modulo the horizontal image. The actual vertical derivative is fiber-block-diagonal, since designated-axis motions preserve off-axis fiber indices, both for own core columns and for scalar arms; designated-axis arms themselves do not move in this chart. Nonempty local maximal-rank opens on SAME physical vertical rate coordinates intersect across the finite fiber list. No need to impose separate copies of a shared owner or choose independent rates for it between fibers. Horizontal owners are always persistent recipients, while possible vertical probe owners have a state that was a donor in some fiber; these owner sets are disjoint.

The residual vertical rank is maximal in every fiber, with global correct sign since every ω_j has sign Ω. In particular the vertical map on the horizontal kernel/quotient is injective if Ω≥0, onto if Ω≤0. Apply the two actual Schur steps of the original proof: first to horizontal plus ε times vertical projected derivatives, then to the analytic full ordinary tangent matrix under the combined actual owner-direction motion. Both adjacent p yield min(pF,dMP), and deletion/append gives every ordinary rank.

## 5. Explicit unconditional free intervals beginning at H=3

Fix any actual off-axis list of widths c_j≥2 with H=sum(c_j−1)≥3, M=product c_j. Let integers B≥A≥10^6(MH+H+1) be arbitrary. Write N=AB, L=A+B−2. Independently choose integer widths C and d in the entire intervals

  N−L≤C≤floor(H N/3),      H L≤d≤(H+1)L.

Then every ordinary rank has expected affine secant dimension in format (A,B,C,d,c1,...,ck). Unlike the prior Gray result this includes, for example, three extra binary axes (H=3), two extra widths 2,3, or one other width 4, and arbitrary growing C upper aspect as H varies. No congruence or constructed-residue requirement.

For the actual core (A,B,C), the elementary independent-last-coordinate proof in the original Gray proof §7 gives genuine ordinary independence for every t≤min(C,N−L). Check the required numerical input and guards as follows.

N/L≥A/2≥500000(MH+H+1). In particular L≤N/1000, N≥1000H, N≥1000MH, and C≥999N/1000. We have

  F0=C+L≥N, L0≥N−1,
  F=C+L+d−1+H≤C+(H+2)L+H≤C+N/10000
      ≤(1001/1000)C,

since (H+2)L/N≤(H+2)/(500000(H+1))<4/10^6 and H/N≤H/(500000(H+1)L)≤2/10^6. Thus d≤(H+1)L≤N/500000≤L0/16, H≤L0/200, MH≤F/20, d≥32, and z=NC/F≥1000N/1001≥100. Using C≤HN/3,

  H z/F=HNC/F²≥3·1000²/1001² >11/4,
  d z/F=dNC/F²≥(3d/H)·1000²/1001²≥3L·1000²/1001²≥16.

Lastly

  N−z=N(L+d+H−1)/F≥ N(H+1)L/F
      ≥ (3000(H+1)/(1001H))L >2L.

As L≥5, ceil(z+5)≤N−L≤C. The true elementary core ordinary lower applies, so all hypotheses hold. No dependence on B/A beyond B≥A. For fixed extras, Q/F³≤dMN/F²≤(H+1)M L/N→0 as A→∞ uniformly in B≥A (because F≥N), beyond the cubic-product criterion. The factors stay physical; no fusion.

The theorem and explicit intervals are conditional on nothing more than the stated actual lower input (which is proven in these intervals). It is not a proof for the excluded small-H or other aspect/width regimes. The original broader-geometry Gray theorem is preserved separately, and peer audit is required before promotion.
