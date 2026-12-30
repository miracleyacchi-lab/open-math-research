# Integrated fixed-core central degree theorem: all noninteger profiles with growing high/low counts

This is an arithmetic and scope corollary of the independently verified grouped no-axis/no-projection-margin full transverse theorem, its upper-slot clarification, and the reserve-seam twin-cycle product-preserving pole theorem. It eliminates the remaining angular reserve restrictions in their common degree range. It does NOT remove the core-degree gate p,q≥max(3,C+1), the degree-sum p+q=M−1, or cover bounded high/low counts. No Lean claim. The cited mathematical inputs must retain their actual shared graph and all physical detector arguments.

## 1. Precise asymptotic statement

Fix a physical product core W, affine tensor dimension M, projective dimension w, and C=w−1. For vector dimensions (W,a,b) let

    r ∈ { floor(Mab/(a+b+C)), ceil(Mab/(a+b+C)) },
    p=floor(r/a), q=floor(r/b),
    h=r−pa, l=a−h, k=r−qb, m=b−k,
    Δ=Mab−r(a+b+C).

Consider any sequence of these actual critical inputs for which

    p+q=M−1, p,q≥max(3,C+1),
    min(h,l,k,m) → infinity.

Then, eventually along the sequence, the actual full tangent sum has rank min(Mab,r(a+b+C)). Consequently a fixed W and any compact set of positive ordered aspect ratios ρ=b/a on which x=M/(1+ρ) is noninteger and floor(x), M−1−floor(x)≥max(3,C+1) has BOTH true critical ranks for all sufficiently large integer a,b with aspect in that set. This includes all central half-fraction and reserve angular seams in that degree gate, and not merely a set of affine or integer-scaled rays.

Proof below is uniform for the finitely many possible p,q (pass to a subsequence for each), and the physical A/B exchange is allowed independently at either critical. The only equal-gap input used below is the already independently accepted fixed-core ≥2-factor fixed-gap theorem; in its domain no W22 defect occurs because M≥7 here.

## 2. Exact degree arithmetic and uniformly growing incidence counts

Set ρ=b/a. Since p≤r/a<p+1 and q≤r/b<q+1, the ratio ρ=(r/a)/(r/b) lies between p/(q+1) and (p+1)/q. Thus ρ lies in a fixed positive compact interval. Also, r≥pa,qb implies

    r ≥ (pq/(p+q))(a+b) ≥ 3(a+b)/2.

Here C≥2: C≤1 means w≤2 and hence the physical product has M≤4, incompatible with p+q=M−1≥6. Thus at both critical signs, eventually

    lm−hk = rC+Δ > 0,

since Δ > −(a+b+C) at the ceiling. In particular the exact orientation condition of the grouped theorem is met.

Write e_r=r−Mab/(a+b+C), |e_r|<1 (or zero). Using p+q+1=M gives the exact bounded correction

    k−ρl=(1+ρ)r−Mb
       = −Mb C/(a+b+C)+(1+ρ)e_r = O_W(1),
    m−ρh=−(k−ρl) = O_W(1).

For the no-LL profile define E=r−lp−mq. Then

    E=h(p+1)−mq=k(q+1)−lp,
    k−E=pl−qk=l(p−qρ)+O_W(1),
    h−E=qm−ph=h(qρ−p)+O_W(1).

All asymptotic errors here are bounded uniformly in the exact degree gate; there is no ignored rounding term proportional to a or b.

The HH count E tends to infinity. Indeed put v=r/a=p+h/a. Since r/b=v/ρ and (1+ρ)r/a=Mρ+O_W(1/a), we obtain

    p+1−qρ = M(1−h/a)/(q+1−h/a)+O_W(1/a).

Equivalently derive directly from r/a+r/b=M+O_W(1/a) and ρ=v/(r/b); the denominator is at least q≥3. Hence

    E= h(p+1−qρ)+O_W(1)
      = M h l/[a(q+1−h/a)] + O_W(1).

Because h+l=a, the factor hl/a≥min(h,l)/2 grows without bound. This also explicitly shows E>0 in the intended sequence. The ordinary HL-only row count floor((mq−I_s)/(p+1)) tends to infinity, the available HH-only count grows with E after subtracting fixed private and mixed owners, and all high/low vertices needed for any bounded private choices exist.

## 3. Uniform packing and exact hole inequality, in EITHER physical orientation

The grouped full proof needs the literal ordinary packing-hole bound H_gap≤(q−1)V_s≤ed, with d=pC, e=qC, V_s=p C². We prove it asymptotically uniformly, even when the physical choice has p<q.

First the following actual inequality eventually holds:

    E ≤ (M/p)m.

It is equivalent (multiply p and use E=(p+1)h−qm) to p h≤(q+1)m, and in turn to

    Mr ≤ p²a+(q+1)²b.

Indeed

    p²a+(q+1)²b−Mr
      = (pa−(q+1)b)²/(a+b)
        + M²ab C/[(a+b)(a+b+C)] − M e_r.

Because ρ stays in [p/(q+1),(p+1)/q] and p,q≥3, the second positive term dominates M eventually. For clarity, M ab/(a+b)² at the first endpoint is p(q+1)/M, at the second endpoint (p+1)q/M, and this function has its minimum on that interval at an endpoint. Both values are at least 3/2 because p,q≥3. Multiplication by C≥2 and the factor (a+b)/(a+b+C)→1 gives M ab C/[(a+b)(a+b+C)]>1. This proves the inequality at the true upper as well as lower.

The fixed exceptional count E_exc is at least p I_s+(p+1)J_s, where I_s=p q C² and J_s=pC. (If special all-HH columns are additionally used for the reserve seam, it is only larger.) Let D=C(p+1), g_max=floor((m−d)/D), h_gap=m−d−D g_max∈[0,D−1], h0=(E−E_exc)/(p+1). For large m, g_max>0. The displayed lower bound on E_exc gives

    E_exc ≥ p² q C² ≥ (M/p)(d+h_gap).

For example d+h_gap<C(2p+1), so RHS<M C(2+1/p); whereas p²qC≥2p²q≥(2+1/p)(p+q+1) for p,q≥3 (increasing in p and q, with the smallest case p=q=3 already strict). Therefore

    h0/g_max = C(E−E_exc)/(m−d−h_gap) ≤ CM/p,
    R=ceil(h0/g_max) ≤ ceil(CM/p),
    H_gap=(R−1)h_gap ≤ (ceil(CM/p)−1)(C(p+1)−1).

For p,q≥4 this is strictly less than C² M(p+1)/p ≤(q−1)p C². The last inequality is p²(q−1)≥(p+1)(p+q+1), true at p=q=4 and increasing: its difference is p²(q−2)−p(q+2)−(q+1), which grows in either p or q for p,q≥4. Thus the required hole bound holds in either physical orientation.

If one of p,q is 3, then C≤2; a physical product of projective dimension w=C+1≤3 has M≤8 (since d≤2^(d−1) for every factor dimension d). Here M≥7 and p+q=M−1, so the only physical shape is W=(2,2,2), M=8,C=2, with (p,q)=(3,4) or (4,3). For (3,4), the displayed bound is 5·7=35≤(4−1)3·4=36. For (4,3), it is 3·9=27≤(3−1)4·4=32. (M=7 is prime, forcing a single factor dimension 7 and w=6, impossible.) This exhausts the cases. In all cases (q−1)V_s<ed automatically. Thus ordinary hole placement and all reserve-row counts admit a fixed bound independent of a,b, even if the finer degree fractions approach an endpoint.

## 4. Other graph feasibility margins grow uniformly

For the grouped graph let all its private/ALT/exception selections be made exactly as in the audited proof; their counts and R above are bounded by constants depending on W,p,q. The explicit ordinary LH residual connectivity condition is

    L_res p ≥ L_res+(k−J_s)−1,  L_res=l−e−N_res.

Its margin is (p−1)l−k−O_W(1)=(p−1−ρ)l−O_W(1), growing because ρ≤(p+1)/q<p−1 when p,q≥3. The simple degree capacities p≤k−J_s, L_res≥q+1 and all positive remaining high-col degrees hold eventually. The ordinary HL residual graph has near-full rows of degree p+1 plus at most two mixed rows outside ALT; n=mq/(p+1)+O_W(1). Its edge-versus-vertex connectivity margin is

    q(m−V_s) − [(m−V_s)+(n+O_W(1))]
      = (q−1−q/(p+1))m−O_W(1) → infinity.

Its simple degree capacities and the safe mixed exclusions also hold. The fixed number of twin cols and their fixed planted q rows per pair in the seam version change only bounded counts; after removing the twins, remaining chosen HL-only rows have positive residual degree p−1≥2 and all other pure rows degree p+1. The cyclic/two-switch proof and positive edge margin from the audited twin source apply. All required fresh rows and cols are available because min(h,l,k,m) grows, and the full-rectangle virtual projection capacities after consuming finitely many row/col slots grow as well: its ordinary row and col sizes are l−O_W(1),m−O_W(1). No signed projection margin is invoked here for the grouped no-margin theorem.

For ordinary grouped graph, reserve neighbors need k−E≥p N_res. Choose once a fixed N_res upper bound for each of the two possible orientations from the explicit theorem (private/ALT and exception counts plus R). Whenever either k−E or h−E exceeds its corresponding required bound, execute the entire grouped theorem in that physical orientation with its NO projection-margin addendum and upper-slot clarification. All the other gates were checked above. In particular the chosen orientation need not be the original a≤b.

## 5. Remaining seam profiles and exact physical treatment

The remaining profiles have BOTH reserve differences below their fixed thresholds (upper bounded). Suppose infinitely many such profiles. Since l,h grow, the exact expressions in §2 imply p−qρ→0 along them: a definite positive difference would make k−E→+infinity and a definite negative one h−E→+infinity. Thus ρ→p/q. The corresponding degree fractions satisfy

    h/a → p/(M−1),  l/a → q/(M−1),
    k/b → q/(M−1),  m/b → p/(M−1),

as follows from r/a=Mρ/(1+ρ)+o(1). All four counts here have positive linear margins. Again using §2 and the two reserve upper bounds gives |p−qρ|=O_W(1/a), because now h,l are positive uniform multiples of a. In particular BOTH E−k and E−h are bounded (not merely above).

If p≠q, physically exchange axes if necessary to ensure p>q and ρ→p/q>1. Then m−h=(ρ−1)h+O_W(1) has positive linear margin. This is precisely the finite-forbidden full-row projection regime required by the independently verified reserve-seam twin-cycle pole closure. Since E−k is bounded, choose its fixed T all-HH special highcols sufficiently large so k−E+qT≥p N_res. Its reserve count bound can be chosen independent of T: all additional all-HH owners and their ordinary neighboring HH owners use the same q+1 full reserve palette, while the ordinary packing R bound from §3 is unchanged or decreases. The special counts themselves are finite for that chosen T; all fresh twin target/aux lowcols, HL-only rows, exceptional HH-only rows and connected residual graph inequalities are available by §§2,4. The twin theorem's literal HH assignment inequalities E≥J_s+(q+1)T and 0≤E−J_s−(q+1)T≤k−J_s−T hold eventually, the second upper inequality being exactly E−k≤qT. The fixed finite target-coordinate procedure uses the positive margin m−h, all other widths large, and actual independent product-preserving twin controls. Therefore both true criticals follow from that accepted theorem.

If p=q, then |p−qρ|=O_W(1/a) implies |b−a|=O_W(1). Hence only finitely many fixed gap integers occur. The previously accepted fixed-core quadratic-window/all-fixed-gap theorem gives both true adjacent ranks for every sufficiently large a and each of these finitely many gaps (physically swap if needed). Its W22 exception cannot occur because p,q≥3. Its requirement of ≥2 actual core factors follows here: a one-factor W would have C=M−2, and p,q≥C+1=M−1 is incompatible with p+q=M−1 for M≥7. There is no need to force the finite-forbidden twin seam method at equal axes.

This exhausts every sufficiently large input in the stated growing-count sequences. For each prior determinant/rank-open argument one still uses the accepted actual graph construction, product map, physical tangent deformations and normalized curve-only matrix, not independent abstract owner labels. By deleting whole owners from the independent floor and appending from the full ceiling, all ranks of each covered format have expected dimensions.

## 6. Limitations

This is a genuine central angular coverage result, including near-integer approach when all four counts grow (not when some stay bounded). It leaves degree sum M−2, bounded high/low counts, the low-degree gate p<C+1 or q<C+1, and non-comparable/growing-core regimes. The required width threshold is only asserted eventually; it is not a claimed explicit uniform all-W constant. In particular no general AOP claim or Lean acceptance.
