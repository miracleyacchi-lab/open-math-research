# Growing-gap uniform extension: a >= K_W (delta+1)^3 for one large factor and remaining degree >=26

This is a quantitative uniformity strengthening of the earlier mathematical all-fixed-gap result, not global AOP. Fix a small product W with ell>=2, dimensions d_i>=2, SOME selected d0>=27 and remaining total w_H>=26. Write M=dim W,w=sum(d_i-1). There exists a finite constant K_W (depending only on W and the explicit audited sources) such that for every integer delta>=0 and every a satisfying
 a >= K_W (delta+1)^3,
both true critical ranks of (W,a,a+delta) are nondefective, hence all ranks. In particular any integer delta(a)=o(a^(1/3)) eventually lies in the proved region (as well as fixed delta). The novelty here is uniformity in growing delta; no power above the cubic window claimed. The argument uses actual H-coordinate mixed witnesses and exact partition arithmetic, no repeat of expensive finite computations. All source theorem audit gates as in One-Large-Factor-And-Degree-26-AllFixedGaps.md.

Below all constants in O(), lower bounds c>0 and thresholds depend ONLY on the fixed small W (and on finitely many possible single-factor-removal child tuples), not on delta,a,n. Set Hscale=delta+1. We may absorb all bounded delta (especially low and perfect gaps) into one K_W because for delta<=w there are finitely many fixed-gap results. Thus restrict to high delta>=w; g=delta-w+1 satisfies Hscale/(w+1)<=g<=Hscale, C=delta+w-1=O(Hscale). The stable critical offsets h=qg/2 if even M=2q, or h=Mg/4 if odd, are between positive constants times Hscale. All true ratio corrections are positive of the form h C/(2a+C)=O(Hscale^2/a). For a>=K_W Hscale^3 with K_W sufficiently large this is <1/4, hence every exact parity floor/ceil formula of previous source applies simultaneously, even as delta grows.

## 1. Uniform actual high mixed base at n >= K0 Hscale^2

The selected threefactor true-floor source (d0,n,n+delta) has EXACT hypotheses d0>=7,t=delta-d0+2>=26,n>=400d0,n>delta; these hold uniformly at n>=K0 Hscale^2, since delta>=w>=d0+25. No asymptotic child-source threshold beyond these guards. Its ratio is
 d0 n(n+delta)/(2n+C0)=v0+h0-h0 C0/(2n+C0),
 v0=d0 n/2, C0=delta+d0-2, h0=d0(g+w_H)/4.
Here h0,C0=O(Hscale); take K0 sufficiently large so correction <1/4 uniformly. Since v0+h0 quarter-integral, its true floor >=v0+h0-1 at every such n.

Actual mixed-base proofs:
- Even W one-surplus and multi-surplus (s<=floor(q/2) constant): allocate full marks across H words as before, with Delta_v bounded by s/P+1=O(1), A-fiber counts alpha_v<=d0g/4-s/P+1. The exact required true child full count s_v+alpha_v<=v0+d0g/4+2<=v0+h0-1 by d0w_H>=12. Replace some actual full tangents by A-fibers, then add actual neighboring pure radials. The room lower bound in MultiSurplus-Upper-Remainder-Conditional.md is
 (d0 g/4-s/P-3)n -(s/P+1)(C0+w_H).
 Since s<=floor(h/2), leading coefficient >=d0g/8-3>=27/8-3>0 uniformly, and bounded constant term O(Hscale). Thus n>=K0 Hscale^2 suffices. For one-surplus either alpha=m-1,m, earlier room coefficient d0g/4-3>0 stronger, same conclusion. All rank opens actual and simultaneous as before.
- Odd W both parity one- and half-surplus bases (all alpha used in higher-gap lower/upper splits): the exact all-parity H-coordinate proof has |Delta_v|<=1 and alpha_v<=d0g/4+2. Same true child floor bound and d0 w_H>=16 imply needed child tangents independent, then weaken to actual A-fibers. Its radial-room coefficient >=d0g/4-4 >=27/4-4>0, constant O(Hscale). Thus this too is supplied uniformly for n>=K0 Hscale^2 for both parities.

These statements use the same actual marks and exact rank-open witnesses as previous proofs. Their only former sufficiently-large-n conditions were the explicit selected threefactor scope/correction and displayed radial-room inequality, now uniform. For an eligible child W' after removing an odd small factor in the even-M q-odd integer-h upper argument, the SAME delta remains >=original w>=d0+25 for the surviving large selected d0; g'=g+d_removed-1 and w_H'>=1, so d0w_H'>=27 and all above one-surplus bounds still apply, with K0 enlarged for the finitely many possible child choices. If only one large small dimension remains, use the exact threefactor source directly at a>=K_W Hscale^3. No new target-gap hypothesis.

## 2. Uniform parent block sizes and strict sign

For even W lower split m=ceil h-1 balanced A blocks, m=Theta(Hscale), n_i=a/m+O(1). Exact final mixed room is (qg-m)n_i-a-C; since qg-2m>=1, this is >=a/m-O(Hscale) and positive with our threshold. If upper h noninteger, m+1 blocks, H_b=m+1, qg=2H_b-1, final room (qg-H_b)n_i-a-C<=-a/H_b+O(Hscale), hence negative. All n_i>=c a/Hscale-O(1)>=K0 Hscale^2 for sufficiently large K_W, and the actual axial transfers reach precisely required independent/full ranks. No extrapolated rank.

For odd W high even/odd splitting with deficit/surplus as in accepted all-parity synthesis, each individual e_i is 1 or 1/2, total surplus E=Theta(Hscale), number of blocks O(Hscale). Ideal sizes n_i^*=a e_i/E. Choose the prescribed parities by rounding each even block to within 2 of its ideal, and assign remaining dimension to the last block (odd in odd-width case, even in even-width case). Its rounding error is O(Hscale), all other errors <=2. Thus uniformly n_i>=c a/Hscale-O(Hscale)>=K0 Hscale^2, and also a-n_i nonnegative as required (number of blocks >=2). In every STRICT case |h-E|>=1/4, and exact final mixed expected room is
 (2h-E)n_i-e_i(a+C)
 = 2 e_i(h-E)a/E -e_i C +(2h-E)(n_i-n_i^*).
The first term has required sign and magnitude >= c a/Hscale. Other terms bounded by O(Hscale^2) (indeed C=O(Hscale), last factor O(Hscale)*O(Hscale)). Taking a>=K_W Hscale^3 with K_W large gives required sign uniformly. The actual paired and single-step order, all required alpha's, positivity and full-to-independent transitions exactly as audited. In this range all parent block bases are genuine and their rank signs realized physically.

## 3. Equal-capacity cases

Even W integer h with q even: S=min(q/2,floor(h/2)) as in accepted multi-surplus proof; partition h into k bounded-s constants, k<=C+1. The arithmetic chooses n_i<=floor[s_i(a+C)/h] with sum a, reducing at most C total from floors. Every n_i>=a/h-1-C>=c a/Hscale-O(Hscale)>=K0 Hscale^2 uniformly. Thus actual mixed bases, axial transfers and final nonpositive room hold without any strict-sign margin. These are the same exact capacities; S fixed-bounded and k can grow with delta.

Even W integer h,q odd: g even; eligible odd-factor singleton split same as previous one-large-factor proof. Its child true lower from section1 + lower block split above is uniform at a>=K_W Hscale^3, or actual single-child true floor exact source. Parent assigned t=R/d lies below child's critical ratio for large K_W because limiting offset margin q'(d-1)/2>=1 and positive correction O(Hscale^2/a)<1/4. Same actual neighboring radials fill.

Odd W equal-capacity high upper: R multiple M, split ALL H small factors into actual singleton coordinate words. Assign t=R/P to each; selected actual threefactor floor at (d0,a,a+delta) exceeds this t by stable offset d0w_H/4>=1 and correction O(Hscale^2/a)<1/4. As before exactly w_H t actual neighboring radial lines fit/fill by scaled parent upper. Nonempty opens meet. No new child source.

## 4. Scope

Choose K_W simultaneously greater than the finitely many constants required above and thresholds for the finitely many low/perfect/bounded delta (already audited/supplied). For high all inequalities were quantitative with coefficients depending only on fixed W and no hidden fixed-delta limit. Hence one uniform cubic window as stated. This does NOT cover freely varying W, delta growing faster than cubic-root, or every a,delta. No Lean verification, no claim of global AOP or literature novelty.
