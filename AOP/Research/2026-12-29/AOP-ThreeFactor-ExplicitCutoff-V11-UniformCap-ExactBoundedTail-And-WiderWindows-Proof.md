# V11 explicit sufficient arithmetic cutoff refinements: exact floor error, wider windows, uniform compact cap, actual bounded-h/E gates

30 December 2026. Source AOP-ThreeFactor-ExplicitCandidateB-Standalone-RationalCertificate-V11-ExactBoundedTailCaps.js. Author-side EXACT arithmetic candidate, not a rank classifier by numerical counts, not independently accepted global B_a. Combines prior physically accepted proof dependencies; strict ceiling still inherited PAPER, no Lean. Overrides prior coarse threshold calculations, not proof sources.

## 1. Exact smaller normalized floor error

With oriented B,c, sigma=n+alpha=a c/(B+c), eps_floor=sigma-r/B for true floor r, 
 B eps_floor = a B c/(B+c)-a B c/(B+c+P)+fractional_part(r*) 
              <= a B c P/(B+c)^2+1 <= a P/4+1.
Thus every compact interval evaluator safely uses C=ceil(aP/4)+1 rather than aP+1 in eps_floor enclosure. All earlier exact normalized H,Z,K,E,W,f,QQ and Delta bounds identical. No dependency on balanced sign beyond floor and positive dimensions. Offset rectangle bounds and both-negative integer outside B_ex retain older larger C where appropriate, do not mix these.

## 2. Wider integer/half windows with exact rounded raw stack margin

Choose fixed delta0=1/4 (any 0<delta0<A-1 possible), kstar=ceil(P/(d+1)) for n>=3, kstar=2 n2. eps=min(delta0/(8A),1/[4(kstar+2)]). Positive integer orientation alpha in [0,eps] gives actual s_min=n/A<=c/B<=s_plus=(n+eps)/(A-eps)<n-1 (direct checked rational inequality). At sorted smaller width >=ceil(C/eps) and >=ceil(8AF/delta0), K/c<=alpha+C/c<=2eps<=delta0/(4A), F/c<=delta0/(8A). Set E0=max(ceil(g/(A-1-delta0)),(n+1)(d+1)), H0=ceil(E0/s_min). For h>=H0, E>=h s_min>=E0 gives K/E<=A-delta0. 
   (x+2)K <= (A-delta0)(c+K+F),
   Af - (x+2)K >= delta0*c - (3A-delta0)K - (A-delta0)F
                    > delta0*c/8 >0.
Also x=Q/E>=c/K-1>=1/(2eps)-1>=2(kstar+2)-1, y=z/h>=1/eps-1, so min(x,y)>kstar+1. True c>=2K, z>ceil((n-1)/(d+1)) by explicit width gate and h/B<=eps. Thus exact rounded typed-base theorem from n>=3 or actual n2 degree-one dense residual source (its literal size requirement E>=3(d+1) met). h=0 coefficient theorem unchanged. For fixed nominal integer center choose min eps of its two orientations as code; both exact finite thresholds valid. Negative orientations both-negative integer terminal covered separately.

Absolute-positive half windows may START from eps=1/(8a), not old1/(128a), then rational-halving until exact linked regime/active cone etc interval gate verified. n1 charged conditional holds with f>=4-a and alpha near1/2 (c>=its conservative M ensures f_old>=2). Other orientation checks exact source thresholds in half compiler; bounded residual offset rectangle derivation independent of initial eps, because if neither positive gate applies the actual identity f'=-d0 and floor error bounds give that rectangle. Require B large enough for correctly oriented integer parts (global >=8C, here global C larger one). Windows disjoint as eps<=1/16 vs integer/half center spacing1/2. No inference by continuity of rank at a seam.

## 3. Uniform cap compact certificate algorithm

Replace previous first-nominal-branch selection (which could choose a poorly margined A2Below near a seam) by testing ALL applicable finite branch gates for a fixed uniform M=2^j on each closed dyadic subinterval of compact alpha. If any succeeds, record interval/branch/M. If none, test singleton endpoints and midpoint with every candidate branch at same M; if any singleton fails, reject cap (not rank). Otherwise bisect, with explicit finite depth/list cap fail-closed. After rejection double M. Exact interval enclosure gate ensures actual true ranks for every B>=M at every recorded alpha. A successful returned cover is finite exact arithmetic evidence. No rank inferred from failed cap.

Termination in unbounded conceptual version: earlier actual compact branch overlap proof gives for every alpha a valid strict nominal branch on a neighborhood, with all possible raw conditional regimes inclusive at endpoints (V4 guard). For sufficiently large M its rational interval gate holds on a smaller closed interval. Compact finite subcover supplies one uniform M and dyadic Lebesgue number. All singleton tests must then pass; all sufficiently fine intervals have some branch. tLo/tHi floors may widen exact integer endpoint by1, but strict nominal literal margins and finite grouped t capacities were checked for the whole enclosing integer range. Finite depth/list/max-M guards can fail closed rather than assert coverage; successful explicit execution only is a certificate. New algorithm not a search over tensor shapes or rank minors.

## 4. Exact bounded-h/E finite scalar strip, actual packet-size tightening

For h in 1..H0, require B>=(H0+1)P. Exact bE=h(c+P)+Delta with 0<=Delta<D gives
 ceil(h s_min)<=E< (h+1)s_plus+2.
Enumerate just these integer (h,E) possibilities, no actual b,c sweep or rank computation; code includes floor of strict upper endpoint safely. This is typically narrow as s_plus close to s_min. Fix such h,E,K=E+g. For n,A>=2:
- d>=1 use already accepted multiple literal colors: ell=min(E,d+1), Ls=ceil(P/ell), Dded=h(n+1)Ls, Mres=g-d-1.
- A=2 d=0 use newly independently accepted grouped actual multi-private high roots: qlit=min(n,E+1), Hlabels=h(n+1), m=Hlabels div qlit, rem=Hlabels mod qlit, Dded=m(2n-qlit+2)+rem_term (0 if rem0, n if rem1, 2n-rem+2 otherwise), Mres=g-qlit>0. All source literal quotas sum hF, accepted variable-cap Hall.
Set T0=max(ceil(Dded/h),1+ceil(E/Mres)), wtail_max=(T0+1)E-1, Nmax=ceil[h(wtail_max+F)/E], Tspec_max=(n-1)(Nmax-Dded). These exactly bound actual T0, wtail,Ntail, T_spec with no independent maxima from different h,E cases. Source exact q_bulk, h q_bulk+Ntail<=z follows signed floor. 

Low packets: M0=ceil((n-1)/(d+1))+1, Mmax=2M0-1, Cmax=(n-1)Mmax, Bstar=Mmax+Cmax. Partition z into floor(z/M0) packets of size M0 except last merged remainder≤Mmax. All tail donor packets chosen among SMALL M0 packets, valid if at least one more ordinary packet (the gate below ensures many). This improves old all-tail-excluded flow bound: number of bulk clusters touching any tail packet ≤M0 Ntail, nonprivate reserve capacity after excluding every tail packet ≥(n-1)(z-M0 Ntail), instead of Mmax. All ordinary-packet Hall in prior accepted proof unchanged (ordinary sizes still ≤Mmax). Thus sufficient Qreq=max(Mmax,M0 Nmax+Tspec_max), Preq=Nmax+max(wtail_max,Bstar*(h+E)+1).

Exact lower bounds on oriented B:
- B>=ceil((K+E*(Qreq+T0))/s_min) gives w>=s_min B-K>=E(Qreq+T0), hence q_bulk=floor(w/E)-T0>=Qreq, no extra +1 floor padding.
- B>=h+M0 Preq gives exact legal packet count floor((B-h)/M0)>=Preq, at least required ordinary packets and Ntail small tail packets.
- B>=ceil(((n-1)(h+M0 Nmax)-K)/(n-1-s_plus)) ensures (n-1)(z-M0 Ntail)>=w by w<=s_plus B-K.
- B>=ceil(((2d+1)K-h)/(n-s_plus)) ensures r-w>= (2d+2)K because r=nB+h.
- B>=ceil(2K/s_min) ensures c>=2K.
Add B>=a+Mmax+H0 and B>=(H0+1)P, take max over finite h/E possibilities. All denominators strictly positive by aspect source gate. These are exactly the earlier actual shared-reserve, packet, tail moment/literal, regular-flow sufficient conditions with small packet selection and actual h/E values. No unproved rank model. Even near-square q<=25 uses n=A=a/2>=4,h<=ceil(25a/4)+1,s_min=1,s_plus=51/50; same exact arithmetic.

## 5. Custody

V11 concatenates half V3 exact nearest endpoint and audited n1 direct bound, compact grouped Hall with tightened floor error and uniform cap, V8 actual star-grid/D+2 pool/exact valid-line slack, positive integer widened-window stack and above exact bounded tail scalar gates. All earlier audited geometric sources retain exact conditions, and previous strict PAPER ceiling level is unchanged. Internal requested a7 arithmetic smoke succeeds, substantially reducing conservative threshold; no numeric B value is promoted without independent whole arithmetic DAG approval. No tensor matrix work in V11, no sweeping a=7..160, no remaining-format counts. A7 square and b7,b8 rows are independently accepted mathematical results separately.
