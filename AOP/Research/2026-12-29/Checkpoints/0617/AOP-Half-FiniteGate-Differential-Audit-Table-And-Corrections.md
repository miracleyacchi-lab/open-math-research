# Half finite gates: source-by-source differential audit table and one explicit extra guard

This self-audit is for parent review of AOP-ThreeFactor-HalfTerminal-ExplicitFiniteGates-N3Negative-N1-N2Tiny-And-Positive.md and AOP-ThreeFactor-HalfTerminal-N2-Positive-Opposite-LargeRoom-ExplicitFiniteGates.md. All bounds below derived independently of "eventually" signs; they are sufficient arithmetic implications of already accepted rank lemmas. No new geometric family, no numeric B_a.

**Mandatory clarification C (clustered one-pole):** require additionally h(n+1)≥3E, ensuring actual Fourier exponent rate β≥3 when the accepted cluster-local start proof uses the actual rate rather than synthetic t/P. Existing t≥3P alone could include cases where this actual rate is smaller due to Δ; separated half ρ>2 makes the extra affine inequality automatic eventually. Keep exact original t≥3P, E≥F and cluster gates. In positive dual-arrow branch use K>Af as conservative (rather than equality) if avoiding all-long boundary review. No other change found in the differential on reread.

## A. Negative n≥3, exact dual / low / high comparisons

| Original source inequality / structural projection | Replacement sufficient implication |
| --- | --- |
| WeightedNegative partial §2: Gap=δ(h−K+D'−C')+k(D'−C'+s)+δ², δ≥sk/K, C'=m'/q0, D'=m'−h | On all m'≥m_min=z−p_H−p_L, m'(1−1/q0)>K guarantees δ coeff>0; L'=m_min(1−1/q0)−h. Then Gap≥k[s h/K+(1+s/K)L']>0. q0≥2,m_min≥q0 needed for averaging. Replace reciprocal by b0/(K−2s−b0), stronger. |
| WeightedNegative partial §2 generic deletion injectivity canonical opposite chains | d=h−z+q>0, z−q≥1, ceil((z−q)/d)≤floor(w/s) gives independent inputs on remaining donors, right wide lengths floor/ceil and left tall lengths floor/ceil compatible. q any constant large enough; q=max(1,d0+4as+1) yields d≥4as+1. Strong rational check (z−q)/d+1≤w/s−1 implies exact ceil/floor inequality. |
| Negative full §1 final complement K_J dimension | hF+Δ≥p_H R* makes every K_Jdim≥g1 z. All complement onto plus projection injectivity above gives p_H final projection. |
| Low missing original D≤g1 m−c_L r−k max(0,m−1−l)+s r, also trivial D≤g1m−c_L r; rank≥max(p_L l,K_Jdim−qk) | m≤m_L=p_L+2: choose p_L outside support since |J|≥z−p_H≥p_L+m_L; determinant rank≤m−1 gives codim≥R*−m_L+1>(g1+s)m_L, impossible. |J| counted after complement only. |
| Same, m>m_L, l≤1 | k≥R*−1, m−1−l≥m−2, m/(m−2)≤3; R*−1>3(g1+s) makes D<0. Thus l≥2. |
| Same, k≥K_L=ceil(g1 max(1,s/c_L)) | Original exact coefficient-budget split t'=m−1−l. If nonpositive or c_L r≥g1 max(0,t'), D≤g1(l+1)≤p_L l. Else k−(s−c_L)_+ g1/c_L≥g1 gives same. No further size requirement. |
| Same, 1≤k<K_L | If m≤z−ceil(qk/g1) or c_L r≥qk then trivial D≤g1 z−qk. Else m−1−l≥z−ceil(qK_L/g1)−R*, r<qk/c_L. Gate z−R*−ceil(qK_L/g1)≥q+s q/c_L gives k(m−1−l)−s r≥qk, determinant bound wins. k0 trivial. |
| High full §3 D≤Fm−L z0−c_H r−k max(0,m−z0−l)+s r, AND trivial, source fullspark Σz0≤(n−1)m | h≤2z gives mean≤2(n−1), ≥z/2 good z0≤4(n−1)=C0. z/2≥max(p_H,q) gives parameter rank ≥max(p_H l,Dfin−qk). |
| Same small support m≤m_H | z−(n−1)m_H≥p_H zero-free donors; R*−m_H+1>(F+s)m_H excludes rank≤m−1 for each. |
| Same large support, l<Lmin | m>m_H=2(C0+Lmin+1) ⇒ m−z0−l≥m/2. k≥R*−Lmin, gate >2(F+s) makes D<0. Hence p_H l≥F l+(F−L)C0 by exact Lmin definition. |
| Same high large k≥K_H | Original exact cost split on t'=m−z0−l, if c_H r≥F t' or t'≤0 gives trivial; otherwise k−(s−c_H)_+F/c_H≥F gives D≤F l+(F−L)z0≤p_H l. |
| Same k bounded 1≤k<K_H | If m≤h−ceil(qk/F) or Lz0+c_H r≥qk trivial D≤hF−qk. Else m−z0−l≥h−ceil(qK_H/F)−C0−R*, r<qk/c_H; gate ≥q+s q/c_H ensures determinant loss≥qk. k0 trivial. |

Every "m,l,k" is actual integer rank or support in the accepted source. Counts are affine parameter dimension bounds on nonzero homogeneous coefficient tuples, subtract1 projectively exactly source. No need test infinitely many rank strata individually now.

## B. Positive n2 and opposite negative Hermite baseline

Original positive dual Gap with δ=s0−k:
- δ≥0: h>K and L'=m_min(1−1/q0)−h>f give Gap>0 (s0>0).
- δ=−u<0, u≤f, G=k f−uK−u²≥0 ⇒ k≥uK/f. Then Gap=(D'−C'−f)k−u(h−K+D'−C')+u² ≥u[(D'−C')(K−f)/f−h]+u²>0 by L'(K−f)>fh (K>f). This is direct finite version of earlier limit comparison. q=D_A projection via one-product remaining h donors.
- Opposite negative same weighted Gap as A with m_min=m0−3, q0=floor((K−2s)/b0). h−K+L'>0 and s h/K+(1+s/K)L'>0. Delete q first donors (last retained), canonical integer condition uses z_A−q and h−z_A+q. Low missing row counts m0 replace z, g1=2,c_L=1,K_L=max(2,2s). Exact low gates R*−4>5(2+s), R*−1>3(2+s), m0−R*−ceil(qK_L/2)≥q+s q, m0≥q+3,≥8. Same original proof as A, no p_H deletion here. 
- Scalar Hermite caps: 3h/(E or Rv) ≤2A−3 ensures maximum ceiling exponent ≤same integer, and 2(t+1)≤(g−1)(2A−3) actual distinguished coordinate row count; anchor row free. Actual pole arrays and finite polynomial deformation not asymptotic multiplicity claim.

Opposite visible local minrank (§2 of new N2 gates) differential: original D_aff≤Fm−L z_j−k_j(m−z_j−l_j)_+ for s_tr=0 and Σ z≤m. For m≤Rv/2, l_j≥m−z_j−2Fm/Rv; for all m, l_j≥min(Rv,m−z_j)−√Fh. Substitution gives exact inequalities:
1. D_D−1−F≥2D_DF/Rv small m.
2. (D_D−1−F)Rv/2>D_D√Fh middling m≤Rv.
3. (F/2−3/2)Rv>D_D√Fh for Rv<m≤1.5Rv, Dloss≤Σz≤1.5Rv and h≥2Rv.
4. Fη Rv>D_D√Fh for 1.5Rv<m≤2Rv, Dloss≤2Z,L>2,h≥(2+η)Rv.
5. For m>2Rv at most one Dloss term. F(h−m)+(L−1)Z≤D_D√Fh necessary failure. If sum root-error terms D_D√Fh(1/F+1/(L−1))≤η Rv then m−z_j−l_j≥Rv all j. kmax penalty ≥Rv kmax≥D_D kmax (Rv≥D_D), yields D_aff−R≤Γ exact. No hidden integrality/subsequence required.

## C. n2 tiny room positive d0, affine finite saturation proof

Original tiny-room §2 gives D_aff≤α m+(rbar)m+Cint, α=F−v>0, Cint=v(3+v), and (E−l_j)(m−z0_j−l_j)_+≤C1 m, C1=F+v. Original §3 gives R≥z rbar+d0 dbar =hF+Δ−S_c−d0 kbar. Exact Σ z0≤3m and z≥h. Replacements:
- m≤m1 chosen from explicit constants. If any internal coefficient nonzero, R≥z−27 (degree≤3 rational unisolvence with ≥10 cluster types). z−27≥Fm1 sufficient. Else at least z−3m1≥d0 sources z0=0, l=m forced by E>(F+v+1)m1. Then R≥d0m>αm≥D_aff.
- m1<m≤w/2: dbar≥m−3−v−C1 by full rank bound and z0 avg≤3. R−D≥(d0−α)m−d0(3+v+C1)−Cint≥positive by m1.
- All m: x_j=min(m,w)−d_j, (E−l_j)≥x_j and m−z0−l_j≥x_j−z0−v. Thus x_j≤z0+v+√C1h, dbar≥min(m,w)−T. For w/2<m≤w the explicit (d0−α)w/2>d0T+Cint wins. For w<m≤h−w/4 use d0w=hα+Δ−d0v and αw/4>d0(v+T)+Cint. Failure only m>h−w/4, h≥2w,w≥4v ⇒ m−E≥w/2.
- Good donors z0≤(m−E)/2: k_j≤2C1m/(m−E)≤4aC1. Others count≤12a by total z0≤3m, threshold≥w/4, m≤h≤aw. kbar≤Ck=4aC1+12a since z≥w. Failure then h−m≤M via exact d0w, as source.
- S_c=0: at least half donors z0≤6 (average≤3); if d0 such fully effective d_j=w then R=full Dfin. Otherwise one good donor k_j≥1, penalty ≥m−6−E≥w/3. If r_single≥w/(6v), trivial loss≥c0w/(6v); else penalty less v r≥w/6. Either ≥min(1/8,c0/(8v))w; exceeds d0 Ck by gate.
- 0<S_c≤w/4: pick deficient donor. If z0>m/2, loss L z0≥m/2, else internal penalty ≥m/2−v because c_j≥1 and r_j≤v. Hence D_aff≤hF−m/2+v. R≥hF+Δ−w/4−d0Ck, wins as h−M≥w and w/4>v+d0Ck.
- S_c>w/4: cbar=S_c/z≥1/(8a) since z≤2aw. Positive deficiency set above threshold max(1,cbar−1/4) has fraction≥ξ=1/(8av): if cbar−1/4≥1 average≤(cbar−1/4)(1−p)+v p gives p≥1/(4v); otherwise all positive c≥1 qualify (integer ranks) and p≥cbar/v. At least ξ z/2 with z0≤Z0=ceil(6/ξ), since #violating≤3z/Z0≤ξz/2. If ξz/2>3 choose two in distinct ≤3-size clusters; both positive, c1≥cbar−1/4. Original actual joint two-source lemma yields D_aff≤Fm−Lz0_1−b−c1(m−z0_1−r1)_+−c2(m−b−r2)_+, with c2≥1, b+c2(... )_+≥m−r2. Thus loss≥(c1+1)m−v(Z0+v)−v. R−D≥3m/4−v(z−m)−Cpair−d0Ck ≥3(h−M)/4−v(d0+M)−Cpair−d0Ck>0. This exactly replaces subsequence frequency extraction; no assertion that distinct-cluster scalar coefficients independent beyond original already verified conditional kernel argument.

For d0=0,v>F original internal-only dimension bound immediately gives R−D≥(v−F)m−Cint (z=h≥m); m>ceil(Cint/(v−F)) sufficient. Small m same uniform unisolvence or zero-free source; exact gates as previous. v=F perfect inherited ceiling.

## D. Rounding & other finite gates

f0 / s≤g weighted cluster midpoint counts: weights≥8, each allowed r_i interval same parity and at least length2; sum midpoint margin≥w, round desired U3 with required parity error≤1 ⇒ total target error≤g'<w. U3≥w/g'−1, U2≥(3w/g'−3)/2 since midpoint≤Σweight/3−w. w≥g'(D_h+2) suffices both cluster capacities. Small holes with at most sD_h triple incidences distinct donors, m0−2sD_h≥2n+1 leaves partners/odd cluster; positive ordinary demand count≥(g'm0−sD_h)/D_h≥g'(D_h−1) yields Hall for m<D_h, large subsets by totals. Add guard h(n+1)≥3E as above. 
n1 direct line finite table in previous note follows exactly the three rank bounds, no hidden zero coefficient case. n1 opposite arrow all capacity ceil matching and q_sel selected eval checked with exact affine stronger gates. n1 s=g−1 omission min/max, q−4 bound and invisible Δ pay source arithmetic exactly.
Shared-bottom good prefix conflict swap: slot degree≤(2P−1)ceilβ−1; exclude (s0−1)deg for first group, s0 deg for groups of x neighbors, and s0 original. Same-type ≥h slots gives explicit h>(2s0−1)(2P−1)ceilβ+s0; this is exact finite replacement of prior O(1) conflicts. v≥F uses no good exponent assignment, only h≥2. 
Positive dual arrow finite no-per-chain rounding addendum PASS uses D_max(C+F)≤E and exact pair counts, with (A−n)(n+1) D_min≥C sufficient. Capacity true Δ≥ e0(C+F) by linear Δ; selected count≤3K/P. No finite hidden genericity threshold beyond source polynomial determinant openness (valid for each finite matrix of indicated dimensions).

All explicit thresholds should use strict polynomial inequalities conservatively, and check nonzero denominator sign before multiplying. Exact rational compiler for affine K gates is separate executable note; do not label any numeric output as final global B_a until compact interval and prior sources integrated.
