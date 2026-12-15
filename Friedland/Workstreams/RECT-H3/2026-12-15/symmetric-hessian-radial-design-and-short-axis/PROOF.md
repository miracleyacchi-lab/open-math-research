# G58 — symmetric Hessian exclusion on three long-axis bands

## Theorem
In strict rectangular H3 let L=a+b−2, r=ceil(abc/(L+c)), E=ab−r and Q=E/L. The true ordinary tangent matrix has full rank abc in any of the following bands:

| band | third-axis bound | defect ratio |
|---|---|---|
| I | ac≥19b² | Q≥2 |
| II | ac≥15b² | Q≥3 |
| III | ac≥13b² | Q≥5 |

There is no separate minimum a, aspect restriction, parity hypothesis, or restriction on either kind of Gale rank. This gives the specified integer-grid H3 statement in the bands, not in all parameters. Compared with G57 it uses the full symmetric mixed Hessian span rather than a rectangular portion.

## 1. Inputs
Use N=ab, X=b/a≥1, Y=Q−1, σ=rL−cE, m a generic contact-plane dimension, H the dimension of the sum of those planes, projection dimensions n₁,n₂, j the restricted Hessian rank, and d=E−L. The pinned contact movement and vertical inequalities, with D=H, give H≤r m/(c−L) and
  d−H+m+j≥(1−2L/c)Y(L−m).
Here c>2L in every band; hence at p=c the generic s>1, allowing D=H in the full-support mixed Hessian test. Genuine left relations give m≥1, and L−m>0 (otherwise w=j=0 and all forms of P are singular at all generic marked pairs, impossible).

For a generic M-plane in J_i, put p₁=min(M,n₁), p₂=min(M,n₂), g=p₁+p₂−M. Its full symmetric mixed Hessian span has exact dimension μ=p₁p₂−g(g−1)/2, as in G56 §D. To use this also at p=c, apply the fixed-Hessian lemma of MIXED_HESSIAN: Z_i annihilates all of J_i×J_i; replacing the rectangle by this whole symmetric span uses one Grassmann plane of dimension M. The own-pair quotient incidence is that of G56 §D with dimension penalty M(L−m). Consequently
  e(d−H+m+j)≤M(L−m) whenever 1≤e≤μ−H+m+j
and the old-pair auxiliary differential is onto at rank e. This explicitly uses the maximal-p case of the fixed-Hessian lemma only when s>1.

For small contact use the unequal-size plane test of G57: let e=ceil(ξa), T=H+e, t=ceil(T/m), and choose t planes of sizes m except the last, of size x∈[1,m]. If t+m≤a and the auxiliary differential is onto at e, then
  e(E−H−L+m)≤H(L−m)+m²/4.              (S)
It uses actual radial quotient relations; the rounding penalty is x(m−x)≤m²/4.

## 2. Numeric inputs and marked auxiliary cutoff
Let C denote the coefficient (19,15,13), q₀ the minimum Q, and A₀=Cq₀. Since Q≤a/(CX), we have a≥A₀X, L≤2Xa, c≥CX²a, and r≥CN/(C+2). In rows I,II,III choose exact rationals
 (C,q₀,h,γ,ξ,u₀) =
 (19,2,1.126,.189,.691,.287),
 (15,3,1.159,.213,.656,.328),
 (13,5,1.185,.223,.6348,.388).
Then H≤(1+(h−1)/X)Qm≤hQm. Indeed σ/(cE)<(1+2/C)/[q₀(2A₀−2)X], and
  (h−1)−2/C−(h−1)·2/C ≥ (1+2/C)/(q₀(2A₀−2)).
Expand the two factors in X and use X≥1, then r/c=Q+σ/(cL). The fractional pure-arm factor is at most 1+γ/X because γ−(2/A₀)(1+γ)≥h−1. Hence n₁/m,n₂/m≥p(X), where
  p(X)=(1−γ−1/(A₀X))/(1+X),  p₀=p(1)=(1−γ−1/A₀)/2.
For the first projection use m−n₁≤(1+γ/X)(b−1)m/L and (a−1)−(γ/X)(b−1)≥(1−γ)a−1. For the other, transpose and use X−γ/X≥1−γ. The function satisfies p(X)≤p₀, Xp(X)≥p₀, and 0<p₀<1/2. Also n₁+n₂≥m.

For the auxiliary calls let R=r−t with t≤a in sizes a,b, or R=r−1 in sizes a−1,b−1. The least possible marked rank K is the least feasible k with k(L'−k)≥R, where L' is the sum of the two auxiliary sizes minus 2. This follows after imposing singularity at its own pair and the R−1 remaining generic radial cuts. Using L'≤a+b−2, ranks k≤ξa have k(L'−k)≤ξa(a+b−2−ξa); the quadratic bound is increasing up to this cutoff. Further
  ξa(a+b−ξa) ≤ N[1−(1−ξ)²] < CN/(C+2).
Subtracting 2ξa (>a) shows R>ξa(L'−ξa), so K>ξa, or the cutoff is empty. Also L'≤2Xa≤(2/A₀)a²<ξ²a². G56–G57's conditioned test gives auxiliary surjectivity for e≤K−1 and also for e=K when K²+K>L'. In particular it applies for every e≤ceil(ξa). Using the **marked** cutoff here, not the bound for arbitrary bilinear forms vanishing at the old radials, is essential.

## 3. Small contact
Write u=m/a and assume 0<u<u₀. In (S) the coefficient of e is positive. Subtract the right side from the left, divide by aE, and use e≥ξa and H/E≤hm/L. The resulting lower bound is
  ξ(1−1/Q)−hu +(m/L)[hu−ξ(h−1/Q)−u/(4Q)].
It is minimized in 1/Q at 1/q₀ since the coefficient is −ξ+(m/L)(ξ−u/4)<0. The bracket is negative up to u₀, by checking there. Hence with l₀=2−2/A₀, a lower bound is
  Ψ(u)=ξ(1−1/q₀)−hu +(u/l₀)[(h−1/(4q₀))u−ξ(h−1/q₀)].
The derivative is negative up to u₀ (already 2(h−1/(4q₀))u₀/l₀<h). The exact values at u₀ are positive and exceed .0009, .025 and .011 respectively. For the selection bound note t+m < h a/C +ceil(ξa)/m+1+m. For m=1 use h/C+ξ+3/A₀<1; for m≥2 use h/C+ξ/2+u₀+3/(2A₀)<1. Thus (S) gives a contradiction as stated.

## 4. Exact dimension envelope for large contact
Let z=M/m, with m≥u₀a. The exact symmetric rank has lower bound
  μ/m² ≥ f(z,p)+(x+y−z)/(2m),
  x=min(z,p), y=min(z,1−p), f(z,p)=xy−(x+y−z)²/2.
Indeed the normalized expression is separately nondecreasing in projected dimensions up to z: the derivatives of the quadratic part are z−x and z−y, and the linear binomial credit is also nondecreasing. Subject to each original projection at least p and sum at least one, reduce to (u,1−u), p≤u≤1−p. On p≤u≤1/2 the expression is nondecreasing toward 1/2: if both projections are capped it is constant, if only the second is capped the quadratic is zu−u²/2, and otherwise it is u(1−u)−(1−z)²/2. The linear credit is nondecreasing too, proving the endpoint bound.

For capped choices it suffices that f≥z min(z,p)/2. If y=z this is immediate. Otherwise z>1−p≥p, and p(1−p)−(1−z)²/2−zp/2 is concave in z, nonnegative at 1−p and 1. Thus if M/a≥κ>0 then
  X(m/a) μ/m² ≥ min(κ p₀/2, κ²/4),
using Xp≥p₀ and m≤L≤(1+X)a.

### Band I
Choose M=min(floor(.789m),floor(.520a)), e=min(m,ceil(ξa)). Capped M gives κ=.520−1/38, so the last bound exceeds h/C=1.126/19. If uncapped, m≥11 and z≥.789−1/m. If p≤1−z then f≥p(1.5z−.5), hence Xμ/m²≥p₀(1.5(.789−1/11)−.5). Otherwise p≥.211 and the exact quadratic penalty minus the binomial credit is at most .211²/2+.211/(2m), since 1−z is between .211 and .211+1/m. Thus
  Xμ/m² ≥ Xp[1−p−(.211²/2+.211/22)/p]
        ≥ p₀(1−p₀)−.211²/2−.211/22.
For the last inequality, the bracket is positive and decreasing on [.211,p₀], and Xp≥p₀. Multiply each bound by u₀=.287; the smaller margin is .05928225 versus h/C=.05926316. Thus μ≥hQm≥H. Also M<(15/19)e: if e=m use .789<15/19, and if e is capped use .520<(15/19)ξ. The symmetric test forces (15/19)eY≤M, impossible.

### Bands II and III
Choose M=min(m,floor(.65a)), e=min(m,ceil(ξa)). Uncapped z=1 gives Xμ/m²≥p₀(1−p₀) and u₀p₀(1−p₀)>h/C in both rows. If capped choose κ=.65−1/A₀; min(κ p₀/2,κ²/4)>h/C. Thus again μ≥H. If e=m, (1−4/C)(q₀−1)>1≥M/e. If e is capped, (1−4/C)(q₀−1)ξ>.65≥M/a. So (1−4/C)eY≤M from the symmetric test is impossible.

## Result and limits
The contradictions exclude actual generic Gale annihilators. A nonzero abc-minor of the original tangent matrix has integral coefficients and degree at most 2abc, so interpolation gives a witness on the official {0,...,2abc} grid as in G57. No Lean verification or official acceptance is claimed. The region Q<2 and a general treatment of c<L are not obtained from these bands. RADIAL_DESIGN.md handles two classes of actual thin-contact defects without these ratio bounds.
