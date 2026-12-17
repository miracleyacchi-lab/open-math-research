# FOLDED_CROSSES §5: exact terminal arithmetic and recorded uses

Fixed FOLDED_CROSSES blob ddf7dd0bc0b206ca2cd3a5d507b225d5e8c0bcba
is identical at e4a9da05, 770ee673, cb28a4c, c568c59. Let
Y=E/b, Q=E/L, D=c−L, U=L/D, h=ceil Y. The open case is D>0,Q>1
after the cited short, diagonal and low deficit inputs. This
audit verifies all terminal numerical gates, not every geometry
in FULL_MULTIBATCH, CONTACT_FLAG or FOLDED §§1–4.

## Exact seams and finite table
E+θ=abL/(L+c), 0≤θ<1 gives U=(Y+θ/b)/(a−2(Y+θ/b)).
For b≥a² and a≥26, Y+θ/b<χ=Q(1+(a−2)/b)+1/b;
χ/a≤(1+24/676)/4+1/26³<.259, hence U<.54 and c>2.85b.
Also Y≤Q+.25, giving h≤ceil(Q+.25).

For 1<Q≤1.25 let y=Q−1, d=E−b and f=E−L. FULL_MULTIBATCH already
handles d/b≤.076 (its assumptions a≥7 and strict domain hold).
Otherwise 1.076<(1+y)(1+24/676), so y>.034;
d/b≤1.25(1+24/676)−1<.295. The floor bound also gives
c/L>a/(1.25(1+24/676)+1/676)−1, hence α=1−L/c>.94 and E<c.
For n=12 define t=floor((b−2d−1)/(d+12)), t₁=t+1 and all
other t_g=t. The bound b≥676 with d/b<.295 gives t≥1; for
y<.13 use d/b<.171 and get t≥3. From its definition
b−(12t+1)≥(t+2)d. This dominates t₁d, and it dominates
d+f(t+1) since f<d. Hence these are truly admissible batches.

For completeness of the scalar handoff, E<c forces the
non-full-support case. Use the genuine movement input of
FULL_MULTIBATCH (9): with x=1−w/c ∈[α,1], H/m<1+y/x,
s>yαw/x. Actual full-plane incidence gives k(m+j)s≤(s+w)H.
Combine and use m+j≥m to get kyα<(x+yα)(1+y/x).
The convex function in x takes the *same* value at α,1,
giving the strict upper bound (1+yα)(1+y)≤(1+y)^2.
For .13≤y≤.25 the lower bound 13·.13·.94>1.25² contradicts it.
For .034<y<.13 the function y/(1+y)² is increasing, and
37·.034·.94>(1.034)². The numerical proof uses neither a
sampled tangent matrix nor an independence hypothesis on the
conormal, but the true plane-dominance/true-movement inputs remain.

For 1.25≤Q≤7, audit.py checks every rational table bound without
checking individual tensor formats. For a≥a_* and b≥a²,
(a−2)/b≤(a_*−2)/a_*², h is bounded by the endpoint ceiling,
and U by the endpoint χ and .54. The bound W₀/(c−W₀) is largest
at a=a_* since (a+k−3)/a² is decreasing, and c>(1+1/U_*)b.
The prefactor of C_b decreases with b. C₀ is convex in Q for
fixed U. C₁ can enter only in the second table row and is bounded
there by (2+U_*)(1+U_*)+2. The margin in the log uses the least
(a−k) and b, and largest h and k−1−Q (nonnegative here).
Positivity implies (1) by multiplying the original floor
inequality by h and using E/b≥Q. Width and h+1≤k are separately
asserted. Thus §4 applies. Tightest C_b is 8.99322701<9.
The seam 6.75 has a≥27 because Q≤a/4. All overlapping
table endpoints are available, not discarded by rounding.

For Q≥7 use k=ceil Q+2; then h+1≤k≤a, W₀≤a+Q,
a≥28, and b≥a²≥16Q². Consequently b>2k−2, c>W₀,
W₀/(c−W₀)<.112/Q. In C_b−Q the function
s(Q)=1.54 Q/(Q−1)+.112(Q−1)/Q decreases:
s' = −1.54/(Q−1)^2+.112/Q²<0. Both
Q(Q+2)/(16Q²−2Q−4) and (Q+2)/(16Q²−2Q−4) decrease by
dividing by Q². The bound is thus largest at Q=7 and is <1.998.
Hence C_b<Q+2≤k and C_s=C₀<C_b. For p=floor Q, v=Q−p,
if v≤.75 then overhead ≤(p²+6p+7)/(16p²)≤1/8, a−k≥3p−2
(including v=0 via k=p+2); .875(3p−2)≥2(p+1) at p≥7.
If v>.75 then overhead ≤(p²+7p+11)/(16p²)<.14,
a−k≥3p−3 and .86(3p−3)>1.25(p+2). These give the strict
floor margin and width. Therefore no uncovered equality at Q=7,
Q=a/4 or b=a². The stated corollary c≥3L follows from
Q≤ab/(L+c)≤a/4; integrality need not be assumed in this last bound.

## Literal invocations (strict H3)

* FORTYEIGHT final active band a=48..64: in a box impose x≥a_+
  and Q≤a_-/4. Then b=ax≥a² and Q≤a/4; equality in either box
  gate is permitted. Earlier c≤L and short-gap exits are separate.
* LINEAR_MIXED with Q≤a/4, a=40..99 and b≥100a gives b≥a²
  directly. At a≥100 it calls the *criterion* (1),(3) of
  FOLDED §§2–4, not §5 by silently assuming b≥a². For that
  gate a≥100,b≥100a, the published proof uses h≤8, k=9
  for Q≤7, and k=h+2 for Q≥7 with Y≤1.01Q and U<.512.
  In the latter range the overhead <.18 follows for Q<60
  from h≤61, h/a≤.2625, and for Q≥60 from b>30Q²
  (the preceding WIDE_FREE width reduction; divide its
  polynomial (Q−23)(Q−2)^2−1000 by Q² to see monotonicity
  and check Q=60). Then .82(a−k)>2h≥h(k−1−Y).
  The bound C_b≤Q+1.764+.847Qa/b<h+2 follows because
  h≥Q+Q(a−2)/b and a−2≥.98a. At Q≤7 the prior E>2b gives
  Q>1.98; the proof's k=9 bound also reaches Q=7.
  This wider criterion is a different geometric input than §5.1.
* The TORUS_HIGH pairing for a≥130,b≥a²,D≥b/3 puts
  Q=a/4 on the FOLDED side; its other strict branch Q>a/4
  uses TORUS_HIGH. This audit does not establish TORUS_HIGH.
* HIGHER, CROSS_COST, THIRD and PROJECTIVE_RECORD cite local
  shared-cell or scalar facts of FOLDED §§2–4, not this §5
  dimension range. Neither a≥26 nor b≥a² can be imported
  as a condition on those separately proved local facts.

M: exact arithmetic and logical use once cited geometry holds.
C: exact rational six-row replay only; no rank scan.
O: not an independent construction of FULL_MULTIBATCH §§1–3
or the actual conormal geometry inherited by §§3–4.
