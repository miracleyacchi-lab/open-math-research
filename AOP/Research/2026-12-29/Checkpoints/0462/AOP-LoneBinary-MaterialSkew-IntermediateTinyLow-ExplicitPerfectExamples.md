# Explicit perfect-rank examples for intermediate collective tiny-low

Arithmetic addendum to AOP-LoneBinary-MaterialSkew-IntermediateTinyLow-CollectiveSparse-ExactDivisibility.md (mathematical proof under independent audit). It shows its new exact divisibility gate nonempty in the genuinely intermediate regime, beyond σ=o(d) and large tiny-low b/e=o(d).

Fix C0 a sufficiently large power of2 (constant, choose e.g. C0=64). Let an auxiliary integer m→∞ be odd and coprime to3. Choose integer s≫m² satisfying
  (6m+3)s +5m+4 ≡0 (mod C0 m).
Solvable since gcd(6m+3,C0 m)=1 (first factor odd, gcd with m divides3, coprime); can take s asymptotic m³ by adding multiples of C0m to its residue. Set
  k=2s+1, d=2k+1=4s+3,
  e=(k+1)/2 + m k,
  H=3e+2m+1,
  Q0=H+e=4e+2m+1,
  W=Q0+2d(d−1),
  b=e W−d+1, c=H W,
  r=k c+H.
All integers positive. Exact congruence chosen gives T=C0 m divides H, because H=(6m+3)s+5m+4. Exact algebra 2e−1=(2m+1)k gives
  k Q0=4k e+(2m+1)k=4k e+2e−1=2d e−1,
hence
  2 d b=2de W−2d(d−1)=k Q0 W+W−2d(d−1)=Q0(kW+1).
Thus S=d+b−1=e W, p=r=H(kW+1), q=N−r=e(kW+1)=kS+e. Actual k=floor(r/c) since H<c, actual high count H, low L=c−H=H(W−1), κ=(k+1)S−q=e(W−1). Consequently Hκ=L e, so r is the EXACT PERFECT critical integer: Hκ−L e=r(S+c)−N c=0. In particular e=σ and κ are literal mixed capacities.

Asymptotics: m→∞, s≫m², d∼4s, e∼2ms, so e/d∼m/2→∞ and e/d²→0. W∼2d², b∼2e d², hence ed=o(b), d=o(b), c/b→H/e→3. Exact arithmetic T=C0m=Θ(e/d), T|H and e|Tκ automatic κ multiple e. M=ceil(e/T)∼d/(2C0), so satisfies α=2/(1+ρ)=1/2, strict small δ conditions 2δ<α and α+5δ<2 (take δ>1/(2C0) comfortably). This is genuinely intermediate e≫d and b/e∼2d²≫d, so not covered by earlier small-fraction or large whole-slot gates. If collective proof passes, both floor/ceil coincide r and all ranks exact by deleting or adding true tangent summands. No claim other arithmetic sequences automatic.