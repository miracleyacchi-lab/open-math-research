# Exact all-rank union for natural mixed h≥3,p≥20h³ (all signs/remainders)
2027-01-02 JST. Uses independently accepted:
- BOTH-SEAM SHA935e9a9027b92d178c8770d969bd0c1c131906648913904aa926636a45f7bd79 (joint signed seam)
- OUTER-LOWER-FULL-BAND SHAdf8f227f1fb55e3bd230d782b31d2a376b254e1985b1c533261c862f3048d815 (shared high strong lower)
- OUTER-UPPER-FULL-BAND SHA94ba09a7f9aaec18ea0bc8b7cfe594d3c47baa2fe126760ad40d9c83a66c288f (shared low small M)
- UPPER-ARBITRARY-REMAINDER SHA090014d5228ae48b8abdf88bd5b6bda4beee7817426a3a625586c088b7484333 (strong upper large M)
- earlier even central GLOBAL-BALANCED SHAb97ca3c2edd9321da31e05feaadcd4cd35a2200689d4522c48229565e3c792e8.
This is exact composition of proof scopes, not new local result.

For any h≥3,p≥20h³,u integer with k=p(2p+h+2)−(h−1)u>0 and M=hu−p(2p+h+1)>0, set a=u+2p+h,b=3u+4p+2h+2,c=6u+11p+6h+5,R=8u+12p+6h+5,s=2p+h−1. Then u>0, central b≥2, c−(b+1)=3u+7p+4h+2≥0,3b−1−c=3u+p≥0. Actual N=4bc,S=b+c+1, N−RS=M−k, absolute remainder <u+p<S because k+M=u+p and both positive. Thus R odd literal lower, upper or perfect according to sign.

Exhaustive mutually covering arithmetic:
* |M−k|≤3h s: BOTH-SEAM gives exact literal sign rank (perfect included).
* M−k>3h s: OUTER-LOWER-FULL-BAND gives lower rank (p≥20h³≥10h²).
* k−M>3h s and M≤3h s: OUTER-UPPER-FULL-BAND gives upper rank.
* k−M>3h s and M>3h s: UPPER-ARBITRARY-REMAINDER gives upper rank. Its u interval is exactly M≥3h s and k−M≥3h s after ceiling/floor; p≥10h². No additional divisibility, class size, relation remainder or hidden gap.
Each theorem uses actual finite physical tangents with complete target coker in upper or true kernel injection lower. If R perfect, already square. Otherwise the opposite adjacent literal critical rank is even and lies in admitted central b+1≤c≤3b−1, so GLOBAL-BALANCED applies. Taking subsets of independent floor-critical witness and supersets of spanning ceil-critical witness, rank-open and Terracini give projective secant dimension min(r S,N)−1 for every integer r≥1 on every above format.

This includes every true low-ratio mixed odd split u≤a whose natural transformed parameters h,p obey h≥3,p≥20h³. To identify: let I=R−c, p=I−2u, h=a−u−2p. True mixed and a≥u imply p>0: write v=3u−I=u−p; if p<0, high k=u(2u+3)−v(a+u+2)≤−u−2<0, contradiction; if p=0, k=u(u+1−a)>0 forces a=u and M=0. Also h≥1, since h≤0 and a≥u imply h≥−2p, so M=h u−p(2p+h+1)<0. Results here only large p relative h; separate h1/h2 scopes and other prior gates not substituted. No universal AOP or total two-binary classification.
