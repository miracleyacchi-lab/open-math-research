# Inverse-rate refinement: explicit e<=73728*2^Y/log_2 Y
2026-12-15 JST. Strengthens PROOF.md in this same report, removing ln ln Y from that bound. Uses no new arithmetic assumptions. This remains an exponent bound depending on Y, not an absolute X bound.

Put R_j=T_j/2^(d+j). Then R_0=(d+5)/2^d<=5, R_j=R_(j-1)(1-eps_j/2), R_j nonincreasing and R_K>=c=e/2^Y. As in PROOF.md Section 4 assume L=log_2 Y>=1024 and c>1/L; otherwise the claimed bound is immediate. The same d, hidden count, low-class counts, dyadic range and number >=L/3 of good endpoints hold.

At each good U=2^x, use R_U IN PLACE OF c in (3) and (8). Indeed w_(U+1)=(1-eps_(U+1))R_U 2^(d+U)-1 >= (R_U/2)2^(d+U) since R_U>=c. Thus I_U>=R_U 2^(d+U)/(8U). Consequently the same high-star argument yields G<=x+log_2(1/R_U)+5, even if R_U>1. All the crude low-class and hidden-mark counts can still use c.

Select events j=U/2+1,...,U-1 rather than including U. This makes all epsilon terms lie inside the DISJOINT interval [U/2+1,U]. The number of surviving repeats is
 n>=U/2-1-40x^3-40x>=U/2-80x^3>=U/4
for x>=512. The same sum(j-i)<=G U/2 and G<=40x give G U/(2n)<=G+1. Therefore as in (10),
 sum_(k=U/2+1)^U eps_k >= (U/96)2^(-G-1) >= R_U/6144.
No overlap factor is needed. The ratio of the two running states satisfies
 R_U/R_(U/2) = prod_(k=U/2+1)^U (1-eps_k/2)
             <= exp(-R_U/12288).
Passing to their reciprocals,
 1/R_U - 1/R_(U/2) >= (1-exp(-R_U/12288))/R_U >= 1/24576.
The final inequality uses 0<R_U<=5 and 1-e^(-t)>=t/2 for 0<=t<=1. For bad endpoints the increment of 1/R is nonnegative. The dyadic endpoint intervals are disjoint and in increasing order. Summing only good intervals (at least L/3) therefore gives
 1/R_K >= L/(3*24576)=L/73728.
Since c<=R_K, the strengthened explicit conclusion is

     e <= 73728*2^Y / log_2 Y     (Y>=2^1024).

The threshold 2^1024 and constant are intentionally conservative for a simple fully effective proof; not optimized. Thus e=O(2^Y/log Y) and e/2^Y tends to zero uniformly. Still consistent with unbounded X and e, so the main H2 remains unresolved. The method is genuinely multiscale; replacing all R_U by a single c loses a logarithmic factor.

Dependency: PROOF.md in same directory, verified immutable parent version 1100307e9d0dc9939db32cf18e8badbb16bdad68, and parent-class-cutoff as cited there.
