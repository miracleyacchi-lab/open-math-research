# Exact optimizer of the archived G63-P chain bound

This is an optimization of a **proved local lower rank bound**, not a theorem of full H3 or an upper bound on actual rank. Keep the variables of the pinned G63-P note. Let \(j=K-d\), \(C=M+h\), \(Q=M-\ell+h+1\), \(\tau=M-K\); a length \(m\) has \(r_m=[C-(Q-1)m]_+\) and deficit \(a_m=[C-Qm]_+\). Write \(u=\lceil C/Q\rceil\); call lengths less than \(u\) short. For any partition, the G63-P corank bound is exactly
\[
 \max(0,\ \sum r_m-M,\ \text{sum of unanchored positive deficits}+\min(q,\tau)-\tau),
\]
where \(q\) is the number of short lengths and the anchors are the \(\min(q,\tau)\) smallest lengths. This follows from \(A-B=\sum r_m-K\) and \(A-C_\tau\) equal to the sum of unanchored deficits plus \(\min(q,\tau)\).

For each \(q=0,\ldots,j\) choose the largest feasible total \(S\) for the short lengths, namely
\(S=\min(q(u-1), K-(j-q)u)\).
Discard options with \(S<q\), or \(q=j\) and \(S\ne K\), or with positive \(q\) and \(u=1\). For \(q=0\) this gives \(S=0\) if feasible. Balance all \(j-q\) long lengths (floor/ceiling of their mean). If \(q>\tau\), give the unanchored lengths total \(\min((q-\tau)(u-1),\,S-\tau)\); they can be chosen weakly longer than every anchored length, by filling them up to \(u-1\) before increasing any anchor above length one. If \(q\le\tau\) any short lengths with total \(S\) suffice. The minimum of the three-term maximum over these \(j+1\) options is the best possible G63-P corank bound over arbitrary chain partitions.

Indeed for fixed \(q,S\), short \(r_m\) and deficits are affine in their lengths, and long \(r_m\) is convex, so balancing minimizes the long contribution. The third term is minimized by maximizing the unanchored short total. Increasing \(S\) by one, when feasible, decreases the short \(r_m\) sum by \(Q-1\) and can increase the balanced long sum by at most \(Q-1\); the unanchored short total also cannot decrease. Thus both nonconstant terms favor the largest feasible \(S\). The resulting local rank guarantee is exact **for this bound**. In particular if \(q>\tau\) then the third term is positive, so this method cannot certify full local rank for that partition, even if expected rank can be attained in a subabundant case.
