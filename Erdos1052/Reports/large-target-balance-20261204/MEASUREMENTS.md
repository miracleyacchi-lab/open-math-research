# Exact logarithmic cuts, row leakage and a balanced giant-prime shell

All numerical cutoffs use \(\kappa=1/208\) and natural logarithms. The [Python replay](verify_measurements.py) verifies 211 distinct prime powers with \(T=t\ge20\), reconstructs the five earlier finite meshes, checks all five known unitary perfect integers with their actual exponents, and constructs a new integer at \(a=729\). [Full numerical output and selected complete decompositions](MEASUREMENTS_LOG.txt). It uses the repository's [certified binary and five-source factorizations](../joint-budgets-20261204/verify_joint_grid.py), [fully closed mesh construction and certificates](../support-cuts-20261204/verify_fully_closed_mesh.py), and three extra rows verified by recursive predecessor-factor certificates. Each row's large part is also recomputed by stripping small prime divisors directly from its full integer numerator.

## Exact comparisons on an identical set of target primes

Let \(z_p=p^{t_p}+1\), \(d_p=v_2(z_p)\), \(r_p=z_p/2^{d_p}\) and \(R_{p,Q}=\prod_{q>Q}q^{v_q(z_p)}\). Define \(F_H=\sum_{t_p\ge T}\log R_{p,Q}\), \(F_L=\sum_{t_p<T}\log R_{p,Q}\) and \(C=\sum_{q>Q}t_q\log q\), with \(Q=Q_T\) and \(T\ge2\). Write \(B_q=\sum_p v_q(z_p)\) and
\[
 E^+=\sum_{q>Q}(B_q-t_q)_+\log q,\qquad E^-=\sum_{q>Q}(t_q-B_q)_+\log q .
\]
The exact identity \(F_H+F_L-C=E^+-E^-\) holds for every tested closed support. In a genuine solution the two defects both vanish. Two different parents each supplying \(q\) yield two copies counted by \(t_q\) when the capacity is exact. Merging itself does not destroy logarithmic mass.

An upper bound which requires no odd factorization of the parents is
\[
 U=\sum_{r_p>Q}\log r_p,\qquad F_H+F_L\le U .
\]
It applies separately to either parent class; odd parts at most \(Q\) cannot supply a target. The code proves the multiplicative version of this inequality over integers before displaying rounded natural logs. For true solutions it bounds \(C\). An excess \(C>U\) in an approximate integer certifies failure of exactness without having to match each target. The result depends on the particular cutoff. The pair of defect sums exposes problems in opposite directions which a signed total can conceal.

| Earlier mesh \(a\) | \(T\) | \(\lfloor Q\rfloor\) | \(F_H\) | \(F_L\) | \(C\) | \(U\) | \(E^+\) | \(E^-\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|81|81|164|42.613671|43.531902|86.145573|127.363545|0|0|
|243|243|493|153.804902|246.230483|469.118199|521.996776|0|69.082814|
|729|27|54|494.669570|1908.280724|3586.718108|3546.045563|320.482789|1504.250603|
|729|729|1483|482.290313|1100.469918|2190.550028|1969.518023|7.450661|615.240458|

In the original \(m=341,\ a=729\) mesh with \(T=a\), the high-input log mass is \(729\log 2=505.304294628\). Its only source is the binary row. Incoming mass from **lower-exponent parents** is over twice the receipt from the binary row. Among the 143 large targets one receives an extra copy (\(q=1721\)); 82 are undersupplied. In all five earlier meshes individually every \(q>B\) is exactly balanced, where the mesh cutoffs are \(B=13,37,149,571,2141\). This last observation is a finite replay, not an assumption about the asymptotic family.

## A new finite witness with every giant target exactly filled

There exists a **7721-bit** integer \(n\) with \(a=\max_p t_p=729\), **361 anchors**, exact dyadic valuation, complete support closure, and **exact incoming multiplicity at every prime \(q>Q_{729}\)**. It has 392 distinct prime divisors, 157 above \(\lfloor Q_{729}\rfloor=1483\); 1721 has exponent 2, all other high primes have exponent one. Moreover
\[
  532866\cdot10^{-18}<2-\sigma^*(n)/n<532867\cdot10^{-18}.
\]
Its received log masses are \(F_H=482.290312879\), \(F_L=2080.521378585\), \(C=2562.811691464\). There is a large discrepancy at 3, which receives 243 copies against capacity 7. This witness is distinct from the earlier \(m=341\) mesh, and the exact high-band conclusion here is for one cutoff in one finite example.

**Construction.** Include the odd primes \(p\le1483\) initially with the largest exponent \(t\) satisfying \(p^t<2966\). Set the binary exponent to 729. Promote 64 selected low singletons to squares (\(p=1\bmod4\)) or cubes (\(p=3\bmod4\)), with \(v_2(p^t+1)\) unchanged at each promoted row. Their new high factors and successors add precisely the missing dyadic supply. Set the exponent of 5 to one. Change 18 more low \(1\bmod4\) singleton primes to square rows whose full odd outputs remain below the cutoff. These changes tune abundance at zero dyadic cost without changing the high targets. The exact choices are the two lists in the verifier. Finally assign high exponents from incoming totals and recompute until stationary. The verifier starts from the empty high dictionary and checks equality after nine updates. Termination is established for this instance by direct calculation. It verifies \(v_2(\sigma^*(n))=730\), exact factorization and the rational abundance interval. The promotion/tuning search is not a premise of verification.

## Complete prime-power rows

The requested fraction is \(F=\log R_{p,Q_t}/(t\log p)\). The leakage in the same input units is \(L=\log((p^t+1)/R_{p,Q_t})/(t\log p)\). Thus \(F+L=\log(p^t+1)/(t\log p)>1\), and with zero leakage the displayed fraction is slightly **greater** than 1. If the denominator is the output's logarithm, all fractions are at most one.

| \(p\) | \(t=T\) | \(\lfloor Q_t\rfloor\) | low-prime product | \(F\) | \(L\) |
|---:|---:|---:|---:|---:|---:|
|2|64|129|1|1.000000000|0|
|2|128|260|1|1.000000000|0|
|3|64|129|2|0.990141723|0.009858277|
|5|92|186|2|0.995318733|0.004681267|
|2|243|493|2,257,713|0.913142261|0.086857739|
|2|729|1483|9,882,009,801|0.954455203|0.045544797|
|2|961|1956|3|0.998350715|0.001649285|
|2|978|1991|42,445|0.984280872|0.015719128|
|2|1122|2285|2,911,656,487,193,285|0.954215008|0.045784992|

For example \(2^{128}+1=59649589127497217\cdot5704689200685129054721\) and \(3^{64}+1=2\cdot1716841910146256242328924544641\). No unknown effective threshold of the Stewart theorem is asserted at these sizes. The cutoff floors use outward bounds at every transcendental and arithmetic operation (65-digit correctly rounded \(\log,\exp\)). Natural-log outputs are rounded; membership, divisibility and equality tests use exact integers.

## A universal obstruction to rowwise leakage lower bounds

For any positive exponent \(t\), real cutoff \(Q\ge2\) and desired finite number of distinct odd prime parents, one can arrange that the only prime at most \(Q\) dividing any \(p^t+1\) is 2, with multiplicity one, and that their odd outputs are pairwise coprime. Inductively choose a prime \(p\equiv1\bmod M\) with \(M\) divisible by 4, every odd prime at most \(Q\), and every previous odd output. Each odd prime dividing \(M\) then sees \(p^t+1=2\bmod q\), and \(p^t+1=2\bmod4\). Arbitrarily large choices of \(p\) follow even from the elementary proof for primes \(1\bmod M\): take \(x\) a sufficiently large multiple of \(M\) and of any prescribed finite prime set, choose a prime divisor of \(\Phi_M(x)>1\); its order is \(M\), since it divides neither \(x\) nor \(M\). Thus leakage within each row is exactly \(\log2\), arbitrarily small relative to \(t\log p\), even at \(T=t\). This constructs individual arithmetic rows and does not ensure that the chosen parents themselves have incoming capacity.

For the fixed binary base, take \(t\) a power of 2 with \(2t>Q_T\) and \(t\ge T\); any odd \(q\mid2^t+1\) has \(\operatorname{ord}_q(2)=2t\) and \(q\ge2t+1\). Thus \(\log((2^t+1)/R_{2,Q_T})=0\) exactly, for arbitrarily large \(T\). This example allows \(t>T\); the separate table gives finite points at \(t=T\). Neither a rowwise positive proportion nor additional forced inter-parent collisions are plausible universal inputs without solution-specific restrictions.

[Further shell witnesses matching all small primes up to 5, 11, 17, 23 or 31 simultaneously](BOUNDARY_SHELLS.md).
