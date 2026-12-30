# Exact product divisibility and directed discrepancy in cyclic padded windows

Status mathematical addendum for independent audit to AOP-LoneBinary-CyclicPaddedWindow-QuantitativeRoom-Terminal.md. Same actual scheduling and rank geometry; no new rank assumption. Keep K≫d², K=O(N0), T,n∼small fixed d ratios T≪n, actual type/slot/label gates. Let w=T N0 mod K, a=K−w if w>0, x=n a/K. Every cell belongs to exactly floor x or ceil x cyclic windows. Define ε_low=(x−floor x)/n, ε_up=(ceil x−x)/n, both 0≤ε<1/n (if x integer both zero). Repeat proof §2 with α=a/K−ε_low=floor x/n and β=a/K+ε_up=ceil x/n exactly, not crude ±1/n. If α=0, a/K=ε_low and one padded bound gives same lower error. Thus total class rank excess ≤ε_low r and ≤ε_up (K−r), separately. Actual cone error after Shearer ≤(M_full/T) min(ε_low r, ε_up(K−r)). 

Consequently appropriate signed room thresholds:
 primal lower R≥0: R≥(H e/T) ε_low;
 primal upper R≤0: −R≥(H e/T) ε_up.
 dual upper R≤0: −R≥(L κ/T) ε_low;
 dual lower R≥0: R≥(L κ/T) ε_up.
Strict u/v>0 gives actual maximal transfer even equality. 

In particular if K divides T n N0, then x=n a/K integer since a=K−(T N0 mod K). Both errors zero, all actual signed room (including perfect) closed. This is stronger exact divisibility only of PRODUCT of two independently small integers T,n, rather than K|T N0. No uniform arbitrary coverage assumed: here cyclic windows give actual constant coverage within each full group, rank/deficit inequality exact, remainder bound as proof. If w=0 ordinary exact already. 

For perfect tiny-low ℓS=e(e+H+C0) with ℓ=(2d−k)e−kH positive integer, e|ℓκ. If e/gcd(e,κ) has a factorization dividing T n with T,n satisfying physical small-d ratio gates (e≫d² for cyclic tested counts), product theorem closes. E.g. when ℓ is smooth and has factors T0,n0≤tiny fixed proportional d, can extend each to suitable multiples T,n while retaining prescribed T≪n ratios, if original factors small enough. No assumption every integer ℓ near d² can be so factored; large prime obstructions genuine arithmetic gap. Near-perfect R nonzero relation ℓκ≡kR mod e gives oriented fractional error; not automatically favorable. 

No Lean/global conjecture claim.