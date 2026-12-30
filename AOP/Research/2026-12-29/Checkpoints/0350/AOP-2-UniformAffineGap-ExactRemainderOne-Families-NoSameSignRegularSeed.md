# Exact remainder-one strict formats: obstruction to same-sign regular-perfect affine splitting

30 December 2026 JST. Number-theoretic obstruction to our fixed-affine propagation method becoming uniform automatically. These are NOT counterexamples to AOP or claimed mathematically open cases (min4 etc already covered by other proofs). Demonstrates families with both slope denominators large, no actual regular perfect seed fitting target width, and fractional floor slack too small to combine distinct densities same sign.

For any integer three-factor shape let d=a−2,D=b+c+d, r=floor(abc/D), Δ=abc−rD. Its affine density σ=a c/D has reduced denominator A=D/gcd(ac,D). The total signed deficit s=A(σb−r)=Δ/gcd(ac,D) integer. Suppose s=1. Any physical B-block pure PERFECT seed at density σ_i=r_i/n_i that can be used on the LOWER side by ordinary same-sign projected-packet argument must σ_i≤σ (since its local mixed room sign H_i/n_i≥θ at parent exact; more generally floor offset relaxes inequality by u/(c+d), see precise qualification below). Under exact σ_i≤σ,
    A n_i(σ−σ_i)=Aσ n_i−A r_i ∈ ℕ
and these sum exactly1 over full allocation n_i sum b, r_i sum r. Thus all except at most one such block must have exact density σ, width multiple A. If A>b, none can, so there can be at most ONE block. In particular the fixed-affine regular-perfect/one-exception assembly cannot start. Also actually positive floor-offset permits some density slightly above σ only if (n_i) large enough: true mixed room formula in terms s_i=Aσ n_i−A r_i is
    Room_i = [s_i(c+d)+n_i s]/A.
At s=1, if s_i≤−1 then Room_i≤(n_i−c−d)/A. Hence for orientation b≤c all blocks n_i≤b<c+d exclude ANY negative integer s_i in a lower same-sign allocation. The above nonnegative deficit proof is exact there (not an oversimplification of parent floor rounding). For reversed wide orientation the no-exact-seed statement below holds, but local inequality n_i<c+d must be checked separately.

## 1. Explicit a=4 family

For all integers t≥1 choose
    c=24t²+65t+25,
    b=40t²+111t+46,
    D=b+c+2=64t²+176t+73.
Here c<b<3(c−1), strict balanced, min4. Let
    M0 = [[1,2],[2,1]],
    S=[[3+8t,2+6t],[4,3]], determinant1.
Then S^T M0 S has leading diagonal D, offdiag 2(c+1), determinant −3. Writing other diagonal v yields
    D v−4(c+1)²=−3,
    D v=4 c(c+2)+1.
Because b=D−c−2, abc=4bc≡1 modD, so Δ=1 and gcd(4c,D)=gcd(4b,D)=1. Both orientation denominators A=D>b,c, both Q=c+2 or b+2 large since gcd(b,D)=gcd(c,D)=1. Fractional s=1 exact. Thus no regular pure perfect seed of either exact affine density can fit target wide width, and in smaller-width-input orientation c≤b the exact same-sign lower argument forbids any mixture of different old perfect densities except a single block. This is method limitation even in solved min4.

## 2. Infinite arbitrary square minimum axes a=s0² with even s0≥4

Define a=s0²,d=a−2 even. Let x0=s0 d/2 integer divisible by s0, M0=[[1,x0],[x0,1]], determinant (1-a d^2/4). Choose fixed integer unimodular
    P=[[1+s0(s0−1), s0²],[s0,s0+1]]
(check determinant 1 and P≡I mod s0). For integer t→∞ set S_t=[[1,s0 t],[0,1]] P, still determinant1 and ≡I mod s0. Let transformed M_t=S_t^T M0 S_t be [[D_t,x_t],[x_t,v_t]]. Offdiag divisible by s0 by congruence. Define c_t=x_t/s0−d/2 and b_t=D_t−c_t−d; all integer, positive large. Leading rank-one growth along columns of first-coordinate positive M0 gives
    D_t/c_t → s0·s0/(s0+1)=a/(s0+1),
    b_t/c_t → a/(s0+1)−1.
For s0≥4 this ratio >1 and <a−1 (strict), so min a sorted format eventually strictly rectangular balanced. Determinant identity gives
    D_t v_t−a(c_t+d/2)²=1−a d²/4,
    D_t v_t=a c_t(c_t+d)+1.
Hence a b_t c_t≡1 modD_t, Δ=1, gcd(a c_t,D_t)=gcd(a b_t,D_t)=1. Again both reduced affine density denominators equal D_t larger than either wide axis, exterior slope denominators O(b_t), and exact fractional slack s=1. In orientation with smaller width as b and larger as c, every same-sign lower block's s_i≥0 and total1, no exact regular perfect seed fits, so multi-block same-sign perfect seed mixture impossible.

These families show denominator/gcd gates of quantitative fixed-ray propagation are a genuine limitation even at central-ish balanced ratios, not just overly pessimistic constants. They do NOT refute AOP; other proof methods may already close them. The missing uniform method must transfer opposite local signs or prove direct generic rank without requiring same-density old perfect blocks.