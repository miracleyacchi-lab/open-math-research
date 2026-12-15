# Width four with three or more single axes

Base: fc4491bbedbd05bc0d8fc3bcf819d26e5ab588f9. Grade M plus C for bounded integer inequalities, and two uses of previously proved small normal dimensions.

**Theorem.** In strict H3 with c>L, write R/c=T/4 in lowest terms. If a<T≤2a−3, H3 holds with no further hypothesis. Together with the split-double proof (T=2a−1), G59-R (T≤a), G60-R and the archived four-row result, this covers **all reduced denominators at most four**, every critical budget and width. No assertion on other denominators outside previous results.

## 1. Notation and genuine packets

As in G59-R and G60-R, use q=c/4 third blocks with T consecutive cyclic centres each. Here d=T−a≥1 doubles and l=a−d=2a−T≥3 singles occur in each block. Write D,S for these sets. T and l are odd. Global loads M_g are floor/ceil(R/a), K_g=b−M_g in {K,K+1}, K=floor(E/a). Also s=TL−4E satisfies 0≤s<8, and
  2l b = 2T(a−2)+T(c−L)−s.
Use a≥5, since four rows are already closed. The letter d here is not the normal defect E−L. For (5,8,12) and (6,8,16) use the archived E−L=8 result directly.

Apply G58-R §1 and G60-R §2, now in a third block of dimension four. A double source gives one two-row packet per external label and uses its internal two differences to turn its two ordinary rows into two packets at one anchor. Its two distinct centre velocities point at that anchor. Single sources have zero centre velocity and supply M_h−1 individual external rows. As in G60-R all routed external labels use one target vector divided by a small parameter; ordinary rows and internal differences are unscaled. Their scaled limit is pure. Thus a packet uses exactly one middle vector and two distinct marks from the same double. Since no external label has two targets here, the projected middle vectors at any one receiver are freely specifiable for its separate rank-open test.

## 2. Double assignments and residual counts

First take d≥2. Then K≥(T+1)/2. Indeed b≥T(a−2)/l since T≥7, so
E/a≥T/2+T(d−2)/(2l)−7/(4a),
enough for d≥3. For d=2, a is odd and b≥T. If b=T then c−L=s/T, impossible since T≥7 and c must be divisible by four. If b=T+1 then c−L=2+(s−8)/T forces T=7,s=1, the archived exception (5,8,12). If b=T+2 then L=2a+2 is divisible by four, s≤4, hence E/a=T/2+(4+2a−s)/(4a)≥(T+1)/2. Larger b also suffice.

Anchor the doubles cyclically at other doubles. Give each double g
  P_g=K_g−(T+1)/2−u_g
whole external packets, with 0≤u_g≤K_g−(T+1)/2 to be chosen. They can come from its predecessor, as M_h≥K (R>ab/2) and P_g≤K−(T−1)/2≤M_h−2. With the two anchor packets, there remain (T−3)/2+u_g lanes of dimension two and T−4 ordinary rows. Hence the individual demand and the capacity per single source are
  x_g=1+2u_g,   C_g=(T−5)/2+u_g.
These suffice: the T−4 ordinary marks include one per single, so each mark occurs at most the remaining lane count. Group like marks and distribute cyclically, giving two distinct marks per lane.

With u_g=0 initially, allocate the remaining double packets to singles, writing p_g for their number at g in S. Put B_g=K_g−p_g on S. The initial sum of B_g is
  B=E+sum_{g in D} K_g−d(b+(T−3)/2).
For l≥5 take all u_g=0 and make no discards. For l=3 put
  H=l ceil((T−1)/3),   z=max(0,H−B),   B*=min(B+z,3(T−3)).
Discard z external double packets and take sum u_g=B+z−B*. Here 2z≤s as proved below. This adjustment fits: when any u is needed z=0, and
  B−sum_D (K_g−(T+1)/2)=E−d(b−2)≤(10d+12)/4≤3(T−3)
by l=3, b≥a and T=2d+3. For l≥5 put z=0, B*=B. In either case the total packets required at singles is nonnegative: initially each double has M_h−2−P_g≥(T−1)/2−2≥1 left, and even in the discard case B*≤lK since ceil((T−1)/3)≤K. Thus we can choose B_g balanced, sum B*, with B_g≤K_g (assign higher values to higher capacities first), and send the remaining packets arbitrarily to realize p_g. Every double can target every single.

For d=1 there is just one double h. All its external packets go to singles. Take B*=E−b+1, balance B_g≤K_g on S; the sum of K_g−B_g is M_h−1>0. Choose a single anchor with K_g−B_g≥1. Let e_g=1 there, zero elsewhere; for d≥2 all e_g are zero. At singles take
  p_g=K_g−B_g+e_g,
including the two anchor packets if e_g=1. Indeed p_g≥2 at this anchor, sum p_g=M_h, so M_h−2 external packets suffice. The sole double has no incoming packets or anchor; it needs x_h=2K_h−T+2 individual labels with per-donor cap C_h=K_h−1, by the same cyclic argument. There is no discard.

## 3. Rounding bounds

For d≥2 we use
  B*≥l ceil((T−1)/3), and, if l=3, K≥2 ceil(B*/3)−T+4.
For the lower bound on B, balanced rounding yields sum_D K_g≥dE/a−dl/a: indeed the total rounding over the other l entries cannot exceed dl/a when these d entries round down as far as possible. Equivalently with j=E−aK the loss is dj/a−max(0,j−l)≤dl/a. Thus
  B≥l² b/(4a)+T²(a−2)/(4a)−Ts/(4a)−d(T−3)/2−dl/a
   > T(l−2)/2+3d/2−dl/a−7/2.
Use b≥T(a−2)/l for the second inequality. This exceeds or meets l(T+1)/3 for l≥9,d≥2 (replace dl/a by d), for l=7,d≥6 (same), for l=5,d≥10 (replace dl/a by 5), and for l=3,d≥18 (replace by 3). When l=3,d≥5 the earlier lower bound for E/a implies K≥T−2, enough for the second inequality since B*≤3(T−3).

For the remaining ranges l in {3,5,7}, 2≤d≤18, at b≥10000 the first displayed lower estimate for B gives B>500 using a≤25,T≤43, and K≥T−2 is immediate. For b<10000 the supplied exact integer check enumerates all a≤b, s=0..7, requiring integral E=(TL−s)/4, integral q=(ab−E)/T, c=4q, strict dimensions and sq<L+c. For every possible number j of high K_g on D it checks both bounds and 2z≤s. All pass (55,467; 59,309; 56,127 arithmetic records for l=3,5,7 respectively; nine require a discard, at most three packets). There are no rank tests in this check.

For d=1 we have a even, T=a+1 and b≥a+2: for b=a, c−L=(4+s)/T can only be one, giving c odd; for b=a+1, c−L=2+s/T gives c=2a+1 or 2a+2, neither divisible by four. Thus K≥a/2 and B*=E−b+1≥a(a−1)/2−11/4. For a≥8 this gives B_g≥a/2−1≥ceil(T/3). For a=6 the bounded arithmetic check gives only (6,8,16) below b=13; at b≥13 one has K≥4 and B_g≥3.

## 4. The single receivers and the integral flow

At g in S there are p_g lanes with a packet each and B_g−e_g other lanes of dimension three. There remain T−1−2e_g ordinary rows. Put
  x_g=K_g+2B_g−T+1,
  C_g=floor((K_g+B_g−2−e_g)/2) if l≥5,
  C_g=K_g−1 if l=3.
We need x_g individual labels, no self edge, with cap C_g per donor. The bounds above imply x_g≥p_g, and C_g≤K_g−1. For l=3, x_g≤K_g+B_g−2 and 2C_g−x_g≥1 by §3.

To prove rank let f_i be the allocated individual counts. Place one individual row on each packet lane, using in priority the excess of any f_i over B_g−e_g−1 so the remaining labels of that mark, together with its ordinary occurrence, fit the other lanes. The sum of these excesses is at most p_g: for one excessive mark use f_i≤K_g−1; for two use f_i+f_j≤K_g+B_g−2−e_g (for l=3 use the bound on x_g); for at least three use x_g−3(B_g−e_g−1)≤p_g since T≥7. Any remaining packet positions can use arbitrary individuals. Each packet spans with any single mark after the receiver quotient. The remaining ordinary and individual rows distribute cyclically by mark in B_g−e_g lanes, three distinct marks each. The generic four-dimensional marks give precisely these independences. This is a genuine receiver rank test.

It remains to prove the integral flow from the l single donors of supplies A_h=M_h−1. Counting the remaining rows gives sum A_h−sum x_g=s−2z≥0. Each receiver has edges from all l donors if double, l−1 if single. Give it initially equal fractional amounts from eligible donors. This respects edge capacities: for l≥5 the single receivers have x_g≤3C_g by the formula and T≥7, while all double receivers have x_g≤2C_g; for l=3 use §3. The resulting donor loads differ by at most 3/(l−1) since single demands differ by at most three and omissions are the only asymmetry. Supplies differ by at most one.

Consider a cut with h>0 donors on the source side, h≤l. At each receiver replace its initial contribution from these donors by the maximum allowed by their edge capacities and that receiver's demand; call the increase the gain. By the preceding variation bounds and total slack, the initial load on the other donors exceeds their supply by at most
  h(l−h)/l · (1+3/(l−1)).
This follows by comparing the means of the two groups for load minus supply. Thus total gain at least this large suffices, by the usual cut criterion in G59-R §3.

If l≥5, h≥4 already covers every receiver with its edge capacities. For 1≤h≤3 each double gives gain at least (l−h)/l: for h≥2 by x_g≥1 and x_g≤2C_g; for h=1 this is immediate when x_g=1, and otherwise use C_g≥3 for d=1. Each of the l−h single receivers outside the cut gives gain at least
  min(h C_g/4, x_g(l−1−h)/(l−1)).
Indeed use x_g≤3C_g and l−1≥4. Here C_g≥2, and for l≥7, x_g≥2. At l=5,d≥2 we have x_g≥3 by K≥(T+1)/2 and B_g≥ceil((T−1)/3); at l=5,d=1 we have x_g≥4. Consequently this minimum is at least [h(1+3/(l−1))−d]/l (check h=1,2,3 directly), as required.

If l=3 only h=1,2 matter. Each double gives gain at least (3−h)/3, since x_g=1+2u_g and C_g≥1+u_g. For either cut size, two single receivers have exactly one eligible donor in the cut. Each gains at least 1/2 since x_g≥1 and 2C_g−x_g≥1. Thus total gain is at least d(3−h)/3+1≥5/3, enough. Max-flow integrality completes the assignment.

All rank witnesses use the common actual raw factor space, each receiver tested separately for its open condition. Intersect these finitely many opens, lift the external routing limit and then intersect the block opens and lift the radial limit as in G58-R/G60-R. The full original abc minor yields an official integer witness by degree ≤2abc. No assertion is based solely on a capacity count.

Dependencies as in the companion split-double proof; the two prior normal-eight formats use 2026-12-15/normal-eight-nine-and-coupled-cauchy-modules/PROOF.md.
