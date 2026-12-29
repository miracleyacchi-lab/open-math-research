# Exact true upper-half floors for a≥182 and b<3a

30 December 2026 JST. Independent audit requested. V2 pins the corrected low-canonical source and exact maximal integer L=993; all row and scalar comparisons are unchanged. Original prior SHA256 9044c8cc6df2dd110905033cb47f7932ac5f472715be7a5c2f89206fdc21adda. Let 182≤a≤b<c<(a−1)(b−1), b<3a, and c≥2b. At the true signed floor r=floor(abc/(L+c)), L=a+b−2, the actual tangent map has the full column rank r(L+c). The range a≥250 is already proved separately; below we assume 182≤a≤249. This note uses the actual partial-FOLDED implication, SHA256 028a32897b1b9b235b05a8a044d6f83819140c1c892ade47711a76489c506619, and the new exact low-canonical source SHA256 7a992fc98f195b971cd11a85a2bc2312deaa988eacb29036f6db4bbca7a413a5. The latter must pass separately. No matrix sweep or ceiling-for-floor substitution.

## 1. Exact range and gates

Use E=ab−r, Q=E/L, x=E/b, h=ceil x, U=L/(c−L). The prior true-support comparison gives E>L, r>E, r−1≥c, r−1≤(a−1)(b−1), and a≥3s+1 when Φ(s)≤E<Φ(s+1), Φ(s)=s(L−s+1). We have 362≤L≤993 since b≤3a−1. The four bands and integer-only gates are
  S       L range             lower b    upper bound on Q if E<Φ(S)
  7       362..409            182        7−42/L
  8       410..672            206        8−56/L
  9       673..864            338        9−72/L
 10       865..993            434       10−90/L .
Use the new low-canonical source if E≥Φ(S); every higher s is also covered. Else Q<S−S(S−1)/L and h≤2S.

The true partial-FOLDED row condition is
  b≥q(h+1), p≥q, p≥h+1, p≤a, n=(p−1)b−E,
  (a−p) floor((b−q(h+1))/h)>n .
In particular the stronger real test (a−p)(1−η)>h n/b, η=[q(h+1)+h]/b, suffices. Write W_*=a+max(q,h)−3. The scalar tests are the same C_s and C_* of the pinned partial-domination source, with C₀=Q+[Q/(Q−1)](1+U), the inside correction (Q−1)W_* /(c−W_*), and the outside relative increment (q−1)/(b−2q+2) applied to C_s plus that correction. Wherever C₁ is needed in the moderate Q range, its excess is bounded as in the original small-Q argument, by 5U+2. We will check q>C_s,C_*, throughout b>2q−2.

## 2. Moderate and higher Q

For Q≥5 normally set q=ceil Q+3 and p=max(q,h+1). The easy case p=q has n/b<3 and h≤q−1; the upper estimates η≤(q²+q−1)/b ≤109/182 in S7, ≤131/206 in S8, ≤155/338 in S9, and ≤181/434 in S10 give (a−q)(1−η)>3h even using a−q≥169 and h≤12.

For p=h+1, n/b<1. At S7 use b−q(h+1)≥182−150=32≥2h and 2(a−p)≥334>b (b≤229). At S8, h≤15 yields b−q(h+1)≥206−176=30≥2h, and h=16 does likewise if b≥219. As long as b≤330 we have 2(a−p)≥330≥b>n. For b>330 use η≤203/b and (a−p)(1−η)>h. At h=16, b∈[206,218], the default row has at least one full slot. If the row condition fails, then a≥194, x≤16−(a−17)/b<15.189 and Q>7.5. Also Q<8−56/434<7.871 because L≤2b−2≤434. Reduce q to 10, retaining p=17: b−q(h+1)≥36 gives two full slots, which suffice.

At S9 and S10, η≤246/338 and η≤293/434, respectively. Thus (a−p)(1−η)>44>18 at S9 and >52>20 at S10, including the p=h+1 case. In each branch b≥q(h+1).

For the default scalar test, x/a<.11, U≤x/(a−2x)<.142 and W_*/a<1.116. Using c≥ab/Q−L and Q/b<7/182, we obtain W_*/c<1.255Q/b and W_*/(c−W_*)<1.32Q/b. The four bounds on Q²/b are (in order) 49/182,64/206,81/338,100/434, all <.311. Then C_s=C₀ and C₀−Q<1.4275, since U actually ≤(20/182)/(1−40/182)=10/71<.141. Adding the inside correction gives excess <1.839. The outside increment is at most
  (S+3)(S+1.839)/(b_min−2(S+3)) < .59
in every row of the table. Thus C_*−Q<2.43<3≤q−Q. In the exceptional q10 case the sharper x/a<15.189/194 gives U<.09284, C₀−Q<1.262. With W_*=a+13 one gets W_*/(c−W_*)<1.212Q/b; inside correction <1.212·56/206<.330, and outside increment <9(8+1.262+.330)/(206−18)<.460. Total excess <2.052<10−7.871<q−Q.

For 5/4≤Q<5 take q=ceil Q+8≤13, p=q, h≤10, except q13,h10 replace q by12. Because n/b=q−1−x<q−h, it suffices that
  (a−q)[1−(q(h+1)+h)/b]−h(q−h)>0 .
At a=b=182 it decreases with q, and for q13 decreases over real h∈[1,10] by the derivative of the quadratic expression. At q13 use h≤9 giving margin >3.92; for q≤12 use q12,h10 giving >17.36 (its derivative is also negative over [1,10]). This proves the true integer row test and p≥h+1. The scalar estimates U<.062, c≥aL/(3Q), W_*/c<.044 and W_*/(c−W_*)<4Q/b follow from x<10 and W_*≤a+10. Then C_s−Q≤5.31 (also C₁−Q<5·.062+2); inside correction <80/182<.44; outside increment <12(5+5.31+.44)/(182−24)<.817. Total excess <6.567<7≤q−Q even after the exceptional reduction.

## 3. Actual near-high endpoint

For 1<Q<5/4 use the original FOLDED choice p=q=k=floor(κa), β=b/a, and
  β             κ     H≥h       d₀      scalar multiplier
  [1,1.5)       1/8      3       11.4       7/6
  [1.5,5/3)     1/7      3        9.4       19/17
  [5/3,3)       1/5      2        6.6       22/19 .
The row suffices by (1−κ)(1−κ(H+1)/β−H/(βa))>Hκ: at β lower endpoint and a182 its margins are respectively >.048,.092,.106. For u=Q−1≥d₀/a, use U≤2.58/a from x<2.5, and W_*/(c−W_*)<1.63/b from c≥(.8a−2)b (also directly W_*=a+k−3 with actual β). The old exact small-u gate bounds C_s,C_* by the tabulated multiplier times [a/d₀+2.25+2.58/d₀+3/a]. At a182 upper values <21.534,24.480,35.007 are below κa−1=21.75,25,35.4, and inequalities improve since multiplier/d₀<κ.

If u<d₀/a the fixed actual integer f=E−L satisfies f<28.5, 25.067, or 26.4 respectively. All f≤27 are covered by the actual bounded-normal proof SHA256 83abe45c354678a3426df3087621efc1af3fa08e2617677d9f4af4a907400c29. Only a≤b<1.5a, f=28 needs a one-unit amendment. In E=28k+s, 0≤s<28, 13≤k≤a since L≥362, L<2.5a, and 182≤a. The matched s0 graph still works. At s≥3 source degree ceil((28−s)/s)+1≤10. At s=2 actual interval allocation has positive length p=26 divisible by s, so source degree is exactly 13 (or smaller after truncation), as explicitly proved in §3 of the original rounded weighted Gale component packing. All other physical tests pass as in f27: a≥3f+5, b≥182, r≥E, f≤b−s−1, and e/u local group counts and pole counts unchanged with the new f, i.e. (f+s)/g−1≤2f−2<b−2. At s1,k≥28 apply the ordinary rounded proof; at k<28 the exact actual remainder-one projected period proves both signs, since k+1+k ceil(27/k)≤109<b. Source geometry and projection described in the f27 note, without deleting any essential nonzero column; the extra bound k≤a makes the deep k>a theorem unnecessary. Thus the remaining high-end floor also holds.

This exhausts b<3a and c≥2b. Together with the separately audited intermediate/wide proofs it will cover all c≥2b, a≥182. Nothing here gives a lower rank for c<2b, a new upper rank theorem, or Lean formalization.
