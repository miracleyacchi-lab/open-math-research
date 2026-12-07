# Exact quadratic tail from arbitrary surplus and width one

2026-12-07 JST. Independent arithmetic derivation and source-overlap audit. The geometric inputs are the actual-factor theorems in `../geometry/ARBITRARY_SURPLUS_SCALED_COPY_PROOF.md`, with its Borel input independently reviewed in `../literature/ADAPTIVE_IDEAL_BOREL_AUDIT.md`. This note proves their exact critical-count combination. It does not infer geometric rank from arithmetic examples or assert Lean acceptance.

Here Spans(a,b,c,r) denotes surjectivity of the original three-arm tangent map on r actual rank-one points in format (a,b,c); in the square case Spans(a,m,m,r) is exactly the three-argument abbreviation Spans(a,m,r) used in the main proof.

## 1. The exact result

Let a>=13 be odd and put

\[
s=(a-1)/2,\quad b=a-2,\quad C=ab^2,\qquad
R_a(m)=\left\lceil\frac{am^2}{2m+b}\right\rceil.
\]

Except when a=15, define

\[
G=a-4\lceil a/5\rceil,
\qquad t=G+2,
\qquad k=(a+t)/4,
\]

\[
Z_1=as^2-k(4s-1)=\frac{C-t(2a-3)}4,
\qquad q_1=\lceil Z_1/t\rceil,
\]

\[
\boxed{L(a)=s+2q_1.}
\tag{1}
\]

At a=15 define L(15)=416. Then the cited geometric inputs and the existing width-one border prove

\[
\boxed{\operatorname{Spans}(a,m,m,R_a(m))
\quad\text{for every integer }m\ge L(a).}
\tag{2}
\]

In particular

\[
\boxed{L(a)<3a^2\quad(a\ge13\text{ odd}),}
\tag{3}
\]

so every width m>=3a^2 is covered, with both width parities included. More precisely,

\[
L(a)=\frac52a^2+O(a)
\]

as odd a tends to infinity. This is a quadratic sufficient tail, not a solution of all widths a<=m<L(a).

The formula at a=13 gives L(13)=258 directly from the new geometric inputs, independently of the prior complete a=13 closure. The result overlaps that stronger earlier closure. The otherwise formal substitution at a=15 would give 247, but its required nu1 surplus-five input fails the stated core hypotheses; **247 is not claimed**.

## 2. Inputs and all exact critical-count intervals

For nu1 use h=s and surplus t congruent -a modulo4:

\[
k_1(t)=(a+t)/4,\qquad
Z_1(t)=\frac{C-tE_1}{4},\quad E_1=2a-3.
\]

For nu3 use h=s+1 and surplus g congruent a modulo4:

\[
k_3(g)=(3a+g)/4,\qquad
Z_3(g)=\frac{C-gE_3}{4},\quad E_3=2a-1.
\]

The new geometric results give exact generic conormal dimension

\[
[Z_\nu(d)-dq]_+,
\quad m=h+2q,\quad r=aq+k_\nu(d).
\tag{4}
\]

The literal parameter slack is

\[
r(2m+b)-am^2=dq-Z_\nu(d).
\tag{5}
\]

Consequently the count r is exactly R_a(m) if and only if

\[
0\le dq-Z_\nu(d)<4q+E_\nu.
\tag{6}
\]

For any nonminimal allowed d, so d>4, its exact interval is

\[
\boxed{
\left\lceil Z_\nu(d)/d\right\rceil
\le q\le
\left\lceil Z_\nu(d-4)/(d-4)\right\rceil-1.
}
\tag{7}
\]

Indeed Z_nu(d-4)=Z_nu(d)+E_nu. For the minimal allowed d, namely one or three, the interval has no upper endpoint. Thus whenever a geometric theorem is available at every allowed surplus up to a largest one, all later critical widths of that parity are covered. There is no extrapolation from full span at a fixed, eventually excessive point count.

The new nu3 sufficient conditions are

\[
g\equiv a\pmod4,\quad a\ge5g\qquad(g\ge3),
\]

with g=1 available for a>=9 in its residue class. These imply the degree, first-vector, and restricted-core conditions in the geometric proof.

For nu1 the exact sufficient hypotheses are

\[
a\ge3t,\quad s\ge t+3,\quad
k_1(t)-1\le(s-t-1)^2,
\quad t\equiv-a\pmod4.
\tag{8}
\]

The corresponding simple ranges, including all small exceptions, are

| nu1 surplus t | Sufficient a, retaining a congruent -t modulo4 |
|---:|---|
|1|a>=11|
|3|a>=13|
|5|a>=19|
|7|a>=25|
|odd t>=9|a>=3t|

For t>=9, substitute a=3t in (8). The multiplied core margin is

\[
t^2-10t+13=(t-9)(t-1)+4>0,
\]

and the degree condition follows from t>=7. The margin increases as a increases by4. The four smaller rows follow by direct substitution. Decreasing an admissible t by4 preserves all three inequalities in (8): the left side of the core inequality decreases and its nonnegative squared right side increases.

## 3. Why the choices G and t=G+2 are admissible

The largest positive integer G congruent a modulo4 with 5G<=a is exactly

\[
G=a-4\lceil a/5\rceil.
\tag{9}
\]

It is positive for every odd a>=13. Thus all allowed nu3 surpluses g<=G are available.

Set t=G+2. It is congruent -a modulo4. If G=1, the nu1 t=3 theorem is available at a>=13. If G=3, t=5 is available at a>=19; the only excluded a>=13 with G=3 is a=15. If G=5, the t=7 theorem is available because a>=25. For G>=7, a>=5G>=3(G+2), so the t>=9 row applies. All smaller allowed nu1 surpluses are therefore also available.

This establishes the inputs for (1) at a=13, a=17, and every odd a>=19. In particular, it does not silently assume the nu1 t=5 theorem at a=15.

The width at q_1 lies in the required range m>=a. Indeed a>=3t gives

\[
\frac{Z_1}{t}=\frac{C}{4t}-\frac{2a-3}{4}
\ge\frac{3a^2-14a+15}{4}>s^2
\quad(a\ge5).
\tag{10}
\]

The final strict inequality follows from a^2-6a+7>0 for a>=5. Hence q_1>=s^2 and L=s+2q_1>=a.

## 4. Exact width-one bridge, including the strict switch

The inherited actual width-one theorem for a=2s+1 is

\[
r\ge s(m-\lfloor s/2\rfloor)
\quad\Longrightarrow\quad
\operatorname{Spans}(a,m,m,r)
\Longrightarrow
\operatorname{Spans}(a,m+1,m+1,r+s+1).
\tag{11}
\]

It is essential also to check the new critical count.

Consider the nu1 source m=s+2q, r=aq+k with t=G+2. Its width-one budget gap is

\[
r-s(m-\lfloor s/2\rfloor)
=q+k-s^2+s\lfloor s/2\rfloor>0
\quad(q\ge q_1),
\tag{12}
\]

by (10). The next width is s+1+2q, so its nu3 block index is the SAME q. Define

\[
k_3=(3a+G)/4=k+s,
\qquad Z_3=Z_3(G),\qquad q_3=\lceil Z_3/G\rceil.
\]

The key exact identity is

\[
\boxed{Z_3=Z_1+3s+1-2k.}
\tag{13}
\]

The source slack is sigma=tq-Z_1. Adding s+1 points gives new slack

\[
\sigma'=\sigma+2q+2k+s
=(t+2)q-Z_1+2k+s.
\]

It is nonnegative in the source interval. Its strict upper bound is

\[
\begin{aligned}
\sigma'<4q+4s+1
&\iff (t-2)q<Z_1+3s+1-2k\\
&\iff Gq<Z_3\\
&\iff q\le\lceil Z_3/G\rceil-1=q_3-1.
\end{aligned}
\tag{14}
\]

Thus the width-one candidate is the exact critical count throughout

\[
q_1\le q\le q_3-1.
\tag{15}
\]

The fixed source surplus t itself remains critical throughout (15). Its lower slack bound follows from q>=q_1. For the upper bound, Gq<Z_3 implies

\[
(t-4)q=(G-2)q<Z_3-2q
=Z_1+3s+1-2k-2q<Z_1+4s-1.
\]

The final inequality holds for s>=6,k>=1,q>=1. This also follows directly from the interval ordering in (7).

At q=q_3 the direct nu3 G construction starts, followed by all its smaller-surplus intervals. The width-one candidate has mixed count

\[
k+s+1=k_3+1,
\]

so it is precisely one point above the direct critical count at the switch. It must be replaced by the direct nu3 construction; no weaker ceiling inequality is being used. Every nu1 width from L onward is already covered by the admissible surplus intervals in Section 2. Every following nu3 width is covered either by (15) or by the direct intervals beginning at q_3. This proves (2) without an odd-grid dependency.

## 5. The exceptional first dimension a=15

Use the new nu3 surplus-three theorem at

\[
a=15,\ s=7,\ h=8,\ k_3=12,\ Z_3=612.
\]

It proves every even width m=8+2q for q>=204, starting at

\[
L(15)=416,\qquad r=15\cdot204+12=3072.
\]

The nu1 surplus-one theorem is available at h=7,k_1=4 and has

\[
Z_1=15\cdot7^2-4\cdot27=627.
\]

It proves odd widths 7+2q_1 from q_1=627 onward, starting at1261.

From an even source m=8+2q, the width-one budget gap is q-23>0. Its next odd width is 7+2(q+1). The candidate slack and denominator are

\[
\sigma'=5q-595,\qquad d'=4q+31.
\]

The candidate is critical exactly for 204<=q<=625. This gives odd widths417 through1259. At q=626, the next odd index is627 and the direct nu1 surplus-one theorem begins at1261. Its count is one lower than the width-one candidate. Thus every width m>=416 is proved from the two new geometric inputs. This agrees with the previously proved surplus-three both-parity tail; it supplies no new a=15 range by itself.

## 6. Closed ceiling formula and uniform quadratic bound

For a!=15 let p=s mod2. Equation (1) is equivalently

\[
\boxed{L(a)=2\left\lceil
\frac{C-t(b+2p)}{4t}\right\rceil+p.}
\tag{16}
\]

It is exactly the first width of parity s satisfying

\[
t(2L+b)\ge C.
\tag{17}
\]

Because ceil(a/5)<=a/5+4/5,

\[
t=G+2\ge(a-6)/5.
\]

Rounding upward to the prescribed parity costs less than two, so

\[
L<\frac{C/t-b}{2}+2
\le\frac{5ab^2}{2(a-6)}-\frac b2+2.
\tag{18}
\]

For a>=17, the difference between 3a^2 and the last expression is

\[
\frac{a^3-15a^2-32a+36}{2(a-6)}
=\frac{(a-17)(a^2+2a+2)+70}{2(a-6)}>0.
\tag{19}
\]

This proves L<3a^2. At a=13, L=258<507; at a=15, L=416<675. Since G=a/5+O(1), t=a/5+O(1), and parity rounding is bounded, (18) also gives the stated asymptotic L=(5/2)a^2+O(a).

The exact parity-anchor set from the earlier seed theorem remains

\[
\mathcal A(a)=\{a,a+1\}\cup
\{m\ge a+2:R_a(m)<R_a(m-2)+a\}.
\]

Every anchor m>=L(a) is now covered by the theorem. Only anchors below this explicit quadratic threshold can remain. Their number still has the earlier O(a^(3/2)) bound. Infinitely many first dimensions a remain, so this is not a reduction to globally finitely many formats.

## 7. The requested surplus-five and surplus-seven cases

Write the stable odd and even core dimensions using the indicated residue class. The exact intervals below include their endpoints.

### a=4u+1: nu3 surplus five

Here h_3=2u+1, k_3=3u+2, and

\[
Z_{3,5}=16u^3-4u^2-11u-1,
\qquad Z_{3,1}=16u^3-4u^2-3u.
\]

Its critical interval is

\[
\lceil Z_{3,5}/5\rceil\le q\le Z_{3,1}-1.
\]

The complementary nu1 surplus seven uses h_1=2u,k_1=u+2 and

\[
Z_{1,7}=16u^3-4u^2-15u+2.
\]

Its interval ends at ceil((16u^3-4u^2-7u+1)/3)-1. The old multi-triple theorem supplies it exactly when u>=9. The new nu1 theorem supplies it already for u>=6, matching the new nu3 condition a>=25. Their bridge gives every width from the second even plateau:

\[
\boxed{E_2(a)=2\left\lceil\frac{C-7b}{28}\right\rceil
\quad(a=4u+1,\ u\ge6).}
\]

### a=4u+3: nu3 surplus seven

Here h_3=2u+2,k_3=3u+4 and

\[
Z_{3,7}=16u^3+20u^2-7u-8,
\qquad Z_{3,3}=16u^3+20u^2+u-3.
\]

Its critical interval is

\[
\lceil Z_{3,7}/7\rceil\le q\le\lceil Z_{3,3}/3\rceil-1.
\]

The complementary nu1 surplus nine uses h_1=2u+1,k_1=u+3 and

\[
Z_{1,9}=16u^3+20u^2-11u-6.
\]

Its interval ends at ceil((16u^3+20u^2-3u-3)/5)-1. The old multi-triple gate is u>=11. The new nu1 theorem supplies it at a>=27; the nu3 surplus-seven input requires a>=35, so the combined result holds for u>=8. The resulting tail starts at the third odd plateau:

\[
\boxed{O_3(a)=2\left\lceil\frac{C-9(b+2)}{36}\right\rceil+1
\quad(a=4u+3,\ u\ge8).}
\]

The older nu1 surplus-five statement in this second residue class has gate u>=6, since 10(u+2)<=12u+8 exactly then. Combining it with the previously proved nu3 surplus-three theorem already gives the second odd-plateau both-parity onset for every a=4u+3>=27. This improvement requires the exact bridge arithmetic, but no new higher-surplus detector. The new nu1 surplus-five theorem extends that combination to a>=19 in the same residue class.

## 8. Comparison with the old nu1 theorem and the direct nu3 route

The prior multi-triple gate for a nu1 surplus t is exactly

\[
5t\le a-2.
\tag{20}
\]

For t=G+2 this is a>=5G+12. Thus it already supplies the required nu1 input whenever a-5G is12 or16, equivalently a is1 or7 modulo10. The new nu1 construction is needed for this particular bridge in the other three odd residue classes modulo10, unless an individual earlier certificate is used.

Even without the new nu1 theorem, the new nu3 family plus the old multi-triple theorem would already give a quadratic both-parity tail. Let delta be the largest positive odd integer with 5delta<=a. The largest old nu1 surplus and largest new nu3 surplus are delta and delta-2, in one order or the other. Start at the delta plateau and bridge into the opposite delta-2 family. If the leading family is nu3, the index on the following nu1 width is q+1, and the strict switch is exactly at its direct lower-surplus onset. For a>=15 the nu3 width-one capacity is automatic: g<=a/5 gives

\[
Z_3(g)-g(s^2-s)
\ge\frac a5(4s-1)(s-1)>0,
\]

and the budget gap is at least k_3+s(floor(s/2)-2)>0. The leading-family onset is the first width with denominator delta(2m+b)>=C, of even parity if delta is3 modulo4 and odd parity if delta is1 modulo4. This has the same leading asymptotic coefficient5/2, but can start later than (1).

Using the larger available nu1 family improves this route to t=G+2 uniformly. Within just these bounded-surplus families and the two stated forward propagation rules, increasing nu1 surplus further does not automatically improve the final both-parity tail. The nu3 G+4 plateau has an initial portion before L+1 where the preceding nu1 critical correction is at least one larger than k_1(t); its width-one candidate is consequently at least one point too large. Width two cannot cross that plateau's initial critical-count drop. Thus the missing portion cannot be removed merely by a stronger one-parity nu1 theorem. Additional direct nu3 input or another construction could improve it; no optimality among all methods is claimed.

## 9. Exact examples and verification scope

These are evaluations of (1), not rank tests.

| a | G | t=G+2 | k | Z_1 | q_1 | L(a) | Direct nu3 onset q_3 |
|---:|---:|---:|---:|---:|---:|---:|---:|
|13|1|3|4|376|126|258|387|
|17|1|3|5|933|311|630|948|
|19|3|5|6|1329|266|541|449|
|23|3|5|7|2482|497|1005|834|
|25|5|7|8|3224|461|934|649|
|31|3|5|9|6444|1289|2593|2158|
|41|5|7|12|15452|2208|4436|3098|
|51|7|9|15|30390|3377|6779|4348|
|101|17|19|30|246530|12976|26002|14508|

At a=15 use the separate exact construction in Section 5, with L=416.

The accompanying `check_quadratic_arithmetic.py` checks the geometric inequality gates, the ceiling formulas, adjacent critical-interval endpoints, the final successful bridge point and first unsuccessful one, the a=15 reverse bridge, the displayed table, and the bound at selected small and large dimensions. It does not search for tensor configurations or use a parameter scan to prove an infinite statement. Equations (7), (13)--(19) and the admissibility argument prove the arbitrary-a result.

## 10. Inspected predecessor sources

The full prior width-one note, including its Sections 5 and6, and the full exact-anchor proof were read before this continuation. Relevant exact predecessor files are:

| Source | Exact local Git blob | Role |
|---|---|---|
| `/workspace/scratch/9c352440dddf/odd_cont_20261207/concurrent/PROOF.md` | `5447854ed664471ce6670d11c185635e3070a4a4` | Old nu1 arbitrary-surplus theorem with10k<=3a-1 |
| `/workspace/scratch/9c352440dddf/odd_cont_20261207/arithmetic/WIDTH_ONE_TRANSFER_OF_CONCURRENT.md` | `e160529073dfb5febe1e0ef016eb165b883ed729` | Exact width-one gate, capacity, plateaus, prior overlaps and obstruction |
| `/workspace/scratch/fa03ab40c731/odd_anchor/PROOF.md` | `5ca63a202a07f703710d18a7bb54fa8b5cf75e2c` | Exact minimal width-two seed set and square-root count bound |
| `/workspace/scratch/fa03ab40c731/simultaneous_nu3/PROOF.md` | See parent bundle manifest | Prior nu3 surplus-three theorem and a=15 tail416 |

The new geometric proof supplies the precise part that the old width-one obstruction left missing: opposite-parity direct surplus intervals up to a linearly growing G. Their union and the strict bridge now produce a quadratic tail for both parities. The earlier near-minimal-width anchors, full Friedland conjecture, and geometric Lean formalization remain open here.
