# Upper flank at widths 35 through 64

**M+C.** Assume
$$
 13\le a\le24,\quad 35\le b\le64,\quad
 2L-5\le c<(a-1)(b-1),\qquad L=a+b-2.
$$
Then the genuine tangent sum at $r=\lceil abc/(L+c)\rceil$ generic rank-one terms has dimension $abc$ and the original grid witness exists.

Frozen inputs under Friedland/Workstreams/RECT-H3/2026-12-16 at 1660eff1a996e3ec08a68beabc19a621409667b0: nine-ten-and-core-fans/CORE_FANS.md, twelve-sixtyfive-and-seam-atlas/{NARROW_FANS,MARKED_FAN,MARKED_ATLAS}.md, first-gap-and-widthfree-third/{MARKED,THIRD}.md, five-rows-and-third-width/HIGHER.md, with their recorded dependencies. In this packet use CROSS_LIFTS and CROSS_COST §1 only. In particular the last three cases below need no fresh projection or F1 exit.

## 1. Record systems

Use $E=ab-r$. The companion upper35.mjs checks the same ordered group differential as MARKED_FAN §1. The literal catalog of 161 rows has the meaning of MARKED_ATLAS §1: for each $(a,k,n,H,l,r',u,v)$ there are $k$ marked groups of width $n$ and quotient height $H$, one distinct mark apiece, and unmarked groups of widths and heights $(l,r'),(u,v)$. Each catalog row has $lv-ur'=1$. Its integer-cone test is
$$
 b\ge kn,\qquad r'(b-kn)\le l(E-kH),\qquad u(E-kH)\le v(b-kn).
$$
In addition **different marked types may coexist**. The three literal mixed rows use $k=8$ and no unmarked groups:
$$
\begin{array}{c|c|c|l}
 a&b&E&\text{multiplicity}\times(\text{width},\text{height})\\ \hline
 23&37&292&3(4,34)+5(5,38)\\
 24&37&301&3(4,35)+4(5,39)+1(5,40)\\
 24&38&304&2(4,35)+6(5,39)
\end{array}
$$
Their dimensions sum as recorded. Every ordered pair of groups used together is checked with the indicated types, distinct mark rows for distinct marked groups, and **the same** products for a self test. For the singleton occurrence of $(5,40)$ there is no distinct copy of that type in its row. The equations and sufficiency argument remain those of MARKED_FAN: the source restrictions and the target tangent tests decompose into ordered pairs even when widths and heights differ, and each nonempty minor open pulls back to a nonempty open in the shared irreducible product family. Thus the test yields actual joint-record dominance.

**C.** The generator, elimination and integer bounds are those of marked_atlas.mjs. The deduplicated list contains 1,273 systems on at most 867 columns, 120,074 columns total, all full modulo 1009. These are auxiliary differential systems, not samples of the original tensor rank.

## 2. Complete selection and proof

For $E\le3b$ use THIRD. For $E>3b$ the exact nonempty intervals are
$$
 3b<E\le\left\lfloor abL/(3L-5)\right\rfloor,\qquad
 \max\left(2L-5,\left\lfloor\frac{(r-1)L}{E+1}\right\rfloor+1\right)
 \le c\le
 \min\left((a-1)(b-1)-1,\left\lfloor\frac{rL}E\right\rfloor\right).
$$
Use the positive, divisible and terminal reduced-denominator gates exactly as in THIRD §1. The labels higher, fan and extra_core refer to ordinary HIGHER §3 or the proved fixed cores of NARROW_FANS and CORE_FANS, with the same scalar-reserve inequalities as in MARKED_ATLAS §2; single uses MARKED (1) at some $k\le M<b$. Label integer uses one of these record tests with the integer exclusion below, and marked and mixed use §1 above. A successful record is always coupled to a sufficient contact exclusion for that *same* $k$.

The scalar alternative is the smaller-endpoint test of MARKED_ATLAS. For the integer alternative use the largest remaining $c$ and enumerate all $1\le w<L$, $1\le g\le E-L$ passing THIRD §3 (1) and, when applicable, (2). Replace only the loss in THIRD (3) by $\min(\Delta_D,\Delta_P)$ of CROSS_COST §1, with $t$ the first integer satisfying $t(L-t+1)\ge E$, and $\ell=\min(k,1+\lfloor w/2\rfloor)$. This upper bound remains valid even though the implementation need not force the separate cut $g\le(t-1)w$ or the improved loss for $B\le b-k$. We have $r>ab/2\ge2L$ and all tested $k$ satisfy $3\le k<a$, $b>2k-2$. If there is no survivor the genuine defect is impossible, and the result projects to all smaller $c$ in the same constant-$r$ interval by THIRD §1. This is not monotonicity of the charge.

**C.** Run `node upper35.mjs > out; cmp out upper35.log`. There are 53,416 nonempty intervals above $3b$, representing 77,642 triples; 441 triples use the terminal reduced-denominator rule (248 entire intervals). The interval labels are 8,578 positive, 3,597 divisible, 248 reduced, 20,241 higher, 337 single, 7 fan, 4,651 integer, 141 extra_core, 15,613 marked and 3 mixed. All integer arithmetic is exact: the bounds in MARKED_ATLAS suffice, and the additional products $k(k-1)g$ and $k(k-1)(w+g)$ are below $24^2\cdot24\cdot64$. The literal tangent minor is an integer polynomial of degree at most $2abc$, so repeated univariate interpolation gives a witness in $\{0,\ldots,2abc\}$.

**O.** This proof does not itself cover $b<35$.

For the published CROSS_COST §1 and CROSS_LIFTS companion geometric statements, use `fc29f194675232a073a87817aef5ecbf99bffc40`, all-first-axes-from-25/. The earlier MARKED_FAN/ATLAS/FANS sources are pinned in [DEPENDENCIES](DEPENDENCIES.md).
