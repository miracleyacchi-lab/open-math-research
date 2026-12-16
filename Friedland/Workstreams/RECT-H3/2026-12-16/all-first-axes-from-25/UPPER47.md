# The upper complement at intermediate heights and aspect below four

**M+C.** For every
\[
25\le a\le47,\qquad a\le b<4a,\qquad
   2L-5\le c<(a-1)(b-1),\qquad L=a+b-2,
\]
the actual critical rank-one tangent sum has dimension \(abc\), and there is a bounded integer-grid witness. Write \(r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ \sigma=rL-cE\).

The inputs under Friedland/Workstreams/RECT-H3/2026-12-16 are first-gap-and-widthfree-third/{THIRD,MARKED}.md and five-rows-and-third-width/HIGHER.md at e4a9da0519249347ba7059daf27d2121e06b2634, twelve-sixtyfive-and-seam-atlas/MARKED_FAN.md §1 at 1660eff1a996e3ec08a68beabc19a621409667b0, and their cited inputs. Also used are CROSS_COST §1 with CROSS_LIFTS, INTEGER_CONTACT with BALANCED_HESSIAN §§3–4 and SIXTYFIVE §1, and CONCENTRATION. Only the geometric criteria of those papers are needed here, not an extrapolation of their numerical thresholds.

## 1. Exact intervals

By THIRD take \(E>3b\). The intervals checked by upper47.mjs are
\[
 3b<E\le\left\lfloor\frac{abL}{3L-5}\right\rfloor,\quad
 l=\max\left(2L-5,\left\lfloor\frac{(r-1)L}{E+1}\right\rfloor+1\right),
 \qquad h=\min\left((a-1)(b-1)-1,\left\lfloor\frac{rL}E\right\rfloor\right).
\]
Retain \(l\le h\). These are equivalent to \(E=\lfloor abL/(L+c)\rfloor,\ l\le c\le h\) in this range. The code checks the total against the independent count up to
\(\min((a-1)(b-1)-1,\lfloor abL/(3b+1)\rfloor-L)\) for each \(a,b\), summed over those pairs.

Use the positive, divisible and reduced-denominator predicates exactly as justified in THIRD §1, including square widths. For clarity if \(s=\lfloor E/L\rfloor\), the positive test is
\(E=sL\) or \(E\ge(s+1)(L-s)\): the canonical index then reaches \(s\) or \(s+1\) respectively, and \(s+1\le a\) since \(c>L\) implies \(E<ab/2\le aL/2\). Divisible means \(a\mid r\) or \(2\mid a,\ (a/2)\mid r\). Otherwise strip only a terminal consecutive run with \(c/\gcd(r,c)\le4\), and let \(x\) be the upper endpoint remaining, possibly \(l-1\). A genuine full rank at \(x\ge l\) suffices for the remaining interval: project the third factor surjectively to any smaller dimension there, taking the image of the literal tangent sum. The critical \(r\) stays fixed and the factors can be taken general so the images are nonzero. This is not a monotonicity assumption on contact inequalities.

## 2. Sufficient tests on a remaining interval

* **concentration:** use CONCENTRATION (C) at \(c=x\), trying \(m=1,\ldots,s+1\) for \(s\ge4\). The guard \(sL<E<(s+1)(L-s)\) is explicit. The parameter \(m\) counts exceptional marks, not contact dimension.
* **higher:** choose \(3\le k\le\min(a-1,16)\) with \(b>2k-2\). The core loop tries \(0\le t\le a+k-2\) and takes \(B=b-k,\ d=\lceil(E-t)/B\rceil\ge2,\ T=\lfloor B/d\rfloor\ge k\). It checks the HIGHER §3 base-row requirements with \(p=a-\lceil((a-1)k-t)/T\rceil<a\), namely
\[
 p\ge\max(k,d+(d-1)(k-d)_+,t-k+1),\qquad k(p-1)\ge t .
\]
This is an admissible choice since any unused base rows are allowed in that construction. In the scalar loop write \(f=E-L,\ D=l-L\). Require
\[
 f\ge L,\quad E\le(k+1)(b-1),\quad ((k-1)L-E)D\ge L^2,
\]
\[
 k(b-2k+2)Lf\ge(b-k+1)E^2,\quad
 fDL-L^3\ge(a+k-3)(f^2-L^2).
\]
These are the refined HIGHER §2 bounds at \(l\). In particular for \(Q=E/L,\ u=Q-1\) the discounted bound implies \(k\ge Q^2/u=Q+1+1/u\). Thus both contact sizes are excluded; increasing \(c\) in this interval preserves these tests.
* **contact:** use INTEGER_CONTACT at \(c=x\), trying both selected-count and compressed Hessian exits separately for every \(1\le m<L\), now a contact dimension. In this box \(r>ab/2>2L\). Each integer root suggested by the square root is checked in the quadratic and at its predecessor.
* **marked:** use the full-domain record of §3 below at \(c=x\) and the following integer test. For \(1\le w<L,\ 1\le g\le E-L\), put \(B=L-w,\ p=w+g,\ D=x-L,\ K=\lceil E/(b-1)\rceil\). Require the two necessary conditions of THIRD §3,
\[
 (x-w)g\ge(r-E-D)w+1,\qquad
 B\le b+1-K\ \Longrightarrow\ Dp\ge (r-E-B)w+1.
\]
Let \(t_0\) be the first index satisfying \(t_0(L-t_0+1)\ge E\), and \(\ell=\min(k,1+\lfloor w/2\rfloor)\). By CROSS_COST §1 an actual defect must also satisfy
\[
 kBg+\max(0,1+rw-xp)\le p(E-p)+
 \min\left\{
 k(k-1)\min(g-\lceil g/(t_0-1)\rceil,(E-2(L-1))_+),
 p[k(k-1)-\ell(\ell-1)]
 \right\}.
\]
The test succeeds if no integer pair survives. Dropping the extra restrictions \(g\le(t_0-1)w\) and the no-loss case for \(B\le b-k\) only weakens this exclusion. Here \(r\ge2L,\ 3\le k<a,\ b>2k-2\) as required.

## 3. Marked group certificates

The last branch uses \(k=5\) for \(s=1\) and \(k=6\) otherwise. In each surviving instance put \(u=b-4k>0\). For the integer \(H\) in the log let \(q=\lfloor(E-kH)/u\rfloor,\ v=E-kH-qu\). Take
\[
 k\text{ groups }(4,H,1),\qquad u-v\text{ groups }(1,q,0),
 \qquad v\text{ groups }(1,q+1,0).
\]
These are width, quotient dimension and mark count; the total width is \(b\), quotient dimension \(E\), and exactly \(k\) marks are in different groups and different rows. We require \(1\le H\le4k+a-k-1,\ 1\le q\le\lceil(E-kH)/u\rceil\le k\).

Apply the general ordered-pair differential test proved in MARKED_FAN §1 from MARKED §2, not the ten-row numerical conclusion. In every group of type \((n,H',s')\) take \(an-H'-s'\) unmarked radial products and the indicated coordinate mark if present. Their independence including the mark and the private-cell kernel dimension \(kn-H'+s'(a-k-1)\) are verified. On each ordered pair of groups the script tests zero nullity of precisely the remaining dual differential equations of MARKED_FAN §1, using the same products for a self pair. It checks every distinct pair of present types, the self test for each type, and also two distinct groups of the same type whenever that type has multiplicity at least two. Marked rows can be permuted to rows zero and one, or both zero in a self test. This relabeling and permutation of equal-type groups make the finite certificates sufficient for every required actual pair.

The certificate rows use seeds \(1,\ldots,4\) with the first success retained. All ranks are exact modulo 1009. Nonzero pivot minors lift to characteristic zero, including the charts used for taking kernels. The nonempty opens for all required ordered group pairs pull back by coordinate projections to nonempty opens of a common irreducible product of group data, hence intersect. This is the simultaneous differential statement of MARKED_FAN, not a claim that independently chosen local ranks automatically produce a critical tangent sum. The dominant record together with the incidence exclusion of §2 is what proves that sum has full rank.

## 4. Reproduction and scope

Run with Node.js (no packages):
~~~sh
node upper47.mjs > out
cmp upper47.log out
node upper47.mjs --manifest | sha256sum
node upper47.mjs --certificates | sha256sum
~~~
Both digests are in the log. The manifest consists of comma-separated \(a,b,E,l,h,x,\mathrm{method},k',p'\), one LF-terminated row per nonempty interval in increasing \(a,b,E\) order. Here \(k'\) records \(m\) for concentration, \(k\) for higher and marked, and \(p'\) records \(H\) for marked; unused fields are zero. The first passing \(t\) in the core loop is determined by these data. The marked log additionally gives \(a,b,E,x,k,H,q,v\). The certificates list source and target types after \(a,k\), then same-group flag, seed, columns, rows, nullity, ordered numerically by the first nine entries. The expressions in pair() reconstruct all entries; the seed is reset for each test.

All the scalar integer operations in this finite box are exact in binary64. For example \(a\le47,\ b\le187,\ L\le232,\ r,c,E<9000\); the displayed cleared products, quadratic tests and all integer division numerators are below \(2^{50}\) in absolute value (in the selected test \(H_*<E,\ e\le E L+1\), and the product test is evaluated only for \(e<a\)). Nonintegral rational quotients cannot round across an integer: their distance from one is at least the reciprocal of the positive divisor, larger than the rounding error. In pair() the generator product is below \(2^{47}\); each elimination row gets at most 1050 additions of products of residues before a normalized pivot, so even the multiplication by a pivot inverse stays below \(2^{41}\). Dot products use reduced entries and fewer than 5000 terms. No approximate matrix rank is used.

**C.** Exactly 1,699,694 intervals account for 3,108,036 triples with \(E>3b\). The gates count 347,691 positive, 53,126 divisible, 2,908 entirely reduced, 766,540 concentration, 491,688 higher, 37,694 contact and 47 marked intervals. There are 5,448 triples in stripped tails, accounted for separately from the prefix counts. The 47 marked intervals use 117 distinct ordered systems, at most 432 columns, all of nullity zero.

Every branch thus establishes actual critical tangent rank. A nonzero maximal minor is an integer polynomial of degree at most \(2abc\); successive coordinate interpolation gives a nonzero value on \(\{0,\ldots,2abc\}\). **O.** This finite upper-complement theorem alone makes no assertion on other dimensions or official proof-checker acceptance.
