# A width-free third strip by marked dominance and exact band certificates

**M+C.** In strict rectangular H3 the critical rank-one tangent sum is the entire $abc$-space for every
$$
                         a\ge8,\qquad E\le3b .
$$
The bounded integer witness follows. This statement needs no lower width restriction besides $b\ge a$. Its bounded part checks all the remaining parameter intervals by the explicit methods below; the stated infinite part is not an extrapolation.

Use $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $f=E-L$. Inputs that are not in this packet are under Friedland/Workstreams/RECT-H3 at 770ee67351d44ac9d36489d8f7579c205863e9e1. In particular:
* 2026-12-16/full-second-width-and-small-axis-closure/PROOF.md and its SECOND.md and short and diagonal inputs;
* 2026-12-16/five-rows-and-third-width/{HIGHER,POLES}.md;
* 2026-12-16/half-billion-and-middle-strips/FOLDED_CROSSES.md §§3–4 and 2026-12-16/exact-contact-flags-and-additive-band/EXACT_CONTACT_FLAG.md §3;
* the already proved scalar predicates listed in 2026-12-16/inclusive-boundary-and-narrower-box/{COVERAGE,DEPENDENCIES}.md, identified below.

## 1. Partition

The short and diagonal ranges $c\le L$ and $E\le2b$ are already proved. At $a=8$, POLES covers $b\ge78$ and BAND.md covers the remaining widths. For $a\ge9$, HIGHER covers $b\ge65$. Thus we need only
$$
 9\le a\le b\le64,\qquad c>L,\qquad 2b<E\le3b .
$$
For each such $a,b,E$, let $r=ab-E$. The exact nonempty interval of $c$ is
$$
 \max(L+1,\lfloor(r-1)L/(E+1)\rfloor+1)
  \ \le c\le\
 \min((a-1)(b-1)-1,\lfloor rL/E\rfloor).
$$
For fixed $a,b,E$ a full tangent witness at any value of $c$ projects to a witness at each smaller value of this interval, as in BAND §3.

Use these prior sufficient gates, with the corresponding program labels:
* **normal:** $f\le9$ or $L\ge f^2-2f$, by the normal and AXIS_SUM cases.
* **positive:** $E\le jL$ for the largest $1\le j\le a$ with $j(L-j+1)\le E$, by 2026-12-15/all-canonical-positive-budgets/PROOF.md. The quadratic is nondecreasing up to $a$ for $b\ge a$.
* **divisible:** $a\mid r$ by 2026-12-15/singleton-polynomial-bins-and-divisible-closure/PROOF.md §2, or even $a$ and $a/2\mid r$ by 2026-12-15/omitted-label-and-gale-displacement/cyclic-even.md. The uniform singleton proof uses only $m=r/a>b/2,\ m<b$ and the displayed uniform counts in its §2: these remain true for $a=b$ since $c>L$ and $r<ab$. No unequal-axis inequality is needed in that construction.
* **reduced:** $c/\gcd(r,c)\le4$, by 2026-12-16/affine-fiber-and-split-global-ranks/PROOF.md. After the first three gates, remove just the terminal consecutive run satisfying this condition, possibly empty or the whole interval. Denote by $x$ the last remaining $c$, or zero when the run exhausts the interval.

## 2. Realized joint records

For each remaining interval use $3\le k\le a$ with $b>2k-2$. Each record gate below supplies the dominance needed by HIGHER §1.

* **marked:** MARKED.md, applied with the recorded $M$.
* **higher:** HIGHER §3 with the recorded $t$.
* **fivecore, poles:** the same reserve argument with $B=b-k$, $2B<E-t\le3B$ and $k=5,6$ respectively. Take $p_0=\max(k+1,t-k+1)$ and $T=\lfloor B/3\rfloor$. Require
$$
 0\le t\le a+k-2,\quad p_0<a,\quad (p_0-1)k\ge t,\quad T\ge k,\quad
                     (a-p_0)T\ge(a-1)k-t.
$$
Use the core theorem of FIVECORE.md or POLES.md on the first $k+1$ rows. It realizes general $B$-planes in dimension $E-t$ as the first $k$ row images by an actual rank-one kernel. Extra base rows, if present, have zero core map and coordinate kernel. The first three general images span, so the three-slot lifting of HIGHER §3 and scalar interpolation of SECOND §3 apply unchanged. In particular $t\le p_0+k-1$ is enforced. These are the core statements at arbitrary ambient $a$, not an extension by analogy of the numerical seven- or eight-row bounds.

## 3. Exact scalar and integer tests

With the joint dominance supplied, the **scalar** suffix uses HIGHER §2. At the smallest $c$ of the interval write $Q=E/L$, $u=Q-1$, $U=L/(c-L)$, and use $C_1=Q^2/u$, $C=\max(C_1,Q+(1+U)/u,1+u(1+U)+1/u)$. For small contacts require either $k\ge C$ or
$$
 u\ge1,\quad E\le(k+1)(b-1),\quad
 k\ge Q+1+\max(U,1/u).
$$
For large contacts put $v=k$ if $E\le2(L-1)$, otherwise $v=k(b-2k+2)/(b-k+1)$. Require either $v\ge C$ or
$$
 u\ge1,\quad u/U-1\ge(a+k-3)(u^2-1)/L,\quad v\ge C_1.
$$
These are contradictions to the strict necessary bounds, and they only improve as $c$ increases. The code clears the common denominator $Lf(c-L)$.

The alternative **integer** suffix is evaluated only at $c=x$. Put $D=c-L$, $K=\lceil E/(b-1)\rceil$. In the genuine notation of HIGHER §1, if there is a generic defect then
$$
 1\le w<L,\qquad 1\le g\le f,\qquad p_Z=w+g,\qquad
 (c-w)g\ge(r-E-D)w+1 .                                      \tag{1}
$$
Indeed $g=\dim(Z\cap K_i)\le f$, and FOLDED_CROSSES (4) before dropping the corank gives the final inequality (using $j\ge0$). When $L-w\le b+1-K$, the stronger inequality
$$
                 D p_Z\ge (r-E-(L-w))w+1                       \tag{2}
$$
also holds. Here $m=L-w-j\le b+1-K$ permits the zero-loss branch of EXACT_CONTACT_FLAG §3. Its bound on $(D+j)p_Z$ gives (2) after moving $jp_Z$ to the right and dropping $j(w+r-p_Z)\ge0$, since $r>E$.

Use
$$
 z=\begin{cases}
  0 &L-w\le b-k,\\
  \min(g,\max(0,E-2(L-1)))&L-w>b-k.
 \end{cases}
$$
In either support a defect requires
$$
 k(L-w)g-k(k-1)z+\max(0,1+rw-cp_Z)\le p_Z(E-p_Z).             \tag{3}
$$
For the first case this is HIGHER (1) without discount. In the second use the dual incidence count of FOLDED_CROSSES §3. For each pair of selected domains, their sum has dimension $2(L-1)$, so on the general joint record the two annihilators meet in dimension $\max(0,E-2(L-1))$. Thus the two $g$-planes inside them meet in dimension at most $z$. The cost lost per crossed cell is at most $z$, since that cell annihilates the sum of the two $g$-planes, of dimension at least $2g-z$. There are exactly $k(k-1)$ such cells. The dimension bound transfers by joint dominance, and the same moving-$Z$ charge as in HIGHER §1 gives (3). This argument concerns the actual generic defect family even at full support.

The integer test passes when no $w,g$ meet (1), the applicable (2), and (3). It proves the rank at $x$, hence at every smaller $c$ by projection, not by assuming monotonicity of the charge.

## 4. Finite rank and exhaustive mapping

The manifest generated by third.py has nine space-separated fields per interval:
$$
   a,\ b,\ E,\ c_{\min},\ c_{\max},\ x,\ \mathrm{method},\ k,\ M\text{ or }t.
$$
For an initial whole-interval gate $x=c_{\max}$; unused numerical parameters are zero. The **rank** label calls for a genuine modular certificate at $x$ by BAND.md and quick.cpp, not a dimension count. The rank log records all factors by seed and padding as in that lemma.

There are 72,884 intervals representing 577,074 distinct triples. The marked gate handles 38,935 scalar and 57 integer intervals; 2,282 intervals require a band certificate. At those 2,282 maxima every check passed, with 9,822,596 verified compressed columns, peak live parameter dimension 251, and seeds 1 and 2 used 2,178 and 104 times. These certificates cover 5,863 triples by projection. In total 719 triples in the manifest use the reduced-denominator tail, counted separately from the prefixes. The full method counts, with tails included in each interval's total, are in third_audit.log.

The independent third_audit.py enumerates $c$ directly via $E=\lfloor abL/(L+c)\rfloor$, with $c\ge aL/2$ unnecessary because then $E<2b$. It checks interval endpoints, all selected record and scalar conditions using integer or rational arithmetic, all integer-test exclusions by direct looping, the reduced tails and the exact rank request list. This audit does not replace the separate rank replay. Reproduce in a scratch copy with Python assertions enabled:

~~~sh
python3 -B third.py > third.tsv
awk '$7=="rank"{print $1,$2,$6}' third.tsv > third.txt
g++ -std=c++17 -O3 -march=native quick.cpp -o quick
./quick < third.txt > third.check
cmp third.log third.check
python3 -B third_audit.py third.tsv third.check > third_audit.check
cmp third_audit.log third_audit.check
sha256sum third.tsv third.txt
~~~

The regenerable manifest SHA256 is
~~~text
7462636b627642e25ea980349382034ea4e4f50bf059f6e67d27816ba9ff11d6  third.tsv
75c617695401b8aca1f1ea0a4fa96986c108a2a26bc75660b8520f5db828fee6  third.txt
~~~
Observed single-core run times were 20.748 s for the scalar manifest, 42.899 s for the modular certificates and 1.780 s for the independent manifest audit, not guaranteed timings.

In all branches the conclusion is full genuine critical tangent rank. A nonzero maximal literal minor has integer coefficients and degree at most $2abc$, so repeated coordinate interpolation gives the requested bounded integer-grid witness.

**O.** This width-free result alone does not cover $a=7$ or $E>3b$ beyond the separate inputs. It is not a general solution of H3.

