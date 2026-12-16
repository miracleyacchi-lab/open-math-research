# The high third-axis flank at widths of at least four first axes

**M+C.** In strict rectangular H3 the full actual critical tangent span and integer witness hold at
$$
               25\le a\le47,\qquad b\ge4a,\qquad c>L+b.
$$
Use PROJECTIVE_RECORD, FORTYEIGHT §1 and their stated geometric inputs. The outer reduction $b\ge400a$ under $c-L\ge b/3$ is LINEAR_MIXED in 2026-12-16/seven-eight-closure, and $E\le3b$ is HIGHER in 2026-12-16/five-rows-and-third-width (here $b\ge100$), both relative to e4a9da0519249347ba7059daf27d2121e06b2634 in Friedland/Workstreams/RECT-H3. We also use HIGHER §§1–2, EXACT_CONTACT_FLAG §3 and the earlier canonical equality and nonnegative-budget results at those same dependencies. No low third-axis construction is assumed for this strict high flank.

Write $L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r,\ Q=E/L,\ D=c-L,\ U=L/D$. We may assume $E>3b,\ 4\le X=b/a<400$. Write $s=\lfloor Q\rfloor$, $Y=E-sL,\ W=s(s-1)$. We need only $0<Y<L-s(s+1)$, and
$$
 Q>3b/L>2,\qquad Q\le ab/(L+c)<\frac a{3+2(a-2)/b},
 \qquad 3s+1\le a,\quad 2\le s\le15.
$$

## 1. The width exit

For $s\ge8$ use $Y^2+2WY\le3LW$ as a sufficient criterion. This is the construction of FORTYEIGHT §1 with $M=3$ throughout; the checks use $L\ge5a-2$ instead of $2a-2$.

In its §1.1 use the 12-template bound. Greedy placement needs only $u>48$ there, immediate from $u>J-2$ and $J>s(s+1)$. The forbidden sum is $<c$ since $c>L+b$. Use $b_{\min}=\max(4a,s(s+1)+3-a)$ in the sum-of-squares and exterior comparisons if $a\ge3s+2$. If $a=3s+1$ the short fallback $Y<W,\ L\le2(W+Y)$ cannot occur: the inequality above for $Q>s$ implies $b>2s(a-2)>4W$. In §§1.2 and 1.3 use the same chain, matching, exterior and fixed-space comparisons, applied at their lower endpoints with $5a-2$. Every joint projected case now satisfies $a\ge2s+M$, so the two-owner proof suffices. The function construction checks all these scalar comparisons. The resulting tangent claim uses the same actual divided columns and exterior incidence, not a new abstract packing inference.

## 2. A tighter HIGHER scalar comparison

Use precisely the notation of HIGHER §§1–2, setting $u=Q-1>1$, $\gamma=c/L=1+1/U$, $x'=w/L$, $y=g/w$. Assume actual joint record dominance for $3\le k<a,\ b>2k-2$, as proved under (P) in PROJECTIVE_RECORD. Put $K=\lceil E/(b-1)\rceil$.

If $m+j\le b-k$ and $m\le b-K+1$, then a defect requires
$$
                      k<Q+1+\max(U,1/u).
$$
This is HIGHER (2): the only use of its surrogate $K\le k+1$ was to ensure the exact small-contact estimate, which follows directly from the stated bound on $m$.

Otherwise $w=L-m-j\le a+\max(k,K-1)-3$: use $m+j>b-k$ in the first failure or $m>b-K+1$ in the second. Write $0<x'\le\lambda<1$ for an upper bound. HIGHER (1) holds with the weakened factor $\eta=1-(k-1)/(b-k+1)$ also when the actual factor is one. We give a bound avoiding the monotonicity gate (3) there. For $y\ge u$ we already have $\eta k<Q+1+1/u$. Otherwise HIGHER (4) gives $\eta k<F(y)$, and its exact difference from $F(u)$ is
$$
 F(y)-F(u)=\frac{x'}{(1-x')u}(u-y)\left(u-\frac{y_*^2}{y}\right),\qquad
 F(u)=Q+1+1/u,\qquad y_*^2=1+(u/U-1)/x'.
$$
Here $u>U$ since $Q>3/(1+1/4)$ and $U<L/b<1.25$. For $0<y<u$ the expression $(u-y)(u-y_*^2/y)$ is bounded by $(u-y_*)_+^2$: it is nonpositive for $y_*\ge u$, and otherwise its maximum occurs at $y=y_*$. Thus a defect in this branch requires
$$
 \eta k<Q+1+1/u+
  \frac{\lambda}{(1-\lambda)u}
  \left(u-\sqrt{1+(u/U-1)/\lambda}\right)_+^2 .
$$
This uses only the joint-domain fibre bound with the actual moving-annihilator charge of HIGHER. In particular it does not assert that the two arms at a mark or the cross cells of two marks are independent.

## 3. Rational cover and use of the projective columns

The replay uses $a_-\le a\le a_+$, $x\le b/a\le z$, $L_-=1+x-2/a_-$ and $L_+=1+z-2/a_+$. The variables a,A in the code are the first-axis bounds, not the two axes. Impose
$$
 \begin{split}
 Q_0&=\max\{s,3/(1+(1-2/a_+)/x),\mathrm{lo}\}<Q,\\
 q&=\min\{a_+/(3+2(1-2/a_-)/z),s+1-s(s+1)/(a_+ L_+),\mathrm{hi}\}\ge Q.
 \end{split}
$$
The optional ratio pieces use $\mathrm{lo}<Q\le\mathrm{hi}$. Width is checked using $(q-s)((q-s)a_+L_++2W)\le3W$. Otherwise put $b_0=a_-x$, $G=1+1/x$, $K_*=\lceil qG\rceil\ge K$. With $E+\theta=abL/(L+c)$, $0\le\theta<1$,
$$
 \xi_*=\min\{qG/a_-+1/(a_-b_0),\ 1/(2+1/G)\}
 \ \ge (E+\theta)/(ab),\qquad U_*=\xi_* /(1-2\xi_*)\ge U .
$$
Take $u_0=Q_0-1$, $k=\lceil q+1+\max(U_*,1/u_0)\rceil$ and $\lambda=(a_++\max(k,K_*-1)-3)/(a_-L_-)$. The replay tests §2 using $Q\le q$, $u\ge u_0>U_*$, $u\le q-1$, $b\ge b_0$, and rounding the square root **down** by integer square root at scale $10^6$.

For the joint record use balanced column dimensions $q_j$ with sum $E+k$. Indeed
$$
 d_{\rm lo}=\max(3,Q_0(1+(1-2/a_-)/z))+k/(a_+ z)
  <(E+k)/b\le d_{\rm hi}=q(1+(1-2/a_+)/x)+k/b_0 .
$$
For every integer $j$ with $\lfloor d_{\rm lo}\rfloor\le j<\lceil d_{\rm hi}\rceil$, treat $j<(E+k)/b\le j+1$. The columns have dimensions $j$ and $j+1$, the latter with fraction at least $\alpha=\max(0,d_{\rm lo}-j)$. The upper value $d=j+1$ is used even for an output of smaller actual dimension.

Evaluate each of the three capacities of PROJECTIVE_RECORD at the lower axis $a_-$ for each column size $j,j+1$, obtaining nonnegative $l_*\le h_*$. Their sum over all columns **other than any given output** is at least
$$
                (l_*+\alpha(h_*-l_*))\,b_0-h_* .
$$
Indeed first sum these lower bounds over all columns and subtract at most the larger lower bound from that proxy sum. Compare with the required totals $(k-1)^2$, $(k-1)d(a_+-k)$ and their sum. Hence (P) holds simultaneously for every output, yielding actual full-domain dominance. The two scalar comparisons of §2 then contradict a generic defect.

**C.** Run python3 projective_cover.py with assertions enabled. Its 100 construction endpoint groups and 1,172 cover leaves (216 empty, 92 width, 862 projective and two further sixteen-piece ratio splits) give a proof by exact inequalities, not finite-format rank sampling. A full actual tangent minor is nonzero, so the earlier literal-minor interpolation gives the specified integer-grid witness. **O:** This high-flank statement alone does not assert the complementary range $c\le L+b$ or the narrower $b<4a$.

Use [BRAID_WINDOW](BRAID_WINDOW.md) of this packet for the separate t≤b branch. The frozen FORTYEIGHT/HALL_WINDOW inputs are at `58927f725f961e631b70391e5c009c50cb93fe14`.
