## All first directions simultaneously, including zero first projection

Put $t=F-f$, $y=B-f$. For $0\le d\le L-2$ we have
$$
 A(s-t)_+(y-t)_+\le s(d-s)+yf. \tag{4}
$$
Indeed for **every** first direction $v$, the restriction $T(v,Y_i,Z_i)$ is a bilinear form of rank at most $t$. A larger rank $l$ would produce an $(f+l)$-minor of $M(x_i+\tau v)$ with nonzero leading coefficient in degree $l$, using an $f$-pivot and the $l$-minor in the complementary kernel block. Lift $P_i$ linearly to $Z_i$. Thus the restriction of any ordered basis of $P_i$ at $v$ to $Y_i/\langle y_i\rangle$ gives a matrix of size $s\times y$ and rank at most $t$. For fixed $Y_i$ the matrices for a basis of the $A$ first directions are independent coordinate blocks on the space of arbitrary ordered $s$-tuples in the own quotient. The codimension is therefore at least $A(s-t)_+(y-t)_+$, by the ordinary rank-stratum dimension. Passing to independent tuples then quotienting frames preserves this lower bound. Requiring a general $d$-plane $K_i$ to contain such an $s$-plane allows $s(d-s)$ parameters in the Grassmannian flag, and choosing $Y_i$ allows $yf$. This proves (4). More sharply, using a basis adapted to $X_i$, the first $n$ blocks must vanish by the fixed-fiber argument. Thus one can replace the left side by $nsy+(A-n)(s-t)_+(y-t)_+$ at cost $n(A-n)$ on the right.

**Example, all-scale rank dichotomy.** In the band $a\ge5$, $b\ge300a$, $7/10\le D=d/L\le3/4$, any generic obstruction must satisfy
$$
 B-f<100A \quad\text{or}\quad
 \min\{s,B-f\}\le 200(F-f)\le \frac{200F}{\lfloor r^{1/A}\rfloor}.
$$
Thus at fixed $a$ it is impossible for both $s$ and $B-f$ to stay at least a positive fraction of $b$ on an unbounded sequence in that band, even if the first projection is zero. This is not an exclusion of all ranks.

To see this, $c/L>ab/(E+1)-1>1.84$ by the ceiling bound and $E+1\le(7/4)(b+a-2)+1$. Thus $c>E$, so $p<c$. Put $h=r-c$ and $C_*=c/(c-L)<2.20$. We have $w>0$ as otherwise every member of $P$ kills every first mark. The movement inequality in uniform-high-rank-contact/PROOF.md, using $d_k\le d$, gives
$$
 \nu+hp-rs+(r-w)j\le w(d-s).
$$
Since $h=cD+\sigma/L$, this implies $(c-w)s>(c-L)Dw$, hence $d-s<cD(L-w)/(c-w)$. By $f\le w$, $L-w\le y+A$. If $y\ge100A$ then setting $v=(c-w)/(c-L)\in[1,C_*]$ gives
$$
 (d-s)/y+f/s<1.01 C_*D/v+v/D .
$$
By convexity in $v$ the right side is at most the larger of $1.01(2.20)(3/4)+10/7$ and $1.01(3/4)+2.20(10/7)$, both below $3.96$. But if $\min(s,y)>200t$, (4) after division by $sy$ would require the left side to be at least $4(199/200)^2>3.96$, impossible. Inequality (1) also gives $n\le3$ whenever $y\ge100A$ in this band, since $n(A-n)/(sy)\le n/100$.
