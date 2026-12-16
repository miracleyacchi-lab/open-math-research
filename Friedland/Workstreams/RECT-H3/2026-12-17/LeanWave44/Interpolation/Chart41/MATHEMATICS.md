# One packet for every integral leading rate: $p=j(q-1)$

## Claim and scope

For every integer $j\ge2$ and $q\ge6$,
\[
 T\big(j+1,\ j(q-1)+1,\ q;\ j(q-1),0,0,j+1\big).            \tag{1}
\]
Here $T$ is the actual complex three-factor tangent column spanning
property with the listed number of full owners and additional pure
arms on each of the three factors. This paper argument is neither a
finite-rank experiment nor a claim of an already compiled Lean module.

Put $N=q-1$ and $I=\mathbf Z/N$. Write $A i=i+1$ and $B i=i+2$.
Then $A,B$ are permutations, $Ai\ne Bi$, and if $h=Ai$ or $h=Bi$,
then $i\notin\{h,Ah,Bh\}$ since $N\ge5$.

Use $j$ colors $D=\{0,1\}\sqcup D'$ and put
$H_1=B$, $H_d=A$ for $d\ne1$. Choose pairwise distinct nonzero
$t_i$ and extra scalars $w_d$ ($d\in D'$), all distinct from the
$t_i$ and each other. Consecutive positive integers suffice. Define
\[
 u_{i0}=t_{Bi},\qquad u_{i1}=t_{Ai},\qquad u_{id}=w_d \ (d\in D'),
 \qquad \lambda_{id}=\frac{u_{id}-t_{Bi}}{t_{Ai}-t_{Bi}}.
\]
For each $i$, these slopes are distinct, with
$\lambda_{i0}=0,\lambda_{i1}=1$.

Index the first coordinates by $D\sqcup\{*\}$, the second by
$(D\times I)\sqcup\{*\}$, and the third by $I\sqcup\{\infty\}$.
For a first-coordinate vector $v$ use
\[
 O(s,t;v)=st v_0-(s+t)v_1+v_*,\qquad
 C_d(v)=\begin{cases}0&d=0,1,\\v_d-v_0&d\in D',\end{cases}
 \qquad X_{id}(v)=O(t_i,t_{H_d i};v)+C_d(v).
\]
Interpret $X_{id}$ by its actual coefficient vector, with no complex
conjugation. Write $V(s)$ for the vector with entries $1,s,s^2$ at
$0,1,*$ respectively and entry $1$ at each extra color. Then
\[
 X_{id}(V(s))=(s-t_i)(s-t_{H_di}).
\]
The common kernel of the $j$ forms $X_{id}$ for fixed $i$ is exactly
$\mathbf C V(t_i)$: subtract the first two to solve for $v_1=t_i v_0$,
then $v_*=t_i^2 v_0$, and the remaining equations give $v_d=v_0$.

## The literal points and extra arms

Use the $jN$ true owners
\[
 \big(X_{id},\, e_{(d,i)},\, e_i+\lambda_{id}e_\infty\big),
\]
and $j+1$ pure third arms attached to the first two factors
\[
 (e_d,e_*-\textstyle\sum_{i\in I}e_{(d,i)})\quad(d\in D),
 \qquad (e_*,e_*).
\]
Let $F_y(k)$ denote the vector of first coordinates of an annihilating
tensor at second and third slots $y,k$. Write $f(k)=F_y(k)$ and
$g=f(\infty)$. Second-factor velocities give, for **every** row $y$,
\[
 X_{ie}(f(i))+\lambda_{ie} X_{ie}(g)=0\quad(i\in I,e\in D).       \tag{2}
\]
In the row $y=(d,i)$, the first- and third-factor velocities give
\[
 f(i)+\lambda_{id}g=0,\qquad X_{id}(f(k))=0\quad\text{for all }k. \tag{3}
\]
Equation (2) at $i$ minus (3) tested against each $X_{ie}$ kills
$X_{ie}(g)$ when $e\ne d$, by distinctness of slopes. At $e=d$ use
(3) at infinity. Thus $g=\rho V(t_i)$.

## Elimination of the one remaining anchor

Set
\[
 h=H_d i,\quad x=f(h),\quad s=t_i,\ t=t_h,\quad
 a=t_{Ah},\ b=t_{Bh},\ z=t_{H_d h},\quad u=u_{hd},\
 \lambda=\lambda_{hd},\quad U=t x_0-x_1 .
\]
We have $s\notin\{t,a,b,z,u\}$ by the two shifts and the choice of
extra scalars (the list may have repetitions). The two basic colors
of (2) at $h$ give
\[
 (a-b)U=O(t,a;x)-O(t,b;x)=\rho(s-t)(s-b).                         \tag{4}
\]
Subtract the $d$-color equation (2) at $h$ from the $d$-owner
equation (3) at $h$. The correction $C_d(x)$ cancels, and
$C_d(g)=0$, giving
\[
 (s-z)U=O(s,t;x)-O(t,z;x)=\lambda \rho(s-t)(s-z).                 \tag{5}
\]
Cancel $s-z\ne0$ in (5), multiply by $a-b$ and substitute
$\lambda(a-b)=u-b$. Comparison with (4) gives
$\rho(s-t)(s-u)=0$. Hence $\rho=0$. The same calculation includes
both basic colors: for $d=0$ or $1$, $z$ is $a$ or $b$ and $u$ is
the opposite one.

Equation (2) now implies $f(k)\in\mathbf C V(t_k)$ for all finite
$k$. The owner equation (3) kills every such entry except at $i,h$;
the first equation in (3) kills $f(i)$ as well. Each true owner row
is therefore supported solely at its destination $h=H_di$.

## Last row and simultaneous global rank

The extra arms impose, for every third coordinate $k$,
\[
 (F_*(k))_d=\sum_i (F_{(d,i)}(k))_d,\qquad (F_*(k))_*=0.         \tag{6}
\]
Thus $F_*(\infty)=0$. Applying (2) to the last row and then (6),
$F_*(k)$ is a multiple of $V(t_k)$ with zero star coordinate, so
vanishes since $t_k\ne0$. For each $d,i$ evaluate (6) at $k=H_di$.
The only possible surviving summand is the $i$-th, since $H_d$ is a
permutation. Its $d$-coordinate vanishes, and that coordinate of
$V(t_k)$ is $1$ or $t_k$, both nonzero. This kills its full vector.
The entire annihilator is zero, proving (1).

## Transport price and limits

Let $A_0=j+1$, $B_0=j(q-1)+1$, $p=j(q-1)$ and $z_0=j+1$. Then
$A_0+B_0-2=jq$,
$A_0B_0q=p(A_0+B_0-2)+q(p+z_0)$, $p\ge q$ and
$q+p\le\min(A_0,B_0)q$. By the checked two-axis extension
(PairDualSupply39, manifest
982c4b040210faf5194a7de2795e7e8a89745ffc80b921f39b1a16bc6848a693),
(1) gives a packet for every
\[
 a\ge j+1,\qquad b\ge j(q-1)+1,\qquad
 abq\le j(q-1)(a+b-2)+qR .
\]
If such packets and already established compatible packets have
combined width $c$ and owner sum at most the common $R$, actual
splitting and grid descent apply. A price inequality alone, without
the width and owner allocation, does not settle H3. The construction
makes no assertion about the complementary parameter range.
