# Perfect non-equality budgets by two low receiver types

Use $4\le a\le b<c<(a-1)(b-1)$, $L=a+b-2$, $r=\lceil abc/(L+c)\rceil$, $E=ab-r$, $f(i)=i(L-i+1)$, $\kappa_i=E-f(i)$. Suppose
\[
 s\ge4,\quad t=s+1,\quad q\ge2,\quad D=2q+1,\quad
 L=Ds(s-1),\qquad E=tL-2s(s-1),\qquad rL=cE .
\]
Let $W=s(s-1)$, $J=tL-E=2W$. These are genuine interior layers since $\kappa_s=qJ>0$ and $\kappa_t=-s(s-3)<0$. The reduced owner ratio $r/c=(tD-2)/D$ forces $c=Dv,\ r=(tD-2)v$ for a positive integer $v$. Suppose further that
\[
 v\ge2,\quad 2t\le a+1,\quad q\le a-1,\quad r\ge q(a+b-q),\quad
 b\ge 3s+(q-1)t.
\]
Then the original H3 tangent span is full.

**Proof.** Divide the $c$ slices into $v$ packets of $D$ slices, each with two low groups $A_i,B_i$ of size $s$ and $2q-1$ negative groups of size $t$. Each packet uses $2s+(2q-1)t=tD-2$ distinct labels, hence exactly $r$ overall.

Send $q$ whole negative groups to $A_i$ and the other $q-1$ whole negative groups to $B_i$. In addition let $A_i$ send all its ordinary crosses to $B_i$, and $B_i$ send all its ordinary crosses to $B_{i+1}$ cyclically. These are genuine distinct groups and no donor is spent twice. Each $A_i$ receives $qJ=\kappa_s$, while each $B_i$ receives $(q-1)J+2W=qJ=\kappa_s$.

Apply the single-negative theorem with extra rectangles for one incoming negative group, and the multiple-negative theorem for two or more. Their rectangle independence holds: quotient by the target's $s$ first and second factors. All sending group sizes are at most $t\le a-s$, while the sum of the sending sizes is $qt$ at $A_i$ and $(q-1)t+2s$ at $B_i$. Both are at most $b-s$ by the displayed bound on $b$, because $2s\ge t$. Thus all projected second-factor vectors are jointly independent, and the first-factor vectors within any one sending group are independent. The needed minimum-rank condition for $q-1$ also follows by monotonicity of $j(a+b-j)$ up to $a$. In the one-negative instance $q=2$, the number of unassigned labels is $N=r-3s-t$. We need $N\ge\delta=s(s-3)$ for the full additional slack. In fact $N-\delta=(a-t)(b-t)-3s\ge s(2s)-3s\ge0$ since $a\ge2t-1$ and $b\ge3s+t$.

For clarity on gluing: initially each prescribed group lies on its own third-axis basis vector. All $r$ genuine third-axis arms are factored out first. In that quotient the negative slices are full, and the only remaining dual spaces are precisely the $\kappa_s$-dimensional ones at the low slices. For every sending group move its third vectors to its own coordinate vector plus $\epsilon$ times distinct scalar multiples of its designated target vector. Each used relation cancels on its own slice, and dividing by $\epsilon$ gives its prescribed genuine transfer in the target slice only. Cross-only sources use the two opposite occurrences of a crossed tensor. The verified local rank opens coexist on the common generic pair space, which is irreducible. The augmented equations therefore give full rank at zero and a full minor persists at some nonzero $\epsilon$. The original rank-one factors have thus been respected, even when a slice is both sender and receiver. The usual nonzero-minor grid lemma gives the fixed integer factors.

## Explicit family with no axis dividing the critical rank

For every integer $n\ge0$, set
\[
 s=735n+47,\quad q=2,\quad D=5,\quad P=5s+3,\quad
 a=3P/7,\quad L=5s(s-1),\quad b=L+2-a,\quad
 v=3b/7-s(s-1),\quad c=5v .
\]
Then $s\equiv47\bmod49$ gives $P\equiv42\bmod49$, $a\equiv4\bmod7$, $L+2\equiv4\bmod7$, so $a$ and $v$ are integers. We have
$ab=P(3b/7)=P(v+s(s-1))$ and $L+c=5(v+s(s-1))$. Thus $abc/(L+c)=Pv$ exactly, $r=Pv$, $E=P s(s-1)=tL-2s(s-1)$ as required. Since $s\ge47$, $2t\le a+1$, $a<3s$, and $b>4s(s-1)>a$, in particular $b\ge3s+t$. Also
$c-b=8b/7-5s(s-1)>0$: using $b=5s(s-1)+2-a$ and $a<3s$ one obtains $7(c-b)>5s(s-1)-24s>0$. Hence $v\ge2$. The critical bound $c<(a-1)(b-1)$ follows from $r/c=P/5>1$ at exact budget, which gives $L+c<ab$ and hence $c<(a-1)(b-1)+1$; more explicitly $ab-L-c=(P-5)(v+s(s-1))>1$. Finally $r>ab/3\ge2(a+b-2)$ since $b\ge a\ge12$.

None of the three dimensions divides $r$. For $c$ this follows from $P\equiv3\bmod5$. For $a$ use $E/a=7s(s-1)/3$ and $s\equiv2\bmod3$. For $b$ use $s\equiv2\bmod5$ and $a=3P/7\equiv2\bmod5$, so $b\equiv0\bmod5$ but $E\equiv1\bmod5$. Moreover the minimum third-axis perfect split has width $5$ and $P>a$ owners. This is an infinite example of the mixed transfer, not a claim of historical novelty for each triple.
