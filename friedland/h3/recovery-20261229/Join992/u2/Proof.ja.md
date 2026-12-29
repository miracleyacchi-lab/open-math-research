# U2 の大きな第二辺に対する境界の改善

## 対象と結論

旧版の元の U2 入力で定義されている非該当条件と CurrentP71.hard を保つ。
\(5\le a,\ b\ge25000\) とし
\[
 L=a+b-2,\quad r=\left\lceil\frac{abc}{L+c}\right\rceil,
 \qquad e=ab-r,\quad d=e-L,\quad s=e\bmod d,\quad m=\lfloor e/d\rfloor .
\]
残り得る場合には
\[
 34\le d,\qquad b<\max\{25000,T(T-2+d)d\},\qquad
 T=\lfloor(d+1)/2\rfloor .
\]
さらに \(10d\le b,\ d^2\le e\) のとき
\[
 2a\le d+2,\quad (d+7\le 3a\ \Longrightarrow\ 2s+2\le d),
 \quad (d=2a-2\ \Longrightarrow\ 2e\le a(a-2+d)d).
\]

## 1　剰余の下限と上限

Scope990 の shortSecond_of_raw から \(d\ge32\) である。ここからは
\(10d\le b,\ d^2\le e\) を仮定する。元の residual40 より \(4a<b\)、
先行する境界の補題から \(a-2\le s\le d-(a-2)\) である。
\(m\ge d, e\le 2b\) であり、covered42 に入らないので \(\gcd(d,e)=1\)。
従って \(d=2s\) は不可能である。\(d=2s+1\) は dedicatedCovered47 の
\(p=1\) に入る。\(d+7\le3a\) で \(2s>d\) なら
\(t=d-s,\ k=1,\ z=2s-d-1\) として
\(s=kt+(z+1),\ 1\le z+1\le a-3\)。
さらに \(1+t+z\le m,\ 3m+2\le b\) なので borderCovered49 に入る。
これにより \(2s+2\le d\) であり、\(s\ge a-2\) から \(2a\le d+2\) も得る。
\(d+7>3a\) のとき後者は \(a\ge5\) より直接従う。

## 2　境界 d=2a−2 での分数

第1節により \(s=a-2\)。互いに素なので \(a\) は奇数である。
\(q=a-2\) と置くと \(q^2\equiv1\pmod d\) であるから
\(p=\lfloor qe/d\rfloor\) は \(dp+1=qe\) を満たし、\(p\le b\)。
\(K=a(a-2+d),\ H=(a-1)d-1,\ h=r-c\) とする。
\(r+K=(a-1)e\) なので
\[
 dr+Kd=eH+e,\qquad dr\le eh.
\]
後者は臨界値の天井から得られる \(ce\le rL\) による。
\(e<Kd\) は covered42 の非該当条件である。
\(Kd<2e\) を仮定する。このとき \(H\le h\) である。

\(x=Kd-e\) は正で \(x\equiv a\pmod d\)。\(x\ge d\) なら
\(x\ge d+a\) なので \(qx\ge H\)。一方で
\[
 d(pH)+H=d(qr)+qx.
\]
よって \(qr\le pH\le ph\)。\(pd\le qe\) でもあるので
\(\lceil pd/e\rceil r\le ph\)。これは元の有限幅判定
Gale.U2NativeWidthTest1225 に幅 \(p\) を与え、rim42 の非該当条件に矛盾する。
従って \(0<x<d\) から \(x=a\)。すると \(a\mid e\) となり
CurrentP71.hard に矛盾する。以上から \(2e\le Kd\) を得る。

## 3　幅と d の下限

\(e\ge T(T-2+d)d\) を仮定すれば \(e\ge d^2\ge32d\)。
\(4a<b,\ e+2=a+b+d\) を使えば \(10d\le b\) となる。
従って第1節により \(a\le T\) または \(d=2a-2\)。
前者なら \(e<a(a-2+d)d\) に矛盾する。後者なら \(T=a-1\) であり、
\(a(a-2+d)<2T(T-2+d)\) と第2節から矛盾する。

\(d=32\) では \(T=16\) なので幅の上限が \(25000\) を下回る。
\(d=33\) では \(a\le16\) だと \(e<16\cdot47\cdot33=24816\) となる。
従って \(a=17\) であり、第1節から \(s=15\)。これは \(3\mid d,3\mid e\) と
なるため不可能である。いずれの議論も \(d\) 自体の一律上限を与えない。

## 補助計算

check-boundary.py は従来の幅の制限を起点として独立に整数を列挙する。
boundary.log の列0から5は順に剰余の両端、最大公約数、border、
dedicated、有限幅、整除の条件で除外した件数、列6はこれらの条件を通過した件数。
d=32 で最後に残る一件は \(a=17,b=25504,c=407506,r=408017,e=25551\) で、
\(e=17\cdot1503\) として除外する。d=34 で通過した二件は
この条件群の限界を示す。U2 全条件に対する未解決件数を意味せず、反例ともいえない。
