# 公式H3からの逆向き接続：第一軸48以上

寸法、格子、接行列は統合本文 §§1–4 と同じ。ここで \(Q=E/L\)、\(s=\lfloor Q\rfloor\)、\(Y=E-sL\)、\(W=s(s-1)\) とする。幅構成での \(s\) は標点数ではない。先行分岐を適用した残域から始める。従って \(a\ge48,\ c\ge L+5,\ E>3b\)。独立な旧定理の適用は次を意味する。該当条件下で一つの配置の接行列が全射となり、そうなら統合本文 §2 に戻る。数値的な領域分割だけでは全射にはならない。

1. \(a\ge1000\) は FIRST_1000。\(142\le a\le999\) は BALANCED_HESSIAN。\(100\le a\le141\) は HUNDRED。後二者の内部で \(b\ge100a\) は SEVEN_EIGHT に含まれる外幅定理に委ね、残り \(b<100a\) をそれぞれの比較で処理する。
2. \(65\le a\le99\) は SIXTYFIVE。\(b\ge400a\) は外幅定理、それ以外を SIXTYFIVE の幅・短ビン・submersion・mixed 比較で処理する。
3. \(48\le a\le64\) は FORTYEIGHT。\(b\ge400a\) は外幅定理。\(4a\le b<400a\) かつ \(3(c-L)\le b\) は HALL_WINDOW。その他は基準稿の標準等号・正予算の退出定理を先に適用し、残りだけを幅、FOLDED_CROSSES、submersion、mixed、mixedL の有理箱に渡す。

留意点：FORTYEIGHT の内部で次の三つの端点は数式から直接従う。
\[
 Q< a/2,\qquad 2s+1\le a,\qquad
 Q=s+Y/L,\quad 0<Y<L-s(s+1)
\]
最後は標準等号・正予算退出**後**にだけ成り立つ。最初の不等式は \(c>L,\ E\le abL/(L+c),\ b<L\) から。整数性で \(s<a/2\) が第二式を与える。加えて \(E>3b\) と \(L<2b\) より \(s\ge1\)。

有理箱 \(a_-\le a\le a_+,\ x\le X=b/a\le z,\ \ell<Q\le u\) で、\(\theta=abL/(L+c)-E\in[0,1)\) と置く。\(D_0=1/3\) を \(x\ge4\) のとき、その他は \(0\) とする。HALL_WINDOW 退出（先に \(c-L\le4\) を除いた）により \(c-L>D_0 b\)。従って真の \(Q\) は
\[
\begin{aligned}
Q &>\max\left(\ell,s,\frac{3}{1+(1-2/a_+)/x}\right),\\
Q &\le \min\left(u,\ s+1-\frac{s(s+1)}{a_+(1+z-2/a_+)},
     \frac{a_+}{2(1+(1-2/a_-)/z)+D_0}\right).
\end{aligned}
\]
前者は \(E>3b\) と \(Y>0\)、後者は \(Y<L-s(s+1)\)、\(Q+\theta/L=ab/(L+c)\)、\(L/b=1+(1-2/a)/X\) から。従って下端が上端以上の箱は空。比率分割は左開右閉で継ぎ目の点を失わない。幅・対角条件に等号があるときは比較スクリプトの弱不等号の側に入れ、全射小行列への接続は幾何証明の側で行う。

**証拠の範囲。** ここで厳密にしたのは最終命題への領域分割と有理箱への入力。混合出口は同一標点での選択・相関切断補証を使う。幅出口と submersion は各対応する補証と固定入力を使う。FORTYEIGHT の有理数再現（1,439外箱、分割後7,384末端、395構成比較）は先行 [算術監査](../../PaperProofFromH3-Projective/Fortyeight/AUDIT.md) を参照する。上記の先行退出定理すべての独立再証明、および第一軸48未満の残りをこのメモで主張しない。

## 数値における mixed と大幅出口の所在

再現した末端7,384箱を固定分類器の判定別に数えると、空617、folded 30、幅3,221、submersion 2,578、mixed 834、mixedL 104。これは箱の数であり、互いに素な整数形式の個数ではない（閉じた縦横比境界では重複し得る）。大 \(s\) の幅構成が必要とされ得る \(s\ge20\) の幅箱は41個で、\(s=20,\dots,27\) の順に \(6,5,6,7,4,4,5,4\)。そのいずれも粗い上界 \(Y\le(u-s)[a_+(1+z)-2]\) だけでは \(Y\ge W\) を排除しない。有限箱の数は、実際の接行列の計算の数ではない。

混合選択の場合、箱で \(M_0\ge m/a,\ h\ge H/m,\ M_0\le x-1\) を得たなら \(m\le b-a\)。長選択では \(k=\lceil (x-1)a/2\rceil\)、\(\rho=\lceil(a-2-h)m+(x-1)a/2\rceil\) と置く。\(a>h+2\) なら \(\rho>0\)、\(H+\rho\le (a-2)m+k\)、また \(a-2+2(k-1)<ax-2\le b-2\)。\(r>ab/2\) と \(k<(b-a)/2+1\) から \(r-(a-2)-k>(a-1)b/2-a/2+1\ge b\)（この軸帯）。従って混合選択の必要条件を同じ幾何に適用できる。短選択なら \(k=0,\ \rho=\lceil(a-h)m\rceil\) として \(H+\rho\le am\)、\(\lceil(H+\rho)/a\rceil\le m\le b-a\) から TORUS の全平面選択を適用する。いずれも \(N\ge2\rho\) は有理箱側で別途検査する。

再現：先行の [固定ソース一式](../../PaperProofFromH3-Projective/Fortyeight/frozen) を BoxScope/frozen に置き、assert を無効化せず `python3 BoxScope/classify_width.py`。ハッシュと 7,384 末端の列のダイジェストを確認した上で、出口別の数を出力する。

固定幾何原稿： [FORTYEIGHT](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/fortyeight-and-hall-windows/FORTYEIGHT.md) ／ [SIXTYFIVE](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/twelve-sixtyfive-and-seam-atlas/SIXTYFIVE.md) ／ [HUNDRED](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/eleven-hundred-and-fourth-gap/HUNDRED.md) ／ [BALANCED_HESSIAN](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/balanced-hessian-and-third-gap/BALANCED_HESSIAN.md) ／ [FIRST_1000](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/small-axis-and-width-free-reductions/FIRST_1000.md) ／ [SEVEN_EIGHT（外幅の参照元）](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/seven-eight-closure/SEVEN_EIGHT.md)。
