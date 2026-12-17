# STATIONARY_FOURIER：小第一空間の同時符号化を実際の列に分解する

## S0. 入力・出力

元稿 d6821a71 の短バッチ。複素体上で \(a\ge q+3,\ e<b,\ qe\le b\)、
\(q\ge1,\ t=qe+s\le r,\ 0<s<e,\ tb\le e(ab-r)\) とする。
\(s=0\) は整数部分だけの別補題で、以下では除く。\(Z=\mathbb C^e\) を符号空間、
\(V,W\) を \(a,b\) 次元の二因子とする。本節は、選択 \(t\) 標点を含む
実際の放射積を作り、列ごとの明示ピボットを経由して、
純第二腕の関係を共通の二周期再帰に渡す。最後の全ラベルへの一般化は
S8 に明記する。

\(E_i\ (i\in\mathbb Z/e)\) を \(Z\) の基底、\(f_j\ (j\in\mathbb Z/b)\) を
\(W\) の基底とする。\(\xi=\exp(2\pi \mathrm i/e)\), \(\zeta=\exp(2\pi \mathrm i/b)\)、
\(v_i=\xi^i\)、\(\varphi_k=\sum_i v_i^kE_i\)。
\(I=\{\lfloor \ell e/s\rfloor:0\le\ell<s\}\) は \(s\) 個の添字、
\(d=\lfloor b(e-s)/e\rfloor\in[1,b-1]\)、
\(D=\{\lfloor \ell b/d\rfloor:0\le\ell<d\}\) は \(d\) 個の添字。
\(e-s\ge1,\ b>e\) より \(d\ge1\)。
\(T E_i=v_i E_i\) なので \(T\varphi_k=\varphi_{k+1}\)。

## S1. 仮のパラメータ選択と有限除外を分ける

**補題。** \(\lambda_j=v_j\) (\(0\le j<e\))、\(\lambda_j=\lambda_*\)
(\(e\le j<b\)) を、すべての \(r_j=\zeta^j/\lambda_j\) が相異なるよう選べる。
ここで \(\lambda_*\ne0\) は全後半列に共通で、全 \(v_i\) と異なる。

**証明。** 前半 \(e\) 列の \(r_j\) の偏角を \(2\pi\) で割った値は
\(j(1/b-1/e)\) で、隣接差は負、全範囲長は \(<1\)。
したがって法1で相異なる。後半 \(b-e\) 列の比は
\(\zeta^j/\lambda_*\) で、\(\lambda_*\ne0\) なら相異なる。
前半列 \(i\) と後半列 \(j\) の一致は
\(\lambda_*=\zeta^{j-i}\xi^i\) のときだけ。これら有限個と \(0,v_i\)
を除けばよい。これは後で選ぶ \(u\) に依存しない。

**補題。** \(u_j=u\zeta^j\), \(\eta_j=u_j/(u_j-\lambda_j)\) とおくと、
\(u=0\)、\(u_j=\lambda_j\)、\(u_jv_i=1\) の有限個を除いて、
全 \(\eta_j\) は有限・非零・1と異なり、互いに相異なる。
**証明。** \(ur_j\ne0,1\) と分数線型変換 \(x\mapsto x/(x-1)\) の単射性。
\(u_jv_i\ne1\) は S6 で使う。S7 の閉路条件も有限個なので最後に
同じ \(u\) に一括して課す。

\(I\hookrightarrow\{0,\dots,e-1\}\) を任意の単射 \(k\mapsto j(k)\)
として固定し、\(w_k=\eta_{j(k)}\) とする。従って他列に余分な
同一パラメータの extra owner は現れない。

**定数だけでの選択。** 上の有限除外は実際には
\(\lambda_*=2,\ u=1/4\) で同時に解ける。前半の \(r_i\) は絶対値1、
後半の \(r_j\) は絶対値 \(1/2\) であるから群間で一致せず、
各群内は既に上で示した。全 \(ur_j\) の絶対値は高々 \(1/4\)、
\(u_jv_i\) の絶対値も \(1/4\) なので各分母は非零。
S7 の閉路積も各因子の絶対値が \(1/4\) または高々 \(1/16\) のため
絶対値1にならない。この一つの具体的設定を最初から固定してもよい。

## S2. 二つの円錐曲線を二本の線で貼る

**補題。** 四次元空間 \(V_{\rm main}\) に二つの三次元部分空間を取り、
それぞれで \(B(z)=B_0+zB_1+z^2 B_2\)、\(A(z)=A_0+zA_1+z^2 A_2\)
とし、\(B(\infty)=B_2,\ A(\infty)=A_2\) を先頭係数とする。
\[
  B(0)=A(1),\qquad B(\infty)=A(0)
\]
の二本が両部分空間の交わりを張るようにできる。
両側の基底を持つ二つの三次元空間の直和を、この二つの独立な差で
割る。各側の共有ベクトルは独立だから各側は単射のまま、共有空間は
ちょうど二次元。\(w=A(\infty)\) は \(B\) 側の三次元空間に属さない。
実際 \(A_2\notin\langle A_0,A_0+A_1+A_2\rangle\) は \(A_1\) 成分で判る。
\(B\) の共有面上の点は \(B(0),B(\infty)\) のみ：
有限 \(B(z)\) では \(B_1\) 成分が \(z\)。\(A\) の有限点では
\(A_1,A_2\) 係数が等しい条件が \(z=z^2\)、従って \(z=0,1\) のみで、
\(A(\infty)\) も共有面にはない。

**補題。** 各列 \(j\) で、二つの表示から両立する全射
\(M_j:V_{\rm main}\to\langle m,n\rangle\) がある。ここで \(m,n\) は
主座標・末尾座標であり、
\[
 \begin{split}
 M_j B(z)&=(z-\lambda_j)\big((1-u_jz)m+n\big),\\
 M_j A(z)&=\mu_j(z-\eta_j)(m+zn),\qquad
 \mu_j=-\lambda_j/(1-\eta_j).
 \end{split}
\]
**証明。** 右辺は \(z\) の二次以下で、各基底の像を係数として定義できる。
共有 \(B(0)=A(1)\) の像は両側とも \(-\lambda_j(m+n)\)。
共有 \(B(\infty)=A(0)\) の像は \(-u_j m\) と
\(-\mu_j\eta_jm=\lambda_j\eta_j/(1-\eta_j)m=-u_jm\)。
よって線形写像が降りる。この二つの像が独立なので全射。
\(M_j w=\mu_j n\ne0\)。\(d_0=B(\lambda_*)\) は \(w\) と独立、
また \(j\ge e\) なら \(M_jd_0=0\)。

## S3. 実標点と所有列を一度だけ割り当てる

基底ラベル \(i\in\mathbb Z/e\) は \((B(v_i),f_i;E_i)\)。
extra ラベル \(k\in I\) は \((A(w_k),f_{j(k)};\varphi_k)\)。
ここで括弧は第一・第二標点と符号の組である。
\(V=V_{\rm main}\oplus\langle d_1,\dots,d_{q-1}\rangle\oplus V_{\rm unused}\)
とし、ordinary グループ \(h=1,\dots,q-1\) の各 \(i\) には
第一標点 \(d_h+\alpha_{h i}d_0\)、符号 \(E_i\)。各 \(h\) 内で
\(\alpha_{h i}\) は相異なる。第二標点には \(e,\dots,b-1\) のうち
\((q-1)e\) 本を**全ordinaryラベル間で相異なる**よう割当てる。
可能性は \(qe\le b\) と同値。\(q=1\) ではこの割当ては空。

各列の所有者は、前半なら必ず base 1本と高々 extra 1本、
後半なら高々 ordinary 1本。前半の基底ラベルと extra は共有面の
外にあり、それぞれの相異なる商方向
\(B/\langle B(0),B(\infty)\rangle\), \(A/\langle A(0),A(1)\rangle\)
にあるため、同一列の二所有者は独立。後半では \(d_h\) 成分が
1 なので所有者は非零。全標点は同時に一度選んだ同じ点列である。

## S4. 同じ二次元写像を保つ各列の全射

\(O=\langle o_1,\dots,o_{q-1}\rangle\) とし、
\(Q_j:V\twoheadrightarrow\langle m,n\rangle\oplus O\) を作る。
\(V_{\rm unused}\) の像は常にゼロ。

1. ordinary owner が無いとき：
   \(Q_j|_{V_{\rm main}}=M_j,\ Q_jd_\ell=o_\ell\)。
   \(M_j\) が全射だから \(Q_j\) も全射。
   base/extra owner は S2 の根に一致して殺される。
2. ordinary グループ \(h\) にある \(i_*\) が所有する後半列：
   \(\ell_j:V_{\rm main}\to\mathbb C\) を
   \(\ell_j(d_0)=1,\ \ell_j(w)=0\) とする（S2 で独立）。
   \(Q_j x=M_jx+\ell_j(x)o_h\) (\(x\in V_{\rm main}\))、
   \(Q_jd_h=-\alpha_{h i_*}o_h\), \(Q_jd_\ell=o_\ell\) (\(\ell\ne h\))。
   \(M_jd_0=0\) なので \(Q_jd_0=o_h\)。
   ordinary 全座標を既に張り、主二座標への写像も全射なので
   \(Q_j\) は全射。所有者 \(d_h+\alpha_{h i_*}d_0\) は殺される。

どちらでも \(Q_jw=\mu_jn\) で ordinary 方向に成分を持たない。
\(K_j=\ker Q_j\) は \(a-q-1\) 次元で、S3 で独立と確認した
その列の所有者リストを含む。各リストを \(K_j\) の基底に延長し、
各基底 \(x\) から \(x\otimes f_j\) を取る。これらは
\(\mathcal R_0=\bigoplus_j K_j\otimes f_j\) の独立な**実際の**
放射積であり、全選択ラベルの放射積をすでに含む。
よって \(V\otimes W\) の \(\mathcal R_0\) による商を
\(\bigoplus_j(\langle m,n\rangle\oplus O)\otimes f_j\) と同定できる。

## S5. ordinary 図式：漏れを消すピボット

斜め own 列は実腕に含めない。ただし独立性の強い試験では
対応する仮想列を**一旦**加える。以下は一列 \(j\) の
\(Z\otimes(\langle m,n\rangle\oplus O)\) での記述。
ordinary リストの張る空間 \(G_j\) は、ordinary 座標への射影で
\(Z\otimes O\) と同型。したがって
\[
 Z\otimes(\langle m,n\rangle\oplus O)
   =G_j\oplus (Z\otimes\langle m,n\rangle).             \tag{1}
\]
この補空間を通じて商を取るので、漏れを単に無視するわけではない。

- ordinary owner 無し：列は
  \(E_i\otimes(o_h+\alpha_{h i}M_jd_0)\)。
  ordinary 成分は \(E_i\otimes o_h\) の全基底であり、\(G_j\) は
  ordinary ブロックから主ブロックへの線形グラフ。
  base、extra、追加放射積の列は全て主ブロックにあるので、
  \(G_j\) で割ってもこれらの主成分は文字通り同じ。
- ordinary owner 有り：owner グループ \(h\) の非own列は
  \((\alpha_{hi}-\alpha_{hi_*})E_i\otimes o_h\)、
  own の仮想列は \(E_{i_*}\otimes o_h\)。違う \(i\) の差は非零。
  このリストは \(Z\otimes o_h\) を張る。他グループ \(\ell\ne h\) の列は
  \(E_i\otimes(o_\ell+\alpha_{\ell i}o_h)\)。
  すでに張った \(o_h\) 成分を引けば
  \(E_i\otimes o_\ell\) となり、三角消去で \(G_j=Z\otimes O\)。
  後半なので base を含め own base/extra は無い。
  base/extra が追加関数 \(\ell_j\) で \(o_h\) に漏れても、
  この場合の商ではその成分だけ落ちる。\(w\) はそもそも漏れない。

以上は仮想列を含む場合の話であり、最後にその列をすべて除く。

## S6. base ピボットを取り、末尾の残差を同一式にする

(1) の商に移った後、実base非own列はスカラー
\(v_i-\lambda_j\ne0\) を外して
\[
 E_i\otimes((1-u_jv_i)m+n).
\]
own base だけは同じ正規化式を仮想列として入れる。
実extra非own列も非零スカラー \(\mu_j(w_k-\eta_j)\) を外して
\(\varphi_k\otimes(m+w_kn)\)。own extra だけ同じ式の仮想列。
これらのゼロ・非ゼロは S1 による。base の \(m\) 成分は
対角 pivots \(1-u_jv_i\ne0\) を持つ。これで各extra の \(m\) 成分を
消去すると \(n\) 成分は
\[
 w_k\varphi_k-(1-u_j T)^{-1}\varphi_k .
\]
符号を変えても同じ列族の独立性を試験するので、以後のextra残差を
\((1-u_j T)^{-1}\varphi_k-w_k\varphi_k\) と固定する。
\(Q_jw=\mu_j n\) で \(m\) 成分がゼロのため、追加放射積方向は
base 消去で変化しない。これがすべての \(j\) に共通する二座標への還元。

## S7. 周期判定へ渡す正確な係数と、小空間に特有の閉路条件

\(i\in D\) の追加放射積を
\(\rho_i=w\otimes\sum_j\zeta^{ij}f_j\) とし、その \(Z\) 全コピーを入れる。
S5–S6 後の \(j\) 列の \(n\) 成分を \(\mu_j\) で割る。
この操作は共通の列座標の可逆なスケーリングであり、
各extra の関係係数を独立にスケールするだけ。従って問題は
\[
 v(j)=\sum_{i\in D}\zeta^{ij}b_i
      =(1-u_jT)^{-1} z(j)-\sum_{k\in I}w_k z_k(j)\varphi_k,\qquad
 z(j)=\sum_{k\in I} z_k(j)\varphi_k
\]
の自明性（\(b_i\in Z\)）になる。これが大空間の場合と
同じ周期再帰である。その通常伝播は Fourier 座標 \((k,i)\) で
\(k\notin I\) に \(u\)、\(k\in I,\ i\notin D\) に
\[
 -u\,w_k/(1-w_k)=u\,w_k/(w_k-1)
    = u^2\,r_{j(k)}.                                  \tag{2}
\]
最後は \(w_k=\eta_{j(k)}\) による。従って source も sink も無い
一閉路の積は、長さ \(N>0\)、\(k\in I\) の訪問数 \(\nu\) で
\(u^{N+\nu}\prod r_{j(k)}\)。定数係数は非零、指数は正。
ゆえに積が1となる \(u\) は有限個で、S1 の除外と一緒に避けられる。
「一般の \(u\)」にもう一つの条件を別配置として適用する必要はない。
source/sink の周期計数で全係数がゼロとなる証明は共通補題に委譲する。
(2) によりその補題の「閉路積が1でない」がこの小空間にも成立。

## S8. 仮想列の除去と真の放射商の証人

共通周期補題により S7 の \(b_i,z_k(j)\) は全部ゼロ。
S6 の base ピボット、そして S5 の ordinary ピボットの順に
逆消去すれば、元の関係はゼロ。従って、\(\mathcal R_0\) による商で
「全追加放射積の \(Z\) コピー＋全拡大腕（仮想列を含む）」は独立。
この事実は各追加放射積自体が放射空間に独立に追加されることも含む。
そこで仮想列だけを除く。実列は各選択ラベルにつき \(b-1\)、
own 列以外の \(x_\ell\otimes f_j\) に符号を付けたもの。
追加放射も含む放射積の総数は
\[
 (a-q-1)b+d=ab-qb-\lceil sb/e\rceil=ab-\lceil tb/e\rceil\ge r.
\]
最後の比較は整数 \(E=ab-r\) と \(tb\le eE\)。
選択 \(t\) ラベルを全て残し、余分な非選択放射積のみを削除して \(r\) 本にする。
\(\mathcal R_0\) の \(Z\) コピーはもともと独立であるため、商での
独立性と合わせて、削除前の
「全放射積の \(Z\) コピー＋実腕」は**元の** \(Z\otimes V\otimes W\)
で独立。削除後も部分リストなので独立。
全放射を商にした \(t(b-1)\) 本の順位は正確にこの数。
この証人は、固定の座標 \(f_j\) で書いた元の放射コピーと
第二方向の小行列式を非零にする。よって同じ物理パラメータ族上の
非空開へ移る。一般の点へ動かした後も同じ固定の \(f_j\) を第二速度の試験方向に使える（新しい own 線であることは要求しない）。符号や二因子の別々の一般配置を繋ぐ推論ではない。
全腕の逆向き上界は各ラベルの own 放射線を消して \(b-1\)、
したがって非空開でちょうど総和 \(t(b-1)\)。

## 監査境界

短バッチの二重 gluing、所有列、ordinary 漏れの二種の消去、
base/extra の実スカラーおよび own 仮想列、周期係数と閉路の有限除外、
真の放射積への復帰を上で分離した。元稿の「漏れがあるが pivot」
を明示式で補い、符号・適用仮定の追加の穴はこの箇所では見つからない。
依存する共通周期補題（源・吸収点の列数）と \(s=0\)、
長第三軸への全バッチ配分容量、第一 projective 速度への関係射影は
本節の担当外。Lean と GitHub への書込みは行っていない。
