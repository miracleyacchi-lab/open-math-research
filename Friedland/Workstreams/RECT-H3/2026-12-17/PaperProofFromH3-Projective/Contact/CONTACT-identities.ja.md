# CONTACT_FLAG の実接触恒等式：右核束からの独立補証

**結論。** 厳密な長方形H3の長第三軸 \(c>L\) において、仮に一般の実接空間に欠損があるなら、以下の同一一般開集合上で
\[
 P\subset Z,\qquad
 p<c\Longrightarrow Z=P,\qquad
 T_i\cap S=B_i\quad(1\le i\le r)
\]
が成り立つ。ここで \(S=\sum_i J_i,\ Z=S^\perp,\ P=\operatorname{im}T,\ p=\dim P\)。満支持 \(p=c\) ではさらに \(S=\sum_i B_i\)。この結果を用いると \(g=\dim(Z\cap K_i)=p_Z-w\) であり、HIGHER §1 の実ファイバー補証が入力としていた接触恒等式を供給する。本稿自体は欠損を排除するものではない。

**固定資料。** 共同リポジトリの 53cb39adbdab13938d59043c48fdb7ce2bc1578b の Friedland/Workstreams/RECT-H3/ 以下で照合した。

| 資料 | Git blob |
|---|---|
| 2026-12-15/uniform-high-rank-contact/LIFTS.md | aea23f39e3ed8129a6999582df92b0e5ab9a6f14 |
| 2026-12-15/uniform-high-rank-contact/PROOF.md | 5d0a8fe4574c7d449a8cd71b9898666892559eee |
| 2026-12-15/non-equality-routing-and-bounded-obstructions/CONTACT_REFINEMENTS.md | c8dd8e3d1f0d482fab253bf9bdd0e76808cc32a8 |
| 2026-12-16/affine-fiber-and-split-global-ranks/CONTACT_FLAG.md | be82f9a04a2e984fa8fb8f01ec59685d0fbcef95 |

## 1. 実接空間と正確な接方程式

複素数体上で因子 \(A,B,C\) の次元を \(a,b,c\) とし、\(L=a+b-2,\ r=\lceil abc/(L+c)\rceil,\ E=ab-r\)、\(\sigma=r(L+c)-abc\ge0\) とする。\(R_i=x_i\otimes y_i\) を独立な一般のペア積、\(V=(A\otimes B)/\langle R_i\rangle,\ W=V^*\) とする。\(W\) は全ての \(R_i\) を消す \(A\otimes B\) 上のフォームの空間と見なす。\(r>c\) は \(ab>L+c\) から従うので、第三ベクトル \(z_i\) は一般に \(C\) を張る。

ペアの局所アフィン座標の速度空間を \(U_i=(A/\langle x_i\rangle)\oplus(B/\langle y_i\rangle)\) とする。各因子で補空間を選んで代表を取り、\(dR_i u=\dot x_i\otimes y_i+x_i\otimes\dot y_i\) と書く。\(u\mapsto[dR_i u]\) が一般に単射である理由は、他の \(r-1\le(a-1)(b-1)\) 本のペア積が、当該ペアの二腕を潰した \((A/\langle x_i\rangle)\otimes(B/\langle y_i\rangle)\) で独立だからである。これには座標積の証人があり、全ラベルで同時に非零小行列の開条件が成り立つ。ここで \(r-1\le(a-1)(b-1)\) は \(E=\lfloor abL/(L+c)\rfloor\ge L\) から従う。この像を \(T_i\subset V\)、消滅空間を \(K_i=T_i^\perp\subset W\) とする。

実接空間の和は
\[
 M((u_i,v_i)_i)=\sum_i \big(dR_i u_i\otimes z_i+R_i\otimes v_i\big),
 \qquad u_i\in U_i,\quad v_i\in C
\]
の像である。二腕で落とした放射方向は第三項に吸収できる。コノーマルは写像 \(T:C\to(A\otimes B)^*\) であり、条件は \(T(C)\subset W\) と \(F_i=Tz_i\in K_i\)。\(P=\operatorname{im}T=\langle F_i\rangle\) である。\(B_i\subset T_i\) を \(T_i\cap P^\perp\) と定める。\(H_{F_i}\) は局所二腕座標での \(F_i(R_i)\) の対称なヘッセ形式であり、\(J_i\subset B_i\) は \(B_i\) の逆像への \(H_{F_i}\) の制限の根基の像である。従って \(S=\sum_iJ_i\subset P^\perp\) であり、既に \(P\subset Z\)。

一般の最大階数 \(\operatorname{rank}M=abc-\nu\) の非空開集合上で、コノーマルの全空間 \(\mathcal N=\ker M^*\) は滑らかな既約ベクトル束である。その中でまず \(T\) の階数 \(p\) を最大に取り、その後、像・交差・制限ヘッセ形式の階数を有限個の開条件で順に固定する。ラベル置換により一般での \(w=\operatorname{codim}_{T_i}B_i\)、\(m=\dim J_i\) は全ラベルに共通である。局所座標は \(M^*\) の非零小行列で主変数を消去して得られる。従って下記の線形化方程式の**全ての解**がこの滑らかな実コノーマル束の接ベクトルであり、局所解析弧で実現できる。これは特異な入射方程式を形式的に微分しただけの空間ではない。階数一定の開集合は基点の近傍なので、弧を縮めて条件を保てる。

ペア速度を \(\eta_i\)、第三速度を \(\dot z_i\)、フォームの速度を \(\dot T\) とすれば、接方程式は次の二つで尽きる：
\[
 \begin{split}
  &\dot T(e)(R_i)+T(e)(dR_i\eta_i)=0 &&(e\in C),\\
  &(\dot T z_i+T\dot z_i)(dR_i u)+H_{F_i}(\eta_i,u)=0 &&(u\in U_i).
 \end{split}                                                       \tag{A}
\]
\(D_i:U_i\to P^*\) を \(D_i u(G)=G(dR_i u)\) と書けば、\(\ker D_i\) は \(B_i\) の逆像である。従ってその逆像を消す共変ベクトルは全て \(D_i^*(P)\) から来る。

## 2. 実Jacobianの持ち上げと \(p<c\) の閉鎖

階数 \(p\) が一定なら \(\dot T(\ker T)\subset P\) である。実際、固定した \(e\in\ker T\) を動く核の局所切断 \(e(t)\) に延長して \(T(t)e(t)=0\) を微分する。特に固定配置の任意のコノーマル \(T'\) について \(T'(\ker T)\subset P\) が成り立つ。なぜなら \(T+tT'\) は同じ配置の**全**コノーマルベクトル空間に属し、\(p\) はその全空間でも最大であり、基点で非零な小行列により近傍で階数 \(p\) だからである。

\(e\in\ker T\) と \(\bar v\in P^\perp\subset V\) を取り、\(v\in A\otimes B\) を \(\bar v\) の任意の持ち上げとする。任意の実コノーマル \(T'\) に対し \(T'e\in P\) なので \(\langle T',v\otimes e\rangle=0\)。従って \(v\otimes e\in\operatorname{im}M\) である。その任意の持ち上げ \((u_i,v_i)_i\) を固定する。配置を任意に動かし、コノーマル束で \(T\) を延長して \(\langle T(t),M_t((u_i,v_i)_i)\rangle=0\) を微分する。最初の項 \(\langle\dot T,v\otimes e\rangle\) は \(\dot T e\in P\) からゼロ。残りは、第三 \(z_i\) だけの変化で \(T(C)(dR_i u_i)=0\)、すなわち \(u_i\in\ker D_i\) を与える。ペア \(i\) だけを任意の \(\eta\in\ker D_i\) 方向に変化させれば、残る式は
\[
 H_{F_i}(\eta,u_i)+(Tv_i)(dR_i\eta)=H_{F_i}(\eta,u_i)=0 .
\]
従って全ての \(u_i\) が \(J_i\) の逆像に属する。ここでは持ち上げを最適に選ぶ必要はない。この同じ結論は \(M((u_i,v_i)_i)=0\) にも成り立つ（微分の最初の項は自明にゼロ）。

もし \(p<c\) なら \(e\ne0\) を \(\ker T\) に取り、前段で \(v\otimes e\) の持ち上げを選ぶ。放射を割ると
\[
 \bar v\otimes e=\sum_i[dR_i u_i]\otimes z_i,\qquad [dR_i u_i]\in J_i .
\]
\(e\) で値1を取る第三軸の線形形式で縮約すると \(\bar v\in S\)。全ての \(\bar v\in P^\perp\) に対して成立し、逆包含は §1 で示したので \(S=P^\perp,\ Z=P\)。特に \(T_i\cap S=B_i\)。

## 3. 満支持での \(T_i\cap S=B_i\)

まず \(m>0\) は追加仮定ではない。欠損 \(\nu>0\) より \(\dim\ker M=\sigma+\nu>0\)。放射 \(R_i\) の独立性から、非零の真の接空間依存の全ペア速度がゼロであることはない。§2 のゼロの持ち上げの場合により、少なくとも一つの \(J_i\) は非零であり、一般開集合におけるラベル対称性より \(m>0\) が全ラベルで成り立つ。また \(w=0\) なら \(P\subset K_i\) が全ラベルで成り立つが、一般の第一ベクトル \(x_i\) は \(A\) を張るので \(\bigcap_i K_i=0\)（\(W\) が放射を消すことと、\(K_i\) が第二腕を消すことを合わせると、各 \(x_i\otimes B\) を消す）。非零コノーマルを取ったため \(p>0\) であり、\(w>0\)。満支持では \(P_i=P\cap K_i\) の次元は \(c-w\ge c-L+1\ge2\)。

任意のラベル \(i\) と任意の \(q\in Z/P\) を固定し、\(G\in P_i\setminus\langle F_i\rangle\) を選ぶ。\(U:P\to Z/P\) を \(U(F_i)=0,\ U(G)=q\) となるように取り、線形切断を通じて \(\widetilde U:P\to Z\) に持ち上げる。\(\widetilde U F_i=0\) も成り立つ。次に \(\dot T=\widetilde U T\) を指定して (A) を解く。

各 \(j\) で \(\eta_j\in\ker D_j\) を選ぶと、(A) の第一式は \(\dot T(C)\subset W\) と \(P(dR_j\eta_j)=0\) から自動的に成立する。第二式を \(u\in\ker D_j\) に制限し、
\[
 H_{F_j}(\eta_j,u)=-(\widetilde U F_j)(dR_j u)
\]
を解く。右辺は \(\widetilde U F_j\in Z\) のため \(J_j\) の逆像を消す。対称形式 \(H_{F_j}|_{\ker D_j}\) の線形写像の像はその根基の消滅空間に等しいので、解がある。特に \(j=i\) では右辺がゼロで \(\eta_i=0\) を選べる。各 \(j\) で残った共変ベクトルは \(\ker D_j\) を消すため \(D_j^*(G_j)\) で書け、\(T:C\to P\) の全射性により \(T\dot z_j=-G_j\) と選べる。従って同じ実コノーマル束の接ベクトルが得られる。§1 により、ペア \(i\) が一次で停止する実解析弧で実現する。他のペアは動いてよい。

一定階数の交差 \(P(t)\cap K_i(t)\) で \(G\) を局所的に \(G(t)=T(t)e(t)\) と延長する。ペア \(i\) が一次で停止するため、\(G(t)(dR_i(t)u)=0\) の微分は \(\dot G(dR_i u)=0\) を与える。一方
\[
 \dot G=\widetilde U G+T\dot e\in W .
\]
ペア空間全体が動く場合にも、この包含は右辺から直接従う。\(u\) を \(\ker D_i\) に制限すると \(T\dot e\in P\) の項は消えるため、\(q\) の代表 \(\widetilde U G\) は \(B_i\) を消す。\(q\in Z/P\) は任意で、\(P\) も \(B_i\) を消すから \(Z\) 全体が \(B_i\) を消す。従って \(B_i\subset Z^\perp=S\)。全ラベルで成立し、既に \(J_i\subset B_i\)、\(S\subset P^\perp\) なので
\[
 S=\sum_i B_i,\qquad T_i\cap S=B_i .
\]
最後に、\(Z\to T_i^*\) の階数は \(\dim T_i-\dim(T_i\cap S)=L-\dim B_i=w\)。よって \(\dim(Z\cap K_i)=p_Z-w\)。

## 4. HIGHER の同じ実Gale族への対応

実第三ベクトル列が \(C\) を張るとき、係数 \(\Gamma\) の行はその関係空間の任意の基底である。逆に全行階数の \(\Gamma\) に対し、第三ベクトル列は標準基底の像を \(\mathbf C^r/\operatorname{rowspan}\Gamma\simeq C\) で移したものになる。組 \((z,\Gamma)\) は、\(z\) 側からは関係空間の枠束、\(\Gamma\) 側からは第三軸商の枠束である。与えられた \((z,\Gamma)\) では \(F_i=Tz_i\) が実コノーマルと \(\Gamma F=0,\ F_i\in K_i\) の解の間の同型を与える。上記の階数・旗の条件は枠の変更に不変であり、従って HIGHER が用いる全行階数の同じ実Gale族の一般開集合で成立する。別の実ペア配置・第三ベクトルを取り直していない。

## 5. 監査上の境界

必要だったのは、(i) 最大支持階数 \(p\) を補助条件を選ぶ前の**全コノーマル束**で取ること、(ii) 実接方程式の全解が実際に動かせること、(iii) 満支持で選んだラベルのみが**一次で停止**すること、(iv) 他のペアが動いても \(\dot G\in W\) を確認すること、の四点である。どれも上で実現した。共通根基の恒等式や \(J_i\) の独立な一般位置を前提にせず、以前の接触移送定理も循環して用いない。HIGHER で必要な実接触恒等式は閉じた。共有セルの数値評価、低欠損域の別双対論証、他の枝の全証明は本稿の対象外である。
