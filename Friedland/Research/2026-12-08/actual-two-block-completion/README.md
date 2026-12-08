# Friedland 予想の継続研究：実際の二ブロック結合と片側追加の一般公式

2026-12-08 JST。出発点は `06c6933eb23af81409b1bf69debb222d0c317262`。
並行して公開された別問題の更新 `3f525f1` を保存して統合した。

**今回、前回の条件付き cycle 補題に残っていた二ブロック相補性を、指定された族について証明した。一般 Friedland 予想の完全証明は、まだ得られていない。**

論文・証明・検算の対象は、以下に書く定義と仮定の範囲である。全ての過去の研究を独立に再証明した、数学文献上の新規性を確定した、または幾何学的議論を Lean で検証した、という主張はしていない。

## 1. 元の目標と今回閉じた点

元の対象は Friedland, *On the generic and typical ranks of 3-tensors*, Conjecture 5.1：

\[
3\le a\le b\le c\le(a-1)(b-1),\qquad
(a,b,c)\ne(3,2h+1,2h+1)
\]

に対し

\[
\operatorname{grank}_{\mathbb C}(a,b,c)
=r:=\left\lceil\frac{abc}{a+b+c-2}\right\rceil
\]

を示すことである。generic rank は稠密開集合上のテンソルの階数を意味する。

必要な上界を証明するため、**同じ r 個の点**の因子を固定し、元の微分

\[
\Phi((u_i,v_i,w_i))=
\sum_{i=1}^r\left(
u_i\otimes y_i\otimes z_i+
x_i\otimes v_i\otimes z_i+
x_i\otimes y_i\otimes w_i\right)
\]

が全射になることを目指す。第一項を first arm、後二項を B-arm、C-arm と呼ぶ。conormal は、この像を消す双対テンソル全体であり、その次元は像の余次元と等しい。

前回は

\[
(a,b,c)=(2s,2s,4s+2),\quad r=s(2s+1),\quad s\ge3
\]

で第一空間を s 個の二次元ブロックへ分け、各ブロック内の純粋な点と、複数ブロックにまたがる混合点を使った。混合点数 k は少なくとも s 必要であることを証明したが、k=s で足りるための相補性を未証明の仮定として残していた。

**今回はその相補性を実際の共有因子で実現し、固定された最小軸の one/two-block モデルで**

\[
\boxed{k_{\min}=s=a/2}
\]

**を必要十分として確定した。** この族の generic rank 自体は、既に最大軸を分割する別の方法で分かっていた。今回確定したのは、元の軸を固定した混合構成の最適値である。

- [二列セルによる直接証明](local-construction/PROOF.md)
- [片側追加の一般公式からの別証明](pencil/PROOF.md)
- [直接証明の独立監査](review/LOCAL_CONSTRUCTION_INDEPENDENT_AUDIT.md)

## 2. 任意の長方形に対する、片側追加の正確な公式

次の局所定理は特定の無限族に限らない。第一空間 P の次元を 2、他を b,c とし、

\[
b\le t<c,\qquad n=2b-t,\qquad q=c-t,\qquad E\ge1
\]

とする。t 個の own 点では三本の腕を全て数え、他の E 個では first arm だけを数える。その E 個のうち一つを label 0 とし、**その点と同じ x_0,y_0 を使って C-arm だけを追加する**。

この実際の部分接空間の generic conormal 次元は、\([x]_+=\max(x,0)\) として

\[
\boxed{
g(t,E)=
\begin{cases}
[(n-1)q-2E+1]_+,&n\ge3,\\
[q-E]_+,&n=2,\\
0,&n\le1.
\end{cases}}
\]

n=2 の行を第一行で置き換えてはいけない。残余の第一方向が一本になるため、外部評価一個が課す独立条件も一個になる。

### 証明の要点

一般の own 因子では、t 本の own C 列は全て零になる。残るテンソルは、t 個の実 rank-one 条件を消す n 次元空間 R と、q 次元の C 商のテンソル積に入る。追加 C-arm は R を n−1 次元の R_0 にする。

label 0 の first arm は、追加 C-arm と一方向を共有するため、R_0 上では高々一条件である。他の各 first arm は高々二条件なので、上の余次元の下界が得られる。

達成には、R_0 を異なる第一共変方向を持つ行の直和として構成する。label 0 で一つの座標を消し、残りを同じ列の異なる二行ずつで消す。奇数の行数では各列に残る一座標を、二列を横断する実際の rank-one 評価で二つずつ消す。最後に一座標だけ残る場合は一評価で消す。これで各接頭部分の階数まで正確に決まる。

この座標構成では own y が一時的に全 B を張らない。その点で元の conormal との同一視は行わない。まず元の因子を変数とした形式的な制約行列の小行列式が非零であることを示し、その非零開集合と own y が B を張る開集合を交差させる。両者は同じ既約な因子空間にあるため、交差は空でない。そこで初めて元の接空間へ戻す。

### 二方向の階数と像の形

n≥3 で、追加前の conormal 次元を

\[
f=[nq-2E]_+
\]

とすれば、実際の C 評価の階数、その核上の B 評価の階数は、それぞれ

\[
\operatorname{rank}C=\min(q-1,f),\qquad
\operatorname{rank}(B|_{\ker C})=\min(n-2,g)
\]

である。従って両方を追加した評価の階数は \(\min(f,n+q-3)\)。さらに f≥n+q−3 なら、その像は

\[
\operatorname{ev}_{x_0}(\ker(\operatorname{ev}_{y_0}:R\to P^*))
\ \oplus\ \operatorname{ann}(Z+\langle z_0\rangle)
\]

に正確に等しい。Z は own C 因子の張る空間である。これらは各局所像の記述であって、異なるブロック間の相対位置を仮定していない。

全証明は [pencil/PROOF.md](pencil/PROOF.md)、独立監査は [HALF_ARM_INDEPENDENT_AUDIT.md](review/HALF_ARM_INDEPENDENT_AUDIT.md) に記載した。

## 3. 前回の二ブロック条件が閉じる理由

b=2s、c=2b+2 とする。第一空間を二つの二次元空間 U,V に分け、U に b 点、V に b+1 点を純粋に置き、共有混合点を一つ置く。first arms には、元の総数 r=b(b+1)/2 個を全て使う。

混合点の長い腕を加える前の conormal は 3b 次元と b+1 次元である。共有混合点の評価先の次元は 3b。この評価が全射であることを証明した。

片側の評価像は (b−2) 次元の B 部分と (b+1) 次元の C 部分の直和と分かる。他方の b+1 次元の残余に上の C-arm 定理を適用すると、C 評価後にはちょうど一次元が残る。第一のブロックの純粋な x の傾きだけを変え、前者の B 部分が、その残った非零 B 評価を含まないようにできる。変更する傾きは他方の残余を変えない。このため二つの像が実際に補空間になる。

独立な別証明では C を b+1 個の二列セルに分け、各セルに s 点ずつを配る。同じ r 点のまま、各セルの conormal が一次元になることを直接消去計算で示した。

全ての辺・両向きの条件は、同じ元の因子空間上の非零小行列式の有限積で同時に成立する。前回の cycle 補題を適用し、一つの混合点の第一因子の一成分をスカラー倍する。最後の条件は定数項 1 の多項式 det(I−λT) の非零性になり、有限個の λ を避ければ全 conormal が零になる。

## 4. 一般化を妨げる支持数の必要条件

二ブロック構成だけで一般問題が解決したことにはならない。その理由も同じ実因子のまま証明した。

二次元ブロック i に t_i 個の own 点があり、b≤t_i<c とする。混合点 j が非零成分を持つブロック集合を S_j とする。own C 列が消えるため、その点における C 評価像は

\[
\sum_{i\in S_j}\operatorname{ann}(Z_i+\langle z_j\rangle)
\]

に含まれる。従って C 出力の不足は少なくとも

\[
h_j=\left[c-1-\sum_{i\in S_j}(c-t_i-1)\right]_+
\]

である。混合点の総数を k、長い腕の一組の容量を L=b+c−2、純粋な点と全 first arms を数えた conormal 次元を δ とすると、全接空間の余次元には

\[
\boxed{\operatorname{corank}\Phi\ge[\delta-kL+\sum_jh_j]_+}
\]

という下界がある。固定した支持パターンの元の行列の小行列式を使えば、これは例外的な因子の選び方も含む制限付き構成全体の上限になる。

特に

\[
(a,b,c)=(a,2a-1,3a),\quad a\ge4\text{ 偶数},\quad r=a^2
\]

で a/2 個の二次元ブロックに各 b 個の純粋な点、k=a/2 個の混合点を使うと δ=kL である。各混合点が二つ以下のブロックにしかまたがらなければ

\[
\boxed{\operatorname{corank}\Phi\ge a(a-1)/2>0.}
\]

さらに、この点数・純粋点配分で全射にするには、**各混合点が少なくとも三つのブロックにまたがることが必要**である。これはこの支持パターンの限界であり、元の予想の反例ではない。

全証明は [SUPPORT_CAPACITY.md](review/SUPPORT_CAPACITY.md)。条件付き cycle 補題そのものの独立監査と、二ブロック相補性の自然な拡張の障害は [別の監査記録](review/CYCLE_AUDIT_AND_EXTENSION_OBSTRUCTION.md) に記載した。

## 5. 検算と確認範囲

検算では固定整数因子を GF1009 と GF1013 の両方へ写し、浮動小数点の階数判定を使っていない。階数を見て乱数を取り直す操作もしていない。整数行列の全階数の有限体証明は、その同じ整数因子における複素数体上の非零小行列式も保証する。

| 検査 | 結果 | 証明との関係 |
|---|---|---|
| 一般 half-arm、63 形状・448 系 | 新公式448/448一致。全 promotion も448/448一致 | 全 parity と n=2 例外の転記・元の腕の組立を確認 |
| 二列セル b=6,8、各二素数 | 最終階数329/336、567/576 | 予測 conormal 7,9 と一致 |
| 元の全 cycle b=6,8、各二素数 | 504/504、1152/1152 | 各辺の両向き相補性、固定スカラー2倍も確認 |
| 独立に列を組み直した12系 | 全て指定の等式・下界に一致 | 主実装と異なる列ループ・消去順序 |
| (4,7,12)、二ブロック支持 | 330/336、余次元6 | 支持容量の下界に等しい |
| (6,11,18)、二ブロック支持 | 1173/1188、余次元15 | 支持容量の下界に等しい |
| (6,11,18)、三ブロック支持 | 1188/1188 | この一つの寸法の証明付き例。全 a の定理には外挿しない |
| 三列 core、a=6,8、各二素数 | 198/198、360/360 | 下記の正確な core 自体を検査。残余正方行列の階数36、64 |

half-arm の最初の実行では、追加前の旧公式との比較に6件の不一致があった。全て同じ固定整数配置 (b,c,t)=(7,8,7) に属し、二つの own first factors が (69,69),(55,55) で厳密に同じ方向だった。その配置では追加前の一般位置の仮定を満たしていない。因子を変更せず、不一致と診断を保存した。新 half-arm 公式と全 promotion の検算は、その6系でも一致する。従って「全ての比較が最初から成功した」とは記録していない。

- [half_arm_check.py](half_arm_check.py) / [結果](HALF_ARM_CHECK.json)
- [直接構成 verifier](local-construction/verify.py) / [結果](local-construction/VERIFICATION.json)
- [独立の元行列 verifier](independent_check.py) / [結果](INDEPENDENT_CHECK.json)
- [三列 core の元行列 verifier](core_check.py) / [結果](CORE_CHECK.json)

## 6. 残っている一般命題

一般の許容三つ組に対し、最適値 r の点を使い、全ブロックで同じ y_i,z_i を共有した混合評価写像が単射となる配置は、まだ一様には構成できていない。今回の公式は各局所写像の階数を決定し、指定された二ブロック結合を証明するが、三つ以上のブロックの一般の結合を自動的に証明するものではない。

その先の具体的な還元として、上記の (a,2a−1,3a) 族では C を a 個の三次元セルに分け、通常の a−1 セルを一様に全て埋めた。残る最後のセルは、次元 (a,2a−1,3) 上の a 個の full points と a(a−1) 個の C-only pairs からなる。全 first arms を消去すると、実際の因子を共有する a²×a² の正方行列になる。その行列式が全ての偶数 a≥6 で非零であることは、まだ証明していない。

この [三列 core への還元](local-construction/TRIPLE_SUPPORT_ATTEMPT.md) は点数と共有条件を保持している。小さい二つの core の非零性は検算で証明できたが、一様な非消失を仮定したまま族全体を証明済みとしてはいない。まして、この一族の core が解けただけで元の全ての三つ組が覆われるわけでもない。

元の \(abc\times abc\) 小行列式が一つでも一様に非零と分かれば、次元下界と dominant な rank-one 和写像から generic rank が従う。小行列式の次数は高々 2abc なので、既存の格子補題による有界整数因子への移行も可能である。残るのは、その非零性を全寸法で保証する幾何学的な部分である。

新しい active Lean ソース、公式提出、公式受理の状態には変更を加えていない。

## 7. 参照した一次資料と保持済みの証明

今回再確認した公開一次資料：

1. S. Friedland, [On the generic and typical ranks of 3-tensors, arXiv:0805.3777v5](https://arxiv.org/html/0805.3777v5), §3, Conjecture 5.1。対象・微分による階数判定・既知境界の出典。
2. H. Abo, G. Ottaviani, C. Peterson, [Induction for secant varieties of Segre varieties, arXiv:math/0607191v3](https://arxiv.org/html/math/0607191v3)。部分接空間と実際の因子の特殊化という背景。今回の共有ラベルの補題を、独立ラベルの定理から無条件に導いてはいない。
3. J. Jagiełła, J. Jelisiejew, [Unrestrictions and concise secant varieties, arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3), §1.5.2。2026年9月版も一般の Segre 非欠損性を未解決問題として論じる。ここから Friedland 全形式の証明済みを推論しない。

今回の証明で直接使用・点検した保存済みの依存関係：

- [2026-12-07 exact-pair-rectangular](../../2026-12-07/exact-pair-rectangular/PROOF.md)：own 点と外部 first arms の正確な局所階数。
- [前回の allocation theorem](../shared-factor-completion/allocation/PROOF.md)：混合点数の下界、cycle scalar 補題。
- [2026-12-03 Euclidean two-arm theorem](../../2026-12-03/euclidean-pole-two-arm/PROOF.md)：保持済みの独立ラベル定理。今回の新しい相補性をこれだけで証明したとは扱わない。

参照範囲の比較は監査記録にも明記した。過去の証明一式・行列・キャッシュの複製は追加していない。
