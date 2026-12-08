# Friedland 予想：完全証明の監査と、過去の局所階数定理の再接続

2026-12-08 JST。開始時 main は `95d401accaa5a27b61d580887474d8647d8c5eca`。
**元予想の完全証明は得られていない。** この記録は、保存済みの証明の範囲と
未証明箇所を照合し、最新稿の誤記と過去の定理の見落としを訂正するもの。
幾何部分の Lean 検証、H1 の公式受理、全先行研究の網羅、新規性を主張しない。

### 確認後の進展（公開保存の承認後に追記）

以下のH1回収・検査失敗の記述は21:22 JSTまでの監査時点の記録である。
その後の `8aa3785efb2fc5bd36b7f3e8e4feee672066f89c` と
[提出記録](../../../Submissions/2026-12-08/formal-submit/PR_227367.md) により、
無仮定の `H1Integration.exact_literal_H1` のローカルLean検査と公理監査が完了し、
98候補（25還元・73証明）が[PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367)
として提出されたことを確認した。今回のGitHub応答でも同PRはopen、未merge、
head `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f`、98変更ファイルだった。
公式の祖先・登録対象の検査と受理は別途未確認であり、非seven H2の四子命題は未証明。
したがって下記の以前のメモリ例外を現在のH1ローカル証明の未完了と読み替えない。
今回の局所階数定理と元予想の未解決箇所の数学的な区別は変わらない。

## 1. 正確な目標と、完成に必要なこと

Friedland の Conjecture 5.1 は、複素数体上で

\[
3\le a\le b\le c\le(a-1)(b-1),\qquad
(a,b,c)\ne(3,2h+1,2h+1)\quad(\forall h\in\mathbb N)
\]

なら

\[
\operatorname{grank}_{\mathbb C}(a,b,c)
=r_0=\left\lceil\frac{abc}{a+b+c-2}\right\rceil
\]

となるという命題である。generic rank は Zariski 開稠密集合上で一定の
テンソル階数であり、すべての個別テンソルの階数を同じ値とする命題ではない。
原文は [Friedland, §3, Conjecture 5.1](https://arxiv.org/html/0805.3777v5)。

\(A=\mathbb C^a,B=\mathbb C^b,C=\mathbb C^c\) と置く。
\(r=r_0\) 個の点を **先に固定**して、写像

\[
\Phi((u_t,v_t,w_t)_t)
=\sum_{t=1}^{r}
\left(u_t\otimes y_t\otimes z_t
+x_t\otimes v_t\otimes z_t
+x_t\otimes y_t\otimes w_t\right)
\]

が \(A\otimes B\otimes C\) に全射となることを、すべての対象形式について
証明すればよい。これは rank-one 和写像の実際の Jacobian である。
階数1テンソルの錐の次元は \(a+b+c-2\) なので、\(r_0-1\) 個では
一般のテンソルを覆えないという下界が先にある。したがって必要なのは、
臨界点数 \(r_0\) での全射性であり、すべての小さい点数での期待次元ではない。

全射性を持つ複素因子が得られれば、有界整数因子への移行には追加の一般存在予想は
要らない。\(N=abc\) とすると、非零な \(N\) 次小行列式は因子座標の多項式で、
各変数の次数は高々 \(2N\)。一変数多項式の根の個数に関する帰納法より、
この多項式は格子 \(\{0,\ldots,2N\}^M\) 上のどこかで非零である。
よって、元の提出の \(D=2abc+1\) と existential-before-universal の量化順序を
保ったまま witness を得る。未証明なのは最初の非零小行列式の一般的な存在である。

## 2. 保存された成果の範囲

以下の「紙上」は、原稿・依存関係・監査記録が保存されているという区分であり、
このターンで全依存証明を再構築し、すべての有限証明書を再実行したという意味ではない。

| 範囲 | 原本と確認した状態 |
|---|---|
| 全 \(7\times m\times m\), \(m\ge7\) | 7基底と5境界の全幅接続、有限体 witness、候補提出鎖がある。H1全体の公式 Lean 受理は未完。 |
| 偶数 \(a\ge4\)、全 \(m\ge a\) | [統合紙上監査の Theorem E](../../2026-12-07/assigned-even-closure-odd-curvature-audit/continuation_closure_audit/PROOF.md)。大きな第一軸の一般証明と有限基底への還元を区別して確認した。 |
| \(a=9,11,13\)、全 \(m\ge a\) | [a=9](../../2026-12-07/assigned-odd-width-one-and-schur/odd_cont_20261207/nine_closure/PROOF.md)、[a=11,13](../../2026-12-07/odd-hyperplane-eleven-thirteen-closure/README.md)。必要な基底幅集合の個数11,15,23を独立再計算した。 |
| 奇数 \(a\ge257\)、十分大きい全幅 | [最新の両偶奇尾部](../uniform-collision-receivers/IMPROVED_BOTH_PARITY_TAIL.md)。簡便な十分条件は \(m\ge\lceil11a^2/14+10a+600\rceil\)。本文の算術接続を再確認した。幾何 Lean は未完。 |
| 比率を固定した格子、局所補間、混合因子への十分条件 | [Fourier 稿](../fourier-rational-grid/PROOF.md)、[全剰余類の補間](../all-residue-receivers-and-critical-rounding/README.md) 等。これらの和集合と全形式を同一視しない。 |

残余は、これらと他の既証明部分族を除いた、第一軸が無限に動く奇数正方形の
小中幅域、および一般長方形の問題である。「\(a\ge15\) のすべてが未証明」や
「上の尾部未満のすべてが未証明」とは言わない。全方式の和集合の厳密な補集合は
今回計算していない。

### H1 の数学的入力と公式提出

元の条件付き Lean は次の有限入力を仮定する。

| 幅 | 入力 |
|---|---|
| 7,8 | s7,s8 |
| 9,11,13 | s9,b9 |
| 奇数15〜83 | s15,b15 |
| 奇数85以上 | s85,b85 |
| 偶数10〜26 | s10,b10 |
| 偶数28以上 | s28,b28 |

正確な基底集合 \(\{7,8,9,10,15,28,85\}\) は幅2増分の天井関数からも
再確認できる。条件付きの無限幅 Lean 定理と、この12入力を消去した無仮定の
公式定理は区別する。

[PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) は
2026-12-08 16:11:06 JSTにマージ済みである。今回、GitHubの現在の応答でも確認した。
その内容は H1 と H2 から親を導く還元であり、両子命題の証明ではない。
候補96源（25還元・71証明候補）については
[提出記録](../../../Submissions/2026-12-08/formal-submit/README.md) と
[回収記録](../compact-certificate-recovery/README.md) を確認した。
研究repo内で同一性を確認できるのは7源で、残り89源は完全回収未達の記録である。
今回、固定 fork commit `49a648823fd1aa9cb66de8886ac7da590f8af5f1` の既知ソースを
一度取得したが、GitHub Contents API は429を返したため再試行を重ねていない。
新しい85源の生成は、歴史的85源の完全回収や Lean 受理と同じではない。

保存前に同時更新 `370fa53948b01cde898d848437023dd6f6584a4d` を取り込み、
[96候補の組立記録](../boundary-submission-recovery/ASSEMBLY_AND_SUBMISSION_20261208.md)
も確認した。run `48057064570` は96候補の組立jobがsuccess、境界候補の
Lean conditional jobはfailureであることを今回のGitHub応答でも確認した。
96源は7つの歴史的同一源と89の再構築版であり、原96源の同一性回復とは異なる。
記録された失敗はB10Conditionalの `lean::memory_exception` で、修正診断は継続中。
研究補助定理のCI成功と、このH1提出候補の検査失敗は別の検証対象である。

## 3. 今回の訂正と数学的な再接続

### 3.1 既約分母の誤記

最新稿の \((9,10,10)\) では

\[
\frac{a}{a+b+c-2}=\frac9{27}=\frac13
\]

なので、既約分母は27ではなく3である。両方の長い幅より分母が大きい例は
\((9,11,11)\) の \(9/29\) である。ただし、この形式は保存済みの \(a=9\)
全幅結果で処理される。特定の構成の仮定外を、元予想の未証明形式と呼ばない。

### 3.2 「小幅の局所 two-arm 階数」は既存の一般定理で処理できる

2026-12-03 の
[Euclidean pole 定理](../../2026-12-03/euclidean-pole-two-arm/PROOF.md)
は、two-arm 系の全 count にわたる一般階数を既に与えている。
この原稿の縮約行列、交差寸法に対する帰納、非零 pole 小行列式、一般次元への
合成を独立に読み直した。今回の紙上監査で重大な欠落は見つからなかった。
幾何の形式証明が完成したという意味ではない。

次元 \((n,p,q)\)、\(1\le u<n\)、\(k=(n-u)p\) として、

\[
L=\sum_{i=1}^{k}x_i\otimes y_i\otimes C
+\sum_{j=1}^{s}E\otimes v_j\otimes z_j
\]

の **generic rank** が、すべての \(q\ge1,s\ge0\) に対して

\[
\rho=kq+\min(upq,ns)
\]

となるための必要十分条件は

\[
\boxed{up\ge n,\quad(n-u)p\ge n}
\quad\Longleftrightarrow\quad
\boxed{p\ge\left\lceil\frac{n}{\min(u,n-u)}\right\rceil}.
\]

[証明全文](PROOF.md) は、旧定理への正確な変数対応、十分性、両条件の必要性を
示す。低 count の場合は [独立な初等証明](ELEMENTARY_RANK.md) も付けた。
これは過去の定理を今回の構成へ再接続した帰結であり、旧低 count 定理の再発見を
新しい成果として数えない。

元の順序付き critical format を数値的に
\(n=(a+b+c-2)/g,u=a/g,p=b,g=\gcd(a,b+c-2)\) と対応させると、
\(a+b+c-2\le ab-1\) から両不等式は自動的に成立する。
ただし、この補助系の第一因子の次元は \(n\) であり、元の \(a\) ではない。
また、row labels と radial labels は別々の因子を使う。この判定だけでは
元の \(r_0\) 点の三方向の接空間を構成していない。

### 3.3 階数の定理と、特定の Fourier 配置を区別する

\((n,u,p,q,s)=(5,3,3,5,9)\) では上の一般系の階数は75。
しかし最新稿の balanced Fourier 配置をそのまま延長すると、各 mode の
残余は \(2\times3,2\times3,1\times3\) 次元の tensor-product 部分空間からなり、
前二者の交わりにより各 mode は高々14次元となる。全体は高々72次元である。
独立に組み直した法1009・1021の行列も72となった。
正しい拡張は、Fourier 配置を根拠なく延長することではなく、Euclidean pole の
実際の因子構成を使うことである。

## 4. 完全証明にまだ必要な部分

最新の [残余写像](../all-residue-receivers-and-critical-rounding/residue_pooling_continuation/REMAINING_ACTUAL_MIXED_MAP.md)
は、\(A=\bigoplus_i A_i\) の各部分に対して局所余法線空間 \(K_i\) を定義し、
共有された実際の因子から

\[
\Psi:\bigoplus_iK_i\longrightarrow
\bigoplus_{\ell\in J}(y_\ell^\perp\oplus z_\ell^\perp)
\]

を作る。元の全接空間の余法線は **正確に \(\ker\Psi\)** である。
局所階数と点数配分の不等式は必要な入力だが、両側の次元が等しいことから
\(\Psi\) の単射性は従わない。成分は同じ \((y_\ell,z_\ell)\) を共有するため、
独立に選んだ一般行列へ置き換えることもできない。

固定有理比率についての有限基底への還元でも、比率の分母が無限に動けば
基底群も無限に動く。その全基底に対する full-tangent の非消失を証明せずに、
有限個の比率や幅の検算から全予想を結論することはできない。
今回の再接続は局所 two-arm 問題の位置づけを訂正するが、これらの実際の
混合写像・最適 full-tangent 基底の非消失を一様には証明していない。

## 5. 一次文献の照合

| 一次資料 | 今回確認した内容と限界 |
|---|---|
| [Friedland, arXiv:0805.3777v5](https://arxiv.org/html/0805.3777v5) | §3のJacobian、Conjecture 5.1の仮定・例外・天井値、境界(5.11)、より強いConjecture 5.2を区別。 |
| [Abo–Ottaviani–Peterson, math/0607191](https://arxiv.org/pdf/math/0607191) | 部分接空間の帰納法。Proposition 4.10は \(\dim\sigma_5(\mathbb P^2\times\mathbb P^3\times\mathbb P^3)=43\)。 |
| [Bruzda–Friedland–Życzkowski, arXiv:1912.06854v4](https://arxiv.org/html/1912.06854v4) | §4.4–4.5、予想の再掲と既知の対角族、数値検証の範囲。数値検証を一般証明としない。 |
| [Jagiełła–Jelisiejew, arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3) | 2026-09-19版、§1.5.2は一般Segre非欠損を未解決と記載。§4.5のgeneric-finiteness判定にはsubcritical条件がある。 |
| [Left to Solve の元問題](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical) | 2026-12-08確認時はOpen。個別のproved表示、還元のマージ、元予想の解決は別の状態。 |

### 強すぎる補題を使わない

\((3,4,4)\) の期待 generic rank は6で、その値は正しい。
しかし5点での期待アフィン接空間次元45に対し、AOPの結果による実際の最大値は44。
したがって、Friedlandの強化版Conjecture 5.2を記載どおりの仮定で使うことはできない。
これは既知の反例の照合であり、Conjecture 5.1の反例でも新規発見でもない。
今回、同じ整数因子を用いて法1009・1013で5点の階数44と6点の階数48を再確認した。
上界の根拠はAOPの定理であり、この有限計算自体を一般上界の証明とはしない。

### concise secant の判定も、未証明の点の存在を置き換えない

\(N=abc,D=a+b+c-2,r=\lceil N/D\rceil,\delta=rD-N\) とする。
既約射影多様体 \(X\) の次元が \(rD-1\)、proper 射の像が第 \(r\) secant なら、
非空 fiber の次元が \(\delta\) 以下となる点があれば全充填が従う。
逆に全充填なら一般 fiber は \(\delta\) 次元。次元定理により、\(\delta>0\) では
有限の非空 fiber は不可能である。既約性等の仮定の下では複素閉点一点での局所fiber次元の
上界でも十分だが、その点の実際の構成は必要である。
この判定は [既存の文献監査§4](../ci-stability-and-universal-detectors/LITERATURE_AUDIT.md)
にも保存されていた。今回の新しい完全証明としない。
次元定理は [Stacks 0B2L](https://stacks.math.columbia.edu/tag/0B2L)、
[05F7](https://stacks.math.columbia.edu/tag/05F7)、[0D4I](https://stacks.math.columbia.edu/tag/0D4I) を参照。

## 6. 実行した検証と確認範囲

- `verify.py`：低 count の1940形式、同じ整数因子を法1009・1013で検算し全件一致。
  同1940形式の明示座標構成を法2で検算。critical deficiency算術434件。
  再seedは不要だった。保存結果は [VERIFICATION.json](VERIFICATION.json)。
- `independent_check.py`：別の列行列構築と異なるピボット順で4つのtwo-arm対照を
  各2素数、literal Fourier対照を2素数、既知の \((3,4,4)\) を5点・6点で各2素数。
  [結果](INDEPENDENT_CHECK.json) は全件、証明・先行定理と一致。
- 今回の有限チェックは式と元の行列の転記を検証するもの。
  すべての次元での結論は本文とその明示された証明依存に基づく。
- 静的 Lean preflight は開始時の278 active modulesで成功。
  これはLean実行ではない。本変更は数学原稿とPython検証のみで、active Leanを変更しない。
- 研究repoの直近完了済みCIを現在のGitHub応答で確認した。
  `48052152508`（head `aa709d56d1883cd3b39f70dd1a53dc21103363a3`）を含む
  直近9完了runはsuccess。開始headの [48055480068](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/48055480068) も21:22 JSTの再確認でsuccessとなった。
  個々のactive補助定理の検証を、アーカイブ全体やH1の公式受理へ拡張しない。
- 保存前の同時更新にはH1専用の別workflowが追加されている。その96候補の
  組立成功・conditional Lean失敗も上記のとおり区別し、新しいactive研究証明の
  成功をH1候補の成功と取り違えない。

再現はこのディレクトリで次のとおり。

```sh
OPENBLAS_NUM_THREADS=1 python3 verify.py
OPENBLAS_NUM_THREADS=1 python3 independent_check.py
```

開始snapshotのFriedland配下にはMarkdown/Textが1558パス、内容SHA256では1103種類ある。
この数値は目録の照合であり、全1103種類の数学的な独立再証明ではない。
重点確認はH1の元定義・祖先・12入力・提出/回収記録、全偶数と小奇数軸の統合原稿、
最新の奇数尾部、旧two-arm全文、最新の局所補間・残余写像、主要一次文献である。
取得不能な歴史ソースもある以上、「今までの全資料を完全確認済み」とは報告しない。

**結論：過去の局所定理の再利用により、最新研究の未解決箇所の分類を訂正した。
任意形式の実際のfull-tangent非消失は未証明であり、完全証明・正式提出の完了は主張しない。**
