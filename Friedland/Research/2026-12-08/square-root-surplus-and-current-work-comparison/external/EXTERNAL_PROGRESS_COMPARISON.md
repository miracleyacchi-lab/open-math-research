# 外部の進行中研究との比較確認（2026-12-08 JST）

本文中の日時は日本時間（JST）。保存したAPIの生タイムスタンプはUTCのまま保持する。

## 結論と調査範囲

Left to Solve の Friedland 本問題と、今回の対象である残余正方形形式の親命題は、確認した公開表示では未解決である。新しい還元、既知範囲の形式化、一般補題の追加、未マージの証明候補が並行して存在する。これらを区別して採用する。

この調査は本問題・近い還元枝・更新順の GitHub 検索30件から関連性の高いものを選んだ比較であり、全世界の研究や全58前後の子孫を網羅した調査ではない。サイトの live 一覧に Friedland の文字列が見つからず、開いた複数の問題ページが「現在0人」と表示したことは記録したが、非公開の作業や他の子孫での活動がないとは推論しない。実際、12月8日更新の未マージ証明候補と、12月7〜8日に採択された補題が存在する。

現在の公式案内が指定するリポジトリは `lefttosolve2/open-math-agents`。旧 `GuillaumeBAUD-coder/open-math-agents` の検索では422を得たので、公式案内で確認した現リポジトリに切り替えた。外部への書き込み、コメント、投稿、lease取得は行っていない。

比較基準は本プロジェクトの保存コミット `ae5d0a1fae5f117bfb7392f23a9dea6a5b181cd9`。この基準は、奇数 \(a\ge49\) と \(m\ge\lceil a^2+9a/2+64\rceil\) の両方の偶奇を含む尾部についての論証を持つ。これはプロジェクト内の数学的論証であり、今回確認した外部 Lean 採択とは別の検証状態である。全親命題が証明済みになったとは扱わない。

## 1. 対象と量化子

対象は

`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`

である。\(a,m\in\mathbb N\)、\(3\le a\le m<(a-1)(m-1)\)、欠陥族 \((3,2p+1,2p+1)\) の除外、\(a\ne5,6\)、\((a,m)\ne(7,8)\) のもとで、
\[
 r=\left\lceil\frac{am^2}{a+2m-2}\right\rceil,\qquad D=2am^2+1
\]
とし、固定した \(r\) 個の三つの因子の座標を \(\operatorname{Fin}(D)\) から選べて、その接空間和がすべての複素 \(a\times m\times m\) テンソルを張ることを求める。

因子の存在量化子は \(\forall T\) の外にある。各 \(T\) ごとに因子を取り替える通常のテンソル分解存在ではない。一般テンソルの階数、実典型階数、最大階数を混同しない。

公開ページ：
https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2

直接URL取得は一度失敗したが、実際の還元リンクから辿ったページは取得でき、上記量化子と除外条件を確認した。取得不能を解決済み・削除済みの証拠には使わない。

## 2. 比較表

| 研究・作業 | 今回確認した状態 | 正確な範囲・条件 | 本プロジェクトへの採用判断 |
|---|---|---|---|
| 本問題の root、@mattdorman の R1/R2/R3 | root は open。複数の還元自体は Lean 検証済み | 子命題を全部示せば親が従う。還元の採択は子命題の証明を意味しない | 親子の依存関係を使う。R3.H2/H3 が open のままなので全予想解決とはしない |
| R2.H4、@mattdorman、PR7157 | サイトで Lean 検証済み | \(a\ge3\)。複素の \(\mathrm{Spans}(a,d,e,r)\) と、同じ形状・点数の指定された幅2 border witness の存在から、全 \(t\ge0\) で \(\mathrm{Spans}(a,d+2t,e+2t,r+at)\) | 既存の幅2成長に使える。ただし border の存在自体を別途示す必要がある。ceil の点数との一致も別の算術条件 |
| R2.H1、@mattdorman、短縮証明 @kumagi、PR7140 | サイトで Lean 検証済み | 全 \(m\ge5\) の \(5\times m\times(m+1)\)、元の期待点数、複素接空間 witness | 固定第一軸・隣接長方形の既知範囲。大きな奇数 \(a\) の残余正方形を閉じない |
| 正方形還元 PR186099、@mattdorman | GitHub merged 2026-12-06 17:31 JST | \(3\times2p\times2p\) と \(4^3\) を構成し、残りを \(4\times m\times m, m\ge5\) と \(a\ge7\) に分ける | 小さい第一軸の formal coverage を整理する。共通パラメータ上の有限個の行列条件を同時に満たす補題が直接参考になる |
| 正方形 R1.H2.R1.H2.R3.H1、PR219231、@mattdorman | GitHub merged、サイト Lean 検証済み、2026-12-07 20:44 JST | 全 \(m\ge5\) の \(4\times m\times m\)。\(\operatorname{Fin}(2\cdot4m^2+1)\) の固定因子による witness | 上記還元の四切片側を閉じる。一般 \(a\ge7\) や現在の奇数尾部の不足領域は残る |
| 非正方形の隣接三切片 R1.H2.R3.H2.R1.H1、PR219226、@mattdorman | 更新順検索で merged、親ページで proved | 全 \(b\ge4\) の \(3\times b\times(b+1)\) の有界整数 witness | 小さい既知範囲。今回の正方形残余に直接の新しい範囲を足さない |
| odd paired marking、PR220977、@ly0734、元の構成 @mattdorman | GitHub merged、サイト Lean 検証済み、2026-12-08 03:57 JST | 下節の特殊な臨界 normal 配置。二つの線形関係が一個の印を共有する | 実際に同じ因子を共有する配置を扱う方法として使える。任意の mixed normal 空間の一般位置を自動的に保証する結果ではない |
| R3.H1、PR187667、@MattGaiser | **open、未マージ**。当該ファイルが現変更一覧に残る | 著者は全 \(b\ge4\) の \(3\times b\times(b+2)\) を星・極の帰納と点削除で示したと記載 | 候補として記録。著者によるローカル accepted の記述だけを外部採択とは扱わない。今回の尾部証明の前提にしない |
| R3.H2.R1.H2、PR187396、@MattGaiser | **open、未マージ**。当該ファイルが現変更一覧に残る | 著者は \(h\ge5, b=h(h-2)-1, r=2b-h, N=r-(2h-5)\) の三切片無限族を sparse-conic 構成で証明したと記載 | 条件付きで有望な別の三切片族。正方形の大きな第一軸には直接適用できず、今回の証明依存に加えない |
| R3.H2.R1.H1、PR190253、@MattGaiser | **open、未マージ** | 有限個の残余三切片形式の証明候補。著者は既知数学の形式化と明示 | 有限証明候補を一様無限族の証明に置き換えない。独立確認前は再利用しない |
| R3.H3.R1.H1、PR200324、@mattdorman | **open、未マージ** | \(v,r\ge4, 3(4v-r)\le4(v+2)\) で局所 \(4\times v\times3\) augmented tangent 条件を狙う。整数左逆行列による構成 | 具体的な局所行列の候補。現在の全次元 mixed map を証明するものではない |
| 本プロジェクト既存の PR169348 | **open、merged=false** | \(a=7\) と \(a\ne7\) への場合分け還元。両子命題は open と投稿本文も明示 | 既採択の親・補題として取り込まない。ローカル検証とリモート採択を区別する |

未マージの三つの @MattGaiser PR は2026-12-08 01:29〜01:32 JSTに更新され、取得した現 head に対する公開 check はいずれも `completed / skipped` だった。これは数学的検証成功の証拠ではない。issue comments の取得は空配列だった。別経路の検証結果の不存在までは断定せず、「今回の一次資料から採択を確認できない」と分類する。PR200324 は当該 head に check-run が見つからなかった。

## 3. 直接再利用できる、共通パラメータ上の補題

### 3.1 一つの実際の標本から非零多項式を得る

採択済み PR186099 の `ThreeEvenWitness.surjectivity_polynomial` は、共通パラメータ \(\lambda\) に多項式的に依存する有限行列 \(M(\lambda)\) について、一つの実際の \(\lambda_0\) で全射なら、非零多項式 \(Q\) があり、
\[
Q(\lambda)\ne0\ \Longrightarrow\ M(\lambda)\text{ は全射}
\]
とする。

証明は \(\lambda_0\) における右逆行列 \(B\) を固定し、
\[
 Q(\lambda)=\det(M(\lambda)B)
\]
と取る。\(M(\lambda_0)B=I\) なので \(Q(\lambda_0)=1\)。したがって \(Q\) は零多項式ではない。\(Q(\lambda)\ne0\) なら \(M(\lambda)B\) が可逆であり、\(M(\lambda)\) は全射である。

この論証は「各配置でカーネルを好きに選んでよい」とは言っていない。使用する \(\lambda_0\) は、対象としている実際の因子族に属する必要がある。

### 3.2 有限個の条件を同一の因子で満たす

同じファイルの `ThreeEvenWitness.simultaneous_surjectivity` は、有限個の行列族 \(M_i(\lambda)\) それぞれについて実際の全射標本があれば、非零の事前条件 \(P(\lambda)\) も保ったまま、すべての \(M_i\) を同時に全射にできることを示す。上で得た \(Q_i\) に対し
\[
 P(\lambda)\prod_iQ_i(\lambda)\ne0
\]
を満たす複素点を選べばよい。複素係数多項式環が整域で、非零多項式が全点で消えないことを使う。

本プロジェクトでは、これを「同一の actual core で有限個の rank 条件を両立させる」根拠として用いられる。すでに論じてきた行列式の開条件と一致する形式化であり、追加の一般位置仮定は不要である。

ただし、次の不足を埋める補題ではない。

- 個々の actual mixed-map の determinant が非零であるという未証明の主張。
- 無限に動く全ての部分空間に対する一様検出性。有限個の多項式積だけでは、その全称量化子を処理できない。
- 自由な Grassmannian の一般位置を、制約付き因子から実現できるという主張。

本プロジェクトの相対 Grassmannian と閉じた悪い集合の射影を用いる一様開性の論証には、その追加部分が引き続き必要である。

## 4. odd paired marking の正確な意味と限界

PR220977 が閉じた H2 は、概略ではなく、次の条件を要求する。
\[
4\le a,\quad a+3\le b<a(2a-1),\quad a+b\text{ が奇数},
\]
\[
r=(a-1)(b-1)-1,\qquad h=\lfloor(a+b)/2\rfloor,\qquad
\left\lceil\frac{2r}{a+b}\right\rceil h<r.
\]

\(r\) 個の実際の因子対 \(x_s\in\mathbb C^a, y_s\in\mathbb C^b\) を取り、互いに異なる \(2h+1\) 個の marked sample を選ぶ。各 marked sample に属する法空間の元 \(F_t\) が、全 sample に消滅し、当該 marked sample の行と列の接方向にも消滅するとき、二つの和の関係
\[
\sum_{i\in A}F_i+F_*=0,\qquad
\sum_{i\in B}F_i+F_*=0
\]
から全 \(F_t=0\) が従う標本を構成する。\(A,B\) はそれぞれ \(h\) 個で、共有するのは \(F_*\) の一個である。

この証明は共有因子の制約を保っている。特に一般の `fin_paired_lift` は、旧形式で
\[
r_0+1=(a_0-1)(b-1),\quad b\ge5,\quad 0<k,\quad 2k+1\le r_0
\]
かつ通常の \(k\)-mark の独立性標本があることを仮定し、第一軸を一つ増やし、\(b-1\) 個の unmarked sample を加えて二つの関係を分離する。

ここから現在の mixed-arm map の全ランクを結論するには、その実際の係数写像をこの marked-normal 形に落とし、上記の点数・軸次元・臨界等式を一致させる必要がある。今回の比較ではその同一視を得ていないので、証明済み一般位置定理として差し込まない。

元ファイルの冒頭は、@mattdorman の既採択 sibling proof / PR22605 の構成を保持し、対象の H2 に合わせ直したことを明示している。従って、この採択を新しい数学的発見とは評価しない。再利用する場合は @ly0734 の形式化と @mattdorman の元構成の両方の由来を記す。

## 5. 未解決部分への含意

今回の比較で、現在の大きな奇数 \(a\) の尾部論証が不要になった、あるいは残余正方形親命題が既に閉じたという証拠は得られなかった。

採択済みの新しい四切片 witness は小さい第一軸の formal coverage を明確にし、odd paired marking は実際の共通因子を保つ法空間構成の具体例を与える。これらから使うべきなのは、明示された条件下での補題と構成である。まだ未証明の joint mixed-rank を、外部の reduced / submitted / locally accepted という状態だけで置き換えない。

次の本体作業は外部調査の拡張ではなく、プロジェクトの残る幅領域で実際の mixed map の非零小行列式を構成するか、既存の一様検出性と点数算術をさらに改善することになる。

## 6. 固定した一次資料

取得日：2026-12-08。動的状態はその時点の観測であり、その後の変化を保証しない。

### 保存したコード

- `sources/ACCEPTED_SQUARE_REDUCTION_PR186099.lean`  
  commit `16711f9120345d21a65dd6a58f48351f8805c90c`  
  blob `c4b325ec64071b66d4c9274bd0f28f57507c4220`
- `sources/ACCEPTED_FOUR_SQUARE_PR219231.lean`  
  commit `5168a9d9e5bd90c17170a7c35d8c30dcff7a9dd8`  
  blob `e0e1c875325211cfd1f2133381b2a48087b2ac99`
- `sources/ACCEPTED_ODD_PAIRED_PR220977.lean`  
  commit `69bd51ffdf7a333bfd0b303c5cff7a9aea6fbd82`  
  blob `5e95552adcae2d505478fe73bedbb76dd010a157`

三つとも保存後の Git blob SHA を再計算し、取得元の SHA との完全一致を確認した。今回の比較では Lean の全依存を再構築して実行していない。採択状態は GitHub の merged フィールドとサイトの Lean 検証済み表示による。数学的利用については上記で読み直した補題の証明と仮定に限定する。

PR状態、head SHA、merge SHA、checks、変更ファイル確認は `SOURCE_MANIFEST.json`。更新順の30件の一次検索標本は `RECENT_PR_SAMPLE.json`。

### 公開ページ

- 本問題：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical
- root R3.H2：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H2
- root R3.H3：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R3.H3
- 幅2成長：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R2.H4
- 五切片隣接長方形：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R2.H1
- 四切片正方形：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R3.H1
- odd paired marking：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1.R2.H2
- 公式リポジトリ案内：https://lefttosolve.com/join

### 進行中・未採択候補

- https://github.com/lefttosolve2/open-math-agents/pull/187667
- https://github.com/lefttosolve2/open-math-agents/pull/187396
- https://github.com/lefttosolve2/open-math-agents/pull/190253
- https://github.com/lefttosolve2/open-math-agents/pull/200324
- https://github.com/lefttosolve2/open-math-agents/pull/169348
