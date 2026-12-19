# 長方形H3：12月16日原証明を基準とした完成性監査
2026-12-19 JST。第4版の実装分類を訂正する。第4版の設計そのものは変更しない。新規 Lean 実装・担当変更・別チャットへの送信・公式提出は行っていない。

## 判定
- 12月16日には、全厳密領域の実接行列全射を主張する **数学稿と有限再生付録** が実在した。[公表PDF](https://github.com/miracleyacchi-lab/open-math-research/blob/37f4689fbf23b8b918bc817741ff5c31f1bd096c/Friedland/Workstreams/RECT-H3/2026-12-16/paper/RECT-H3.pdf) は全域の結論を述べ、別に上端等号を証明し、依存稿と付録を証明の一部にしている。「数学的完成」との当時の報告が何を指したかは確認できた。これと Lean 完成・公式受理・全依存の独立再証明は別。
- **12月16日版を一字一句そのまま正しいとはしない。** 元の依存稿で用いた静止 Fourier の不等式が実際に偽であり、12月17日に置換された（旧版C4）。**修正を組み込んだ経路について、今回の監査では、不可欠で未修正の C4 を特定できていない。** これは修正版全体を独立に正しいと認定したことではない。C1 に未再審査の深い依存が残るため、現時点の言い方は「修正付きの数学的証明経路が記載されており、監査で現行の必須な未解決命題は確認されていない」。真の未解決が存在しないと断定はしない。
- 第4版の C は、短縮経路の入出力、証拠の pin、未確認な数学、実際の穴を混在させていた。「C だから原証明が破綻」と読むのは誤り。今後は行単位でなく以下の部分別コードを使う。**A に既にある Lean 出口は変更しない**。

## 原版・資料・再生
原典はPDFと、`2026-12-16/complete-rectangular-h3/{PROOF,DEPENDENCIES,LEDGER,REPLAY}.md`。[参照可能な固定アーカイブ](https://github.com/miracleyacchi-lab/open-math-research/tree/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3) の `PROOF.md`、`LEDGER.md`、`DEPENDENCIES.md` の SHA-256 はそれぞれ `73a6d84288973716d8fd5b7a9b355520d976aaa8b4a76db8cacbbb6f3c108d79`、`25d54994614069e1b6e0b2c0e1186a45e22451fdf6bdb5a68e9fd8cbf26db47e`、`ca110498bb44824555b55ea07022a0c2f2119015c3869405fd813ce78d8454b9`。公表PDFは固定公開版から取得してアーカイブとバイト一致、SHA-256 `129bdd6cd113371e2fa49b2182d7e3a0dc67040053969e0c5108b4f077f34456`。元の論文および主要な旧監査01–14の要点、後日の[数学的統合稿](https://github.com/miracleyacchi-lab/open-math-research/tree/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-Integrated) の担当章まで参照。台帳は「寸法枝に残りなし」と記録するが、台帳の自己記述だけは証明として使用しない。

- **C5（版の来歴のみ）**：PDF が引用する元の統合 commit `406860f29b06ae98dba887dbed753496ea0803d` の指定 PROOF raw URL は404、Git直接取得も不成功。**本文そのものが消失したとは言えない**。後続アーカイブの本文と依存書・SHA は存在し、後続の独立監査の pin と一致する。一部の旧参照は生取得が timeout したがアーカイブにあり、ELEVEN、UPPER47、主要な固定依存10件以上は公開版とバイト一致を別途確認。私的な未公開 Lean 草稿の欠落は、原数学の C5 にしない。
- 固定付録 `SHA256SUMS` が一致。`coverage_counts.py`, `packets31.py`, `lower.py`, `upper35.mjs` は今回再実行し、保存ログとバイト一致。狭幅365,855形式の境界、LOWERの31例と幾何への数値入力、UPPER35の補助微分の既存出力が再現した。CENTEREDのHall算術も保存ログに一致。**算術網羅、割当、補助微分階数、実接行列の終端は別の証拠**。全年代の全有限 rank 証明書を clean 再生したという意味ではない。
- 公式範囲は厳密 `4≤a≤b<c<(a−1)(b−1)`。原稿の上端等号の追加証明は不要。`R=ceil(abc/(L+c))` で、固定 (a,b,R) の実標点は第三軸への線形射影で同一 R の小さい c に移せる。元の接行列に戻って非零の abc 次小行列式を取ると、標点各成分の全次数は高々2abc。0..2abc の直積上で非零点を選べるため、その**一つの標点を T より先に固定**して全 T を取る。これは exact 行列から格子への証明であり、局所部分だけの階数を全射とみなさない。

## 第4版のCを再分類
C1 は「既存稿が証明を提示しているが、監査では全必須仮定を追い切っていない」。C1 の記載を独立の完成認定としない。C2 は数学部分を照合でき、形式化または統合だけが残る。C3 はその**新しい短縮**のみが未完、下表の原経路 C1/C2 を変更しない。C4 は具体的な論理の不成立を確認したときだけ。C5 は必要な資料が取得不能なときだけ。

| 第4版の枝・義務 | 原版と修正版の経路 | 監査後 |
|---|---|---|
| firstAxes：a=4,5,6 と残りの長軸 | FOUR/FIVE/SIX、12月17日 Axes の厳密分岐。a=5 の b≤40,E>2b は旧参照が不足したが SMALL item 4 と NarrowFive に照合、a=6 の150候補は小幅／既存GAP／97件台帳内の実例に分ける。 | a=4等の検証済み出口は A。照合済み有限端点の転送は C2。長軸の局所幾何は C1。新しい receiver 短縮は C3。参照不足だけを定理の反例にしない。 |
| firstAxes：a=7–10,12 | SEVEN/EIGHT, TEN, TWELVE の幅ごとの実行列・有限補集合法。12月17日 Axes は先行の early/THIRD を先に割り当てる。 | モジュラー実証人の端点の接続は C2。未再審査の全幅幾何は C1。cE×rL の統一短縮は C3。 |
| ElevenCore | [原ELEVEN](https://github.com/miracleyacchi-lab/open-math-research/blob/43bae3607abe7242e4c23cc53e7fd4f7fe8072a9/Friedland/Workstreams/RECT-H3/2026-12-16/eleven-hundred-and-fourth-gap/ELEVEN.md) §§1–3、HIGHER §§1–3、18補助系、有限の912端点と7割当。補証 HIGHER-actual-fibre は同じペアと実記録を固定して Γ,F を動かす。 | 原稿は **X_i∈K_i の通常リフト**を使い、その運動の支持微分の核を ∏(P∩K_i) と同定する。それを固定してリフト自体を全射とする主張は使わない。従って第3/4版の反例は支援草稿の誤ルート（C3・不採用）に対する反例で、原証明の C4 ではない。照合済みの original support rank・核曲線接続は C2、元の記録支配の全依存は C1。 |
| early：短軸・対角・4ギャップ | SHORT、BOUNDARY、FIRST/SECOND/THIRD/FOURTH_GAP と既存 G59 の同一階数投影・幅伝播。早期の広い大域判定を有限の種から同じ条件で拡げる。 | 確認済みの直接端点に A。アーカイブの実接証人を原型でつなぐ部分 C2。一般奇数対角・極端域の引用幾何で未再審査のもの C1（BAND の項目数だけで閉じない）。 |
| smallDeficit：LongSecond/LongThird | [原THIRD](https://github.com/miracleyacchi-lab/open-math-research/blob/86a6ee8426471beec4089b22aa4eda229bd8e4aa/Friedland/Workstreams/RECT-H3/2026-12-16/first-gap-and-widthfree-third/THIRD.md) と SECOND、後日の Third/ROW3。下端で単調なスカラー条件、上端で実 rank／整数接触、終端の一定分母を使い分ける。 | exact split は A、照合済みの有限 BAND は C2。shared-spine、真の切断と実 dual record、低 E の no-discount を要する箇所の引用確認は C1（HIGHER の別の補証の適用外を勝手に一般化しない）。短い全域縮約は C3。 |
| smallWide：下側、canonical と余り | TWELVE 全幅統合、NEAR12、LINEAR_PHASE、SPLIT_LADDER と実割当。12月17日 Axes13To24 は b=65,600 等の入口を区別。 | 実 catalog は A、照合済み受信先証人転送 C2、紙面の無限配置の依存を C1。単一の新しい全幅 fastShift は C3。 |
| smallWide：CORE_FANS | 原 CORE_FANS §§1,3 の h=q と q+1 の任意 multiplicity・ordered cross/self・共通非零開と使用可能な spare slots、HIGHER の同一実ファイバー。12月17日 Wide の標識/gauge 補証。 | 検証した補助差分・接空間への接続は C2。原稿引用の全域化は C1。614/615/596 の実ジェット化、hReal/hVert の線形因子化で負荷を減らす経路は C3/C2（既存型の移植段階）。この新端点の入力が未接続でも原稿の缺落としない。 |
| outer | SEVEN/EIGHTの外幅、3(c−L)≤b の NEAR と b≤3(c−L) の LINEAR_MIXED、25〜47の Fourier 訂正を使用。 | 元の実受信先を同時に取る幾何の引用 C1。実 receiver の既存部品は A/C2。矩形多項式の新 readback は C3。大軸専用の q′≥150 を転用しない。 |
| BRAID | [TWENTYFIVE](https://github.com/miracleyacchi-lab/open-math-research/blob/fc29f194675232a073a87817aef5ecbf99bffc40/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/PROOF.md)、BRAID_WINDOW と BRAID、12月17日 BRAID-COMMON の parking・共通スロット配置補証。 | 993,694 区間の算術は C2、FIRST_GAP/CUBEROOT/SIX_GATES の引用幾何を C1。新しい Laurent residues による J,C,L,N は C3。原則、元の極限・正規化の証明から始めてもよい。 |
| CENTERED：paired | 原 CENTERED §1–2 の actual core/tail、SPLIT_LADDER §§2,4、後日の CENTERED_AUDIT。同じ生座標で容量と受信先を処理。 | 数値28,335形式が再生された意味で C2。886の既存点は A、decoderから `Plan.grid_of_numerical_masks` への接続 C2。新フィルター・dyadic endpoint・prefix decoder は C3。全容量を到達性だけと誤読しない。 |
| CENTERED：Hall、positive | HALL_WINDOW の h=2/3 と MID_WIDTH の canonical。4,495 Hall の整数再生あり、正予算259,730の分岐が記載。 | 実割当の原典確認は C1、照合済み整数判定を既存実 slotへ渡す箇所 C2。新しい「目標総量だけから capacity」にしない。 |
| PROJECTIVE | PROJECTIVE_COVER、PROJECTIVE_RECORD/CUTS、HIGHER、12月17日の CONTACT-identities と HIGHER-actual-fibre。 | 108→142 の hDense と actual flag は A/C2 の接続。hF は別で、補証に同一実ペア・記録・gauge での証明がある；Leanへの移植 C2、座標/微分を薄くする新経路 C3。数値箱の適用と小接触の全依存は C1。 |
| UPPER47 | [原UPPER47](https://github.com/miracleyacchi-lab/open-math-research/blob/fc29f194675232a073a87817aef5ecbf99bffc40/Friedland/Workstreams/RECT-H3/2026-12-16/all-first-axes-from-25/UPPER47.md) の7系統、CROSS_COST/LIFTS、実Hessian と縮約、12月17日 UPPER47-COMMON。 | original 1,699,694 区間の算術と117補助系は C2 の形式化候補（局所 rank だけではない）。CONCENTRATION、INTEGER_CONTACT の引用幾何、半軸整除、正予算を C1。566/143 への新しい同一基点の jet、conjugation、特殊化は C3。Hessian の r−1<Upper は原経路の E>3b から導ける。Strict だけからは出ないが、原稿の欠落ではない。 |
| largeFirst | FORTYEIGHT / SIXTYFIVE / HUNDRED / BALANCED_HESSIAN / FIRST_1000 の実接触・配置、12月17日の Large/PROOF で訂正された stationary 容量を参照。 | 旧 Fourier の誤りのみ下記の旧版 C4。現行の深い非静止の actual-profile 等は C1（全証明の独立審査待ち）。既存の実出口 A・引用証人の Lean 接続 C2。統一 consumer への作り直し C3。 |

## 実際に特定できた旧版C4
- **命題**：旧 `STATIONARY_FOURIER.md`（§容量、72–81行の特に80行）は、長第三軸と q=⌊E/b⌋>0 から L+c≤ab/q を使う。[原典の固定容量節の置換文書](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3/StationaryGeometry/STATIONARY_48_REPLACEMENT.md) は旧行を特定している。
- **欠落と反例**：E=⌊abL/(L+c)⌋ から出るのは L+c≤aL/q。厳密範囲の (48,48,100) で L=94,r=1188,E=1116,q=23、q(L+c)=4462>ab=2304。これは H3 でなく**中間不等式**の反例。旧稿の小バッチ数 k の上界の根拠が不成立。単に Lean 文が未実装ではない。
- **必要性の範囲**：元の静止排除ルートが必要とするのは全 r の純第二腕を置ける容量。小バッチ独立だけでは足りず、旧式のままではその容量証明が正当化されない。一方、偽の中間命題自体が公式 H3 から必要なわけではない。別の容量評価で置き換え可能で、当該例がすべての代替ルートに失敗するとも示していない。
- **修正の照合**：正しい上界と e₀=⌊b/q⌋>2b/(3q) から k−1<c/e₀<3(a−q)。また σ=r(L+c)−abc、cE/b−r=((a−2)r−σ)/b>(a−4)a/2。a≥48、また中軸帯25〜47で k−1 の上界を上回る。Σ⌊e_j E/b⌋>cE/b−k>r−1 より整数容量≥r。広バッチ枝は別―b幅と余り―を使う。この容量論を大軸の置換稿、中軸の `STATIONARY-25-47.ja.md` に確認。原稿の小バッチ実独立性は別の引用前提であり、この修正が全幾何を証明するわけではない。「過去の成果でも解消されていない」例では**なく修正済み**なので、現行C4に数えない。

## 実装に戻すとき
確認済みの元経路は最短案を待たない。特に、既存狭幅3端点と最終統合器、同一臨界階数射影、CENTERED の原 q:mask の有限受理と既存 `Plan.grid_of_numerical_masks`、Eleven/early の literal BAND の既存端点、PROJECTIVEの108→142および確認済み実ペア幾何、UPPER47の原方式の整数ガードと117補助順序系の受理は、当該範囲の C2/A 部品として扱える。枝全体が C2 とは限らない。BRAID は原稿の合法な共通標点・極限の積み上げを選べ、最適化版の J,C,L,N を必須にしない。largeFirst の Fourier は修正版の範囲を固定してから移す。C1 は「既存原稿を定理の仮定・結論単位で照合」し、C4 として新たな研究課題を作るのは再現可能な論理不成立を特定したときだけ。

今回の結論は、**未修正の不可欠なC4は特定なし、原証明全体の独立認定は保留、原経路に戻れるC2/C3は停止理由にしない**。新規Lean差分は作っていない。
