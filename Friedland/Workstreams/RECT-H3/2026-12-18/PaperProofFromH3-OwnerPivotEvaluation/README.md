# 長方形H3：所有行列の明示基底と切断後の評価

固定親 `ac90240d2dd7b296bac8f4d73eaa566770f27fa3`。基底を体の間で輸送する試行はメモリ上限に達したため、所有行列の非零小行列から余因子で直接基底列を作る。標点を取り直さない。

- `FortyEightPivot136`、`FortyEightPivotProvenance136`、`FortyEightPivotColumns136`：所有行列を `[A B]` としたとき、実際の核を `t ↦ (−adj(A) B t, det(A) t)` で張る。この基底の係数は所有座標だけで生成され、環準同型による係数の移し替えと可換。
- `FortyEightOwnerPivot136`：所有行の独立性から必要な小行列を自動選択し、元の標点の座標順に戻す。基底構成の厳格ビルドピークは 2,495,968 KiB、3.742 秒。旧方式が達したメモリ上限を上げていない。
- CENTERED: `CenteredHistogramPair.grid_of_histograms` は、任意の初期スロット配置から、Lean 内の抽象ソートとヒストグラム条件で反対順割当を構成し、既存の配送下限から `GridSpan` を得る。全域でのマスク存在・閾値検査は別。
- SIX_ONE: `SixOneRootRoster137` は分離した複素多項式の根を重複なく並べ、巡回順と対応させる補題。根の構成と全体の実配置への持ち上げは別。

すべて標準公理のみ、厳格ビルドと独立カーネルで確認。検証ログをソースに併記。公式長方形H3の全域証明・提出ではない。

## 同じ標点での評価と、均等化後の階数比較

- `FortyEightOwnerCut136` は、選ばれた所有列だけから作る係数体で明示基底を作り、実際の切断空間の式 (8) を証明する。切断空間が全座標に依存することを許す。
- `FortyEightLocalSample136`、`FortyEightOwnerCode136` は、同じ標点上の実所有者ラベルを除いた評価を、支持を持つ部分符号の同じコードに移す。
- `FortyEightOwnerJoint136` と `FortyEightOwnerProduct136` では、任意切断の積の階数下界に必要な一般位置の親形式を既存原稿の多項式射影で構成する。旧 `FortyEightOwnerProjector` は統合済みの宣言を import するよう修正しただけで、定理・証明本文は不変。
- `FortyEightOwnerPost136` は、列への分割で接空間側の階数を増やさず、余次元合計がちょうど `H` になることを使い、実際の切断と固定した一つの部分符号から数値排除の前提となる不等式まで通す。
- SIX_ONE は `SixOneRosterCycle138` と `SixOneFixedRoots138` で、同一の真の巡回行列で前回仮定としていた分離根と左核ベクトルを構成し、6・7の巡回幅について二つの評価核の上界へ接続した。大域の配置・変形は別。
- `FortyEightMixedGlobal136` は、同じ標点配置に均等化・一般位置・切断評価をそろえ、数値条件が矛盾を与える場合に、対応する一般配置の階数障害を否定する。この定理に入れる元の幾何学的な障害・階数条件の導出と、全形式への適用は未完。
- `FortyEightRealChart136` は、実開集合で恒等的に零の多項式を複素数上に移す。元の接触・階数の問題で必要となる有理チャート自体を作る証明は含まない。
- `FortyEightMixedCatalog136` connects the same-mark theorem directly to any of the 938 kernel-checked rows. The remaining hypotheses are the numerical inequalities for the actual geometric profiles and production of the generic complex incidence from a genuine defect. The join itself requires no new finite computations.
- SIX_ONE's `SixOneLiteralRank138` and `SixOneDivisibleBins138` verify local surjectivity of the physically positioned two-bin receiver tests with the constructed six-/seven-cycle roots, in both positive remainder and divisible cases. They do not provide the normalized source velocity limit or the global SIX_ONE rank.
