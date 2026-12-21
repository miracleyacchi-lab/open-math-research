# G29 2342: 原受信先の逆巡回
固定基準 P30 56748553760e7f19c5723eb2a4e84bb279fb7610。旧1192両相受理、1224生成のみ、実行していない。前回配分、g0補完表、実接列・原余因子・頭部の受理物は再検証していない。

実受理は ACCEPTANCE.tsv のみ。g1以降の補完表原本は直前の Continuation-2320/G29/Source/G29OneTargetLiteralFill*.lean をそのまま読み、新しいオブジェクトとログだけをここに保存。SOURCE-SHA256SUMS は今回新規作成したソースのみ。初期Startはネイティブ47次元のY_gとY_prevの列単射、同じ座標射影で先行銀行からの全射を供給。

次の未完経路（ソース名だけで完成扱いしない）：
1. NativeGroup: 元の60組の区間から、group keyを実 receiver（Fin25）として読む。j列の同一groupは元区間 membership と同値。CyclicCommonMatrix2342 にそのまま渡す。
2. GroupKernel / GroupSupport / PackageFill: 長さ≥d+1 の実groupからuを一つ外した後の相補列だけが検出されれば、実Nの切詰めが独立。補完点は既受理の元ラベルと同じ。
3. PhysicalStage / ReceiverReverse: 真の隣接 quotient と核 N を毎段供給し、有限逆巡回の既存補題と placed_products_surj を実消費する。継ぎ足す厳密な入力は n,m の座標ごとの予算（更新後、最終K本）、NativeCoefPack の literal read-back と PackageValid。受信先0では既受理補完表を用いて再現した数値台帳 RECEIVER0-REPLAY.json は、各26座標が23列というだけでLean階数ではない。
4. NativeZPlacement / NativeCoordinateHead / NativeZQuotient / ZeroLocations: gとprevのZを実頭部に置き、予約・補完の原608キーに同じ座標の純積を供給する。選択したQ_gの核と原除去空間の一致が必要。
5. Cyclic側と同じ M, seed, index の hTail に接続。各受信先の局所normalized quotientの階数を原Y/Zの多項式小行列に戻すには、元の頭部と選んだ座標のtail列を同じ行に並べた原row行列の全射性をチャートにする方法を優先。個別のローカル座標を共通rawそのものとしない。

実行：single.sh は同一共有ロック、標準Lean4.33.1 -j1 -M3350 strict22、独立17、MemAvailable≥4450000 KiB。補完は第5受信先以降、同一guard内で最大2件、個別上限と独立Kを保った。PAIR-LEASES.log が実ロック保持、ACCEPTANCE.tsv の各 held は個別受理区間。最初のguardのみ待機時間を計上し重複しない。環境診断：古い merged-k-regular を正規Mathlib/Batteriesより先に入れると外部 native attribute symbol が解決されない。正規のlake envを先にし、アーカイブ依存は最後の補完経路のみ。これは数学的失敗ではない。

新規無条件GridSpan、公式除外、実hTailがない場合は明記する。

この回の追加受理：`native_group_iff2342` と `native_group_literal2342` は元intervalと受信先一致を証明し、`cyclicCommonMatrix2342` の A に使用できる。`choose_physical_g29_stage` は、固定された次ドナーから実 quotient と完全核を内部構成し、外部入力を文字通りの係数パッケージに絞る。受信先0の `zero_literal_exact_budget2342 (v : Fin (ell 0))` は予約枚数＋元補完枚数がK0そのものであることを両相確認した。これは実行列の階数ではない。
