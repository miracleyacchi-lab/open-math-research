# 長方形H3：定理・接続単位のLean実装可能性監査
2026-12-19 JST。第4版の設計は固定。新規の大規模実装、担当変更、別チャットへの送信、提出・新しい公式 reduction は行っていない。本資料の小さな試験ファイルは本番宣言ではない。

## 判定規則
L0 既存定理をそのまま適用、L1 型変換・算術・短い接続、L2 既存数学を新しい局所補題にする、L3 複雑な実装・補助理論、L4 元の適用条件と出力をまだ照合できない、L5 具体的な数学の不成立、L6 不要。**L4をL5に昇格させない。** 旧Fourierの誤不等式は修正済み。Elevenの偽の固定支持全射は元の原稿の仮定でなく、採用経路から除外済み。今回の監査で新たに残存する原証明の L5 は確認されていない。L0 は *入力が供給されれば* 既存対応、領域が全域で閉じたという意味ではない。
 
状態は S=source/typeの静的照合、E=実Lean elaboration / 短い compile、K=そのモジュールの独立カーネル再生、旧K=アーカイブ記録、O=公式受理。「別モジュールで K」「#check E」「二つの間を実際に合成して K」を混ぜない。

根みち（数学的依存）：
`OMA.…H3` ← 既存R1.main（H1受理済、残るH2 child） ← `Reference.H2` ← `PaperRows child` と `Middle` ← 既知出口＋残余10欄。full の照合は `Reference.strict_literal` と `Backwards107.literal_h3_iff_paperRows`。`OfficialCore107.all_iff_ends` は元の `Scope` 上の `Cap` を使う。`Need` は strict、元のP、Cap、`c=a+b+1→ThirdTail107`、`Late` は `Need`＋13≤a＋L+5≤c＋3b<E。低幅3欄を狭めて流用しながら元 `PaperInputs` の全域を主張しない。 
 
添付 [MODULE-EDGES.tsv.gz.b64](MODULE-EDGES.tsv.gz.b64) はアーカイブ参照の**静的 import グラフ**、[scan_pins.py](scan_pins.py) が根→当該ファイル行→blob一致を再現する。入次数や件数は証明の完成率でない。`NOT_INDEXED` は走査対象ディレクトリ外の既存モジュール、欠けた別アーカイブや未照合名を含む。`AMBIGUOUS` は同名異blobをわざと選んでいない。数学的な辺とは本文§2/3を使う。全依存の完全ビルドグラフではない。
 
## 全13欄の辺：依存の所在・残り
正確な外部の型は Phase3 の [TYPES-v3](https://github.com/miracleyacchi-lab/open-math-research/blob/7b2f0ad3c384e0f4f6df2bd4f157a6d9a58fa905/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/Phase3/TYPES-v3.ja.md) とアーカイブ `PaperOrder126` / `MiddleAndRoutes107` の転記を基準にする。以下は接続先の型を変えずに **未供給の引数**を指す。固定ソースと型の短い補助は [CONNECTORS.ja.md](CONNECTORS.ja.md) 参照。
 
| PaperInputs宣言 / 管理順 | 必須の辺（有限経路は終端出口へ先に dispatch） | 変更する最小モジュールと段階 |
|---|---|---|
| firstAxes 1/2 | 既存 `four_complete`, a≤12短軸の `short_through_nine`, `ten_eleven_short`, `twelve_all_short`, `firstAxes_terminal127`。先行の `Need.strict`, L+5≤c を取り、E≤L は terminal。長軸の SIX_ONE は `grid_of_common_receiver_reduction` に **hthird,hreceiver,hguard,howner,hfactor,hactual** を同じ実配置で供給（個別局所 rank は不可）。5～12の旧有限証人は target の expected と同じ端点だけ射影。 | `FirstAxesKnown.lean` L0/L1、`SixPhysReadback.lean` L3、長軸原典の未照合 L4。Eleven は下記の専用辺。 |
| largeFirst 2/13 | `PencilGrid39.pencil_grid39`, `MixedTerminal40.balanced_grid40/tall_layers40`, `AspectTerminal36` の不足 family、`FlagBand34`、wide rates の実端点を先行。`FourierStationaryClose131/FourierActualWord132` に必要な真正な放射商、バッチの rank と同じ元の R 個の標点。この元の実 profile を `FortyEightActual*139` の順序付き actual obstruction に渡し、938算術行とは分離。 | `LargeKnown.lean` L0/L1、`LargeProfileReadback.lean` L3/L4。古い ab/q を使う静止式は L6、訂正 aL/q は原稿の使用範囲のみ。 |
| smallWide 3/4 | `explicitPureGrid148` catalogue なら既存終端、`grid_of_fastShift148` は true の証明に合法幅・整数shift等を合わせる。b≥600、高側だけ `coreFan_grid_of_actual_charge206`（`¬SpanAt → CoreFanChargedObstruction206` が入力）。低側や h=q, h=q+1 の全域はこの206を当てて消さない。 | `WideKnown.lean` L0/L1。`CoreFanSameBaseCharge.lean` L2/L3/L4、613/618/620/624/626/629/595/597/596の実点の辺を分割。 |
| early 4/1 | `even_diagonal_grid127`, `early_even_diagonal_grid127`／`EarlyScope127`、`first_band39` の狭幅、a≤12 の短軸、`third_gap_thin_family_grid109`, `known_unified_grid109`, `third_wing_unified_grid110` の既知集合。`Need.third` と actual third-tail の否定を用いる。`early_split` の6枝。等号c=Lで偶数側の下方射影には **expected 等式** を供給。 | `EarlyKnown.lean` L0/L1。`EarlyRemainder.lean` L2有限証人、L3の奇数対角・一般短軸とギャップ、L4の旧 scope。 |
| smallDeficit 5/3 | `SmallDeficit87.exact_split.mpr ⟨second,third⟩`。既に c≤L と E≤L+6 を内部で扱う。`LongSecond` は L<c,L+6<E,E≤2b；`LongThird` は L<c,L+6<E,2b<E≤3b。低欠損だけで上側接空間は出ない。 | `DeficitSecond/Third.lean` L2の有限ゲート、L3の actual record/cuts。E≤L+6 は保存 frontend と fresh K を区別。 |
| smallLower 6/5 | `Packet.Lower26.smallLower` ↦ `Middle.smallLower`。a=13..24, b≤64, L+5≤c,c+6≤2L を保持。戻りは SpanAt、その先で `grid_of_complex` 一度。 | `NarrowMiddle.lean` L0/L1。ピン済み終端再利用、個別証明 L6。 |
| smallUpper34 7/6 | `SplitBatch27.Narrow.smallUpper34` ↦ `Middle.smallUpper34`。b≤34, 2L≤c+5,3b<E。厳密上端を維持。 | 同上。 |
| smallUpper35 8/7 | `SplitBatch27.Upper35.smallUpper35` ↦ `Middle.smallUpper35`。35≤b≤64, 2L≤c+5,3b<E。34/35 の間に隙間なし。 | 同上。 |
| outer 9/8 | Late,25≤a≤47,400a≤bを受け、b≤3(c−L)／3(c−L)<b を最初に分ける。LINEAR_MIXED の far と、near `OuterNearReceiverFrame59.corrected_onto_of_no_relation`（A*P=0、(D−u*A1)*P の左関係なし）。その `P` は各受信先の同じ実評価、単なる配置数ではない。 | `OuterDispatch.lean` L1、`OuterActualReady.lean` L2/3、古い適用域を引き直す L4。大軸専用 OUTER-TAIL の q′≥150 を無断投入しない。 |
| braid 10/9 | Late,25..47,4a≤b<400a,c≤L+b。HALL、MIX の既存出口前処理、三型の各受信先で literal J, 実列結合 C, 行操作 Lop, 正則 N, o の `Lop*(J*C)ᵀ=diag(X^o)N`、det N(0)≠0。`lift_normalized_minor` の入力を構成するのは別辺。 | `BraidNormalize.lean` L1 algebra 試験、`BraidActualSlots.lean` L2/3、CUBEROOT・型ごとの仮定照合 L4。同じ group parameter で hzero。 |
| projective 11/10 | Late,25..47,4a≤b<400a,L+b<c。108の `ProjectiveDescended` を destructし 142 の hDense。選択/外部の有限添字を `Fintype.equivOfCardEq`、actual literal max d と `b.good`、hLong/hDef/hOutside を供給。142後は同一記録 hF と143/566 の物理費用。数値の幅枝は別出口。 | `ProjectiveCardReadback.lean` L1/2（108→142 は未live）、`ProjectiveActualCompare.lean` L3/L4。hDense 再証明 L6、hF と同一にしない。 |
| centered 12/11 | Late,25..47,b<4a,c+6≤2L。canonical, Hall, paired。`Plan.grid_of_numerical_masks` は D,ha,hn,hc,hp,hs,cap,demand すべて必要。最大閾値の直接 checking か monotone overlap を証明し、`rawWeight` を actual mask と同一視。Hall は**一所有者多パケット**、既存一owner一orderedPacketの `Round` に流量だけで入らない。 | `CenteredOverlapCap.lean` L2、`CenteredFiniteDispatch.lean` L2、`CenteredHallSubpacket.lean` L3/L4。paired の geometry・探索最適性・per-format rank は L6。 |
| upper47 13/12 | Late,25..47,b<4a,2L≤c+5。一つの right-cap integer selector。早い divisible/short-denominator/matching/even-pencil。残る canonical, half-a, concentration, HIGHER, INTEGER_CONTACT, MARKED は別ガード。HIGHER/MARKED は`physical_pointwise_rank_upper566` / `HigherSameRealizedCharge143` を同一点で使用。整数接触は signed caps + Hessian、concentrationは直接物理 rank。 | `Upper47Known.lean` L0/L1、`Upper47Guards.lean` L2、`Upper47Actual*.lean` L3/L4。sqrt/二分探索の最適性 L6。 |

上表で H3 全体の無条件出口は未完成。実在する数値 predicate と実 geometry を結ぶ完全な定理型が未決な箇所は、**L4の未確定仕様**であって、架空の `hActual` を付けた新規終端を完成仕様として扱わない。

## 公式提出の順路・測定
一次案は受理済み R1/H1 を再利用し child を1ファイルへ。子の完全名 `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1.H2`。[公式 lint](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/lint.py)・[check.sh](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh)・[子の公式ページ](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2) を基準に、前提は512KiB（例外リストで対象なしの場合）、依存1200秒・proof1800秒・指定親 import、追加はMathlibのみ、通常3公理。研究キャッシュ由来の補助モジュールを公式許可とみなさない。
 
宣言単位で実 `OMA.solution` から type/value の依存を取り、許可親とMathlibで止める。抽出後の bytes、clean build、proof、本番lint、RSSを実測。小法分枝の補間を消せる場合と他の枝で一度使う場合を分ける。静的グラフ本文の容量は提出証明の容量ではない。全証人がまだ無いので 512KiB に入る証拠は未取得。入らないと実測して初めて独立な2–4仮説への既存規約準拠分割を比較。**新公式reduction・提出は作成しない**。

## 比較・試験の実績
| 接続 | fresh strict / 最大RSS | 独立 replay / RSS | 範囲 |
|---|---:|---:|---|
| RootProbe | 2.086s / 3,038,952 KiB | 2.570s / 2,629,036 KiB | 既存終端と Cap の合成、Strict (4,4,8) の実 GridSpan |
| FactorProbe | 2.056s / 1,958,176 KiB | 2.283s / 1,678,716 KiB | mathlib codRestrict₂、同じ値と rank。actual dZ が range に入ることは仮定 |
| BraidProbe | 2.211s / 2,333,572 KiB | 2.360s / 2,020,720 KiB | hrows/hzero を与えた後の長方形 J の全射への圧縮。BRAID各型の証人は未構成 |
| CenteredHistogram | 6.554s / 1,583,304 KiB | 2.079s / 1,331,336 KiB | 既存 opposite/histogram |
| CenteredHistogramLabels | 1.652s / 1,626,104 KiB | 2.281s / 1,372,360 KiB | 既存 label capacity |

すべて研究pin・依存キャッシュ下。`BraidProbe` の初回は `Matrix.isUnit_iff_isUnit_det` の引数を省略してエラー、Aを明示して再実行した。失敗ログも残す。Eleven の351/294/297/549/605/364、CORE_FANS の596/597/624/629は live #check、公理確認、該当既存カーネル記録を照合。合成は未実行。UPPER47 の符号付きcapは Target のみで stdin E、K はまだ無し。PROJECTIVE108/142 と PaperOrder126、狭幅3の大きな全部の依存を今回 clean build していない。

工数見積は測定した試験と実装規模を分離する。L1は小さなAPI呼出・算術（上の実測）、L2は単一 checker/soundness と厳密な範囲の接続（新規ファイルを見込む）、L3は実 rank/flag/cap の型が集まるまで見積不能、L4は元の供給者・受理型の照合待ち。抽象代数を拡大するより、FactorProbe の既存 `codRestrict₂`、BRAIDの矩形圧縮、CENTEREDの数値のみの checker を優先。CPU/RSS の小さな測定値を全H3の見積に外挿しない。

グラフの配布: `MODULE-EDGES.tsv.gz.b64` を `base64 -d MODULE-EDGES.tsv.gz.b64 | gzip -dc > MODULE-EDGES.tsv` で復元。根からの静的走査は2,047 exact blob、19 ambiguous、641 not indexed、166 toolchain module。非 indexed は recursive closure **未解決**の境界であって数学の未解決の数ではない。パスも含む完全な静的出力は `python scan_pins.py > STATIC-IMPORT-GRAPH.tsv` を固定2版を持つ研究リポジトリ内で実行。定理の仮定供給の完全性は本文の表から別途判定。

**今回の到達点**：上記の主な3つの接続は小試験でしきい値を通過。すべての領域で最適な Lean 化経路が確定したわけではない。特に、CENTERED の Hall grouped readback、BRAID 実3型、108/142の live 合成と143、CORE_FANS同一基点の実変分、UPPER47実Hessian/record、largeFirstの actual-profile には L2〜L4 が残る。これらの型・推移的依存を全部確定したかのように報告しない。
