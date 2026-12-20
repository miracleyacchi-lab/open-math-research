# OUTER near5–8: literal group と canonical no-left の接続

## 設定と出力
- M = partial source h の全実ラベル数。B = middle ambient width、C = third ambient width。Kf = full receiver f=h+1 の middle quotient width、K = partial receiver g=h+3 の middle quotient width。W=Fin d、d=M−Kf。I=一つの third-group の **実 M ラベルの部分型**。r/R = 全体 raw 配置の mark count。今回の局所入力は source に制限したものなので局所 r=M; 全体 R への raw source embedding は呼出元の責務で、この補題は R を変更しない。
- 受理済み endpoint `OuterNearFullOwnerInstall.near_full_owner_installed`: `hM:M≤B`, `hK:Kf+card W=M`, injective sites e, i∈I から、standing bands を文字どおり含む幅 B−Kf の一次独立な full-owner list Y を構成。strict/K 合格、standard 3 axioms。
- 新規コード `OuterNearActualGrouping.near_actual_group_sites`: `5000≤M`, `M≤K+6`, `d≤6`, g₀:Fin 24 から I={j:Fin M|j.val%24=g₀.val}、e:NearSites I (Fin d) ↪ Fin M を作り、eval の e は元の j.val と完全一致し、(d+1)card I≤K。私有ラベルと anchors は I の補集合に取る。
- 新規コード `OuterNearLiteralSlopeWitness.near_literal_slope_witness`: e に対し source 全 M 個の相異なる slope s、速度 v、t、c₀、ε を与え、same ε で collisionMinor 非零。
- 新規コード `OuterNearLiteralTransfer.near_literal_group_transfer`: 実 R-label roster への src/full 埋め込みで source の座標軸と full の standing line が一致すれば、charge の係数 −1 を実装側で供給し、選択した corrected collision 行すべての transfer 所属を得る。
- 新規コード `OuterNearLiteralGroupNoLeft.near_literal_group_no_left`: 上 2 つの選択を物理的に同じ e と source ambient inclusion で結合する。D−uA1 の実積行一致と A0 probe annihilation、z の選択 third axis T における評価 1 から、canonical ownerKernelFrame(A0) で no-left および owner zero → 任意 selected response を証明する。正確な定理型・import は各ソース先頭。未検証の新規コードを合格と扱わない。

## 次の一手（同じ配置の実 row assembly）
1. R ラベル中 source h の raw labels に v,s と e の値を移送し、full destination f の literal Y/f を roster の同じ所へ置く。h→f=h+1、h→g=h+3。これは旧 i+2 経路ではない。
2. g の owner A0 を own/full-incoming の standing product 行と外側補完で供給する。前者は third probe T が消す、後者は middle literalProbe が消す。これにより hOwner を満たす。hZ は I の third factor を同じ T の単位方向に取る。
3. raw physical rows から pivotSum + slope*driftSum を構築し、same raw R 上で pivot を A0 の行として取り出す。既存 `OuterNearPhysicalRows` と standing band charge を用い、`D-u*A1` が `nearPairRows (collisionPhysical ...)` に一致することを示す。個別の別 chart を貼り合わせない。
4. 上の nonzero minor は各 group ごとの existence。単一の値で all groups 成立と誤読しない。他 groups/ranges を含む共通の実配置、普通行補完、全受信先、全 rank、GridSpan は未証明。group ごとの見本から同じパラメータ空間上の分母払済み多項式が非零と示して積を取り、同時 specialization する。

## 検証
Lean 4.33.1、mathlib 0df444a360eaa60ab8c11dca51a86af692955474。共有 lock と MemAvailable 4,450,000 KiB 下限は維持。
```bash
bash /tmp/h3-outer-physical/replay210.sh OuterNearActualGrouping OuterNearLiteralSlopeWitness OuterNearLiteralGroupNoLeft OuterNearLiteralTransfer
```
各モジュールの strict と leanchecker の両ログを個別に突合。既存 FullOwnerInstall、StandingBands、CollisionBudget 等は再走不要。

## 追加 source（未合格扱い）
- `OuterNearReceiverAxes` は selected middle image を避ける実 `Fin(B−K) ↪ Fin B` を補集合濃度で選び、third probe を literal axis evaluation (`nearThirdProbe`) に固定。
- `OuterNearReceiverRows` は `(standing middle × all third) ∪ (all middle × designated owner/full incoming third)` の実座標行に対し、指定 third k が incoming third embedding の像外なら選択積 probe による消去を供給する。最後の矩形は基底列の一部との重複を許す「行族」であり、A0 の full row rank は主張しない。
- `OuterNearRosterInstall` は source h と full f の互いに素な raw labels 上の値を、`Function.extend` で単一 R-array y に設置。これは local witness で、他 owner constraints と simultaneous open はまだ供給していない。
- 運用メモ: 最初の grouping は35秒上限。slope と transfer の最近の回は RAM 下限で未開始。計算制約（shared lock, RAM下限, -M3350）を引き下げず、必要な場合だけ短い CPU timeout を調整。
