# 長方形H3 第4版：共通幅・実スロット・同一点の接続

第4版の命題と担当を維持し、公式提出していない。基礎の研究ソース pin は `d367950139538e540e52769a5f49dd9bf3ef0db7`、Lean 4.33.1。従来の2,606区間の受理は再生せず、既存の受理定理をimportした。以下で「両検証」は厳格Leanと別過程のカーネル検証をいう。

## CENTERED：配送と容量

- `CenteredGroupedWidthRange.grouped_mass_of_range` は同じキーを幅内・幅区間内で2段にまとめ、各幅・形式・剰余セルについて既存の受理済み区間のパケット荷重に戻す。`all_paired_mass_of_grouped_blocks` は一定幅の全ブロックから全形式へ移す一般定理。両検証済み。これは全ブロックの検査が合格することを前提とする定理である。
- 全28,335形式に対する別の正確な整数集計では、単独幅35,519照会を2幅ずつで25,683、4幅ずつで20,707まで圧縮できる。点数は区切りを b=a に揃えた場合で、既に検証した幅を除いて区切り直す実再生の照会数とは区別する。実2幅 b=98,99 では、別々に検査11.376秒・2,592,932 KiB、2段方式10.878秒・2,417,148 KiB。4幅の実カーネル計測はログ参照。
- 既存の27幅・289形式は保持し、a=25の 45～56 の12幅を新たに両検証。合計39幅、対応する452形式の配送入力（形式数は整数集計）。残りの実レシピを主に4幅ブロックにし、段階実行の対象は621ブロック。全2,415非空幅をカーネルまで通したわけではない。
- 容量の一般ゲート・定数区間検査の既存証明、および配送と同じ `Plan.paint` に限定する `ActualRunReceipt` を維持。`grid_of_literal_plan_bands` を両検証。実 `Plan.paint` の2帯と容量・需要を入力すると、別マスクやラベルの展開証明を経由せず直接 `GridSpan` を得る。457,921受信先・484,888受信先それぞれの実入力を供給する全域証明は未完了。

## Hall：実ロスターからの整数接続

- 紙面の全4,495形式で、元の受信先ずらし k=2 が成立することを整数集計で再現（窓が2の4,489件、窓が3の6件）。転送表を作らず、各点の供給・需要累積和から一つの整数シフトを取り、上限を照合した。供給・需要の等式、窓、元の局所容量と長さの不等式を検査しているが、全件Lean合格や実接空間を意味しない。
- `rosterHallLift_succ` と `rosterHallLift_interval` は元のスロット数を累積差に同定。`hall_roster_short_cut` は一周になる端の切断を総量一致だけから処理。`hall_roster_slots_of_shift_check` は同じ辺数に従う送・受両側の有限スロット割当を返す。既存周期輸送、行和・列和を再利用し、全て両検証。
- `hallLeastShift_lower` と `hallShiftCheck_of_upper` は最小シフトで下限制約を自動化。`hallOwner_two_legal` はずらし2で候補が元の送信者・後続の印にならないことを証明。`hallFixedSlots` は元のfloor-ownerのマスクなし整数ロスターへの接続、`hallSenderProductSlots` は実印番号と方向番号の積を送信スロットに同定。ここから紙面の arbitrary-margin 分割を作り、実多パケット配置を建てる段が残る。

## positive、BRAID、実記録の進展

- WIDE/G28: `wide_grid_of_shared_block_recipes` は共有星の左右を**同一**レシピと同一点のブロックに保ったまま、局所の合同階数証明から公式GridSpanに接続。選択列の分離・正規化、同一の極限での各sliceの階数からのブロック階数、互いに素な相手付きペアからの区画も両検証。`wide_local_block_rank_from_no_conormals` でO1の消滅双線形形式条件をそのまま閉じればよく、行列再組立は不要。全域で必要なマッチングと局所階数を供給したわけではない。非共有構成が40不足する (25,47,75) を避ける方針を維持。WIDE残166,293のうち偶82,008、奇84,285は整数集計。
- BRAID: (25,100,185;1502)、受信先0、ドナー22の近方1枠＋遠方4枠、計105行（前回の21に遠方84行を追加）。`g0_near_flat_105_physical` は一つの実配置上で実接空間所属と同時の独立性を得る。大規模、小規模いずれの行列式検査も追加せず、共通核の係数復元を使った。両検証済み。重なる主・副ドナー、parity/parking、全受信先の結合は残る。
- PROJECTIVE: 同じ極大階数の固定アンカーで非零余法線を構成し、固定アンカーの実速度を保つ多項式曲線を得た。`actual_outer_columns_with_motion_readback143` は実borderの階数条件の下で同じ Z の外部旗を実現し、143の dZ に同定する。これら2ファイルはいずれも両検証済み。物理borderの階数支配、P側、同じ点の費用比較は未完。
- ElevenCore: `eleven_actual_graph_record` は実Q・六グラフ・first-four・47補正・3予備行を一つの実記録に結び、両検証。元ブロックからの密度、実スカラー入力は明示。13節点で53積列を独立にするseed（47非markedを3予備へ16/16/15で割当）を別に数値確認。mod1009の53小行列式293は厳密整数、Lean未検証。実記録全体のファイバー上界は未完。
- CORE_FANS: 私有像値域の型輸送を別補題に分け、624の相殺を同じ z₀ で保つ。61620の実行列微分から596の hReal の形まで両検証。hVertの残差アダプタ単独は厳格Leanで検証、同じ614の選点で596を一括適用する箇所は未完。

## 未完の出口を混同しない

狭幅は `NarrowFinal28`・`U35Final` を維持。段階再生中の `MidLowerResult` が出来てから `SmallLowerAssembly27`、`MiddleFinal28`、`PaperRows` child へ進む。今回のログで最終の独立合格を見ていない。

| 欄 | 最短ルートと残る義務 |
| --- | --- |
| firstAxes | `firstAxesCell_iff_offTerminal127` で末端 plateau は除外。残る長軸 off-terminal の実SIX_ONE読戻し。 |
| largeFirst | `no_actual_profile_catalog139` は幅・欠損と行形の条件付き。実接触の同一点 `hProfile`、full-spark、実費用を供給。 |
| smallWide | 既存の短軸出口を保持。今回 CORE_FANS が hReal/hVert の入力へ進展、実同一点の596と残る離散枝。 |
| early | 合格済みの三一般帯と偶数対角を再利用。奇数対角と未被覆ギャップの実配置。 |
| smallDeficit | `SmallDeficit87.exact_split` で短軸と L+6 以下を除去。L+6<E≤2b と 2b<E≤3b の長軸実切断。 |
| outer | 56→59の実枠を利用。全受信者で同じ実記録を選び、左関係なしを width≥400a で供給する。 |
| braid | 近・平坦遠の105行は実例。重ね合わせに必要な配置と全受信先、次に全BRAID。 |
| projective | 実アンカー・余法線・外部旗、残る P・実border・同一点費用。 |
| centered | paired全幅、両容量ブランチ、Hallの多パケット実装、WIDE/G28の具体レシピ、等号層/G12/T45。 |
| upper47 | HIGHER/MARKEDの終端共通化を維持。raw actual frame、INTEGER_CONTACTの実平衡と Hessian、CONCENTRATIONの実packed rankを別に供給。 |
| 旧狭幅3欄 | smallUpper34 と smallUpper35 の検証を維持。smallLower は段階再生、3欄のPaperRows統合は未確認。 |

新しいアダプタのソースサイズ・時間・RSSは研究環境での測定。推移依存を含む公式512KiB/1200秒/1800秒を満たすとは主張しない。
