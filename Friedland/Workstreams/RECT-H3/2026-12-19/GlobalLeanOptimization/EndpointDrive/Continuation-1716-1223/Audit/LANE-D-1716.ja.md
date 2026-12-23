# 17:16 D: 実幅帰納・原奇幅基点
前回1630の 6,20,21;56 actual GridSpan と全360行/W376/Q360を固定、再検証なし。b+2/+3も固定。P50公式根変更なし。Lean4.33.1, Mathlib固定, -j1 -M3350 warningAsError, strict/audit22s, 独立K17s, 単一lock, MemAvailable4450000KiB, 標準3公理。
## 無条件偶幅tailの成立
```lean
RectangularH3.WidthStep.grid_six_short_one_even_tail1716 {b : ℕ}
   (hb : 20≤b) (he : b%2=0) :
   GridSpan 6 b (b+1) (expected 6 b (b+1))
```
Check/WidthSixOneEven1716.lean。旧width_short_strict_step1405実例外幾何を消費し、元基点GridSpan 6 20 21 56と真rank=3b−4を強帰納で結合。旧PencilGateの広い依存を引かず尾部のみを即時証明。b<20のrank=3b−3算術も受理。同一Qへの公式消費は未実施。
source SHA 28dda7f807b4574abeb6f70e4607302f93aec9a2584ff409135cf2e8783ebd28
object SHA 0f1c9bf8769c7947118449453d2b304757ab9b15b50bad262ebdbfe4d406c082
strict SHA adea874d47764e4906c6c3c27383f9572cde28aceb85ab6e47c3e6b00ac7ec51
K SHA f6f983886a765a6155030e1043ead46613d2f35bbb3b41bf5576d121aec3105b
strict4.053s/2681348KiB, audit2.041s/2624144KiB, K2.696s/2316712KiB, 標準3公理。
旧WidthExceptionGrid1405/WidthStableRank1225の原BATCH.direct_inputs/replay_inputsを逆到達、55旧archive object、69 first-provider entries。旧receipt/source/object/log SHA一致、再K無し。Plateau旧object SHA c7fc6689…strict再構成一致。FIRST-PROVIDER.tsv、PLAN.json。
## 奇幅基点：原archive完全回収
原 commit 1c1baab72cc94d1bec494002a380ccb9787b7d1f
Friedland/LeanArchive/2026-12-16/Wave11/FinalChecks/PARTS.json
Parts/checked-short-through-six.tar.gz.part000..021, 全体2,199,588 bytes / SHA 1265b917d0ac2b22e8c5533ca3942eed75cf6129c28c77826810905eacb074e2。
原replay logの全ファイル列挙・SHA256SUMS一致。元wit-6-21-22.json、Base/Cache/Transpose、9 Slice、FinalCachedをそのまま回収。原 theorem RectangularH3.QuotientBinary.seed_6_21_22 : GridSpan 6 21 22 59。旧strict log 3公理。ただし現K未実施、受理扱いしない。旧GF2 support 12件(PackedGF2..KernelBool)はP50 manifestの期待旧object SHA完全一致で原sourceから厳格再構成、旧K再走なし。旧Batch hold16.795s。原KernelBoolはEq.refl trueのみ出力、Lean kernelの定義等号判定による証明、native_decideなし。現在の新規再構成(旧sourceだが現objectの独立受理) ReducedRowsから再開中。
元archiveにoleansはないので、真実の欠落証拠の代わりに仮定を導入せず、全original source＋固定witを現制約で厳格・K検証する。seed探索なし。前回6,20,21は再走しない。
## 公式early接続
原WidthEarlyRankJump1520、WidthSixAllThree1550ソースを固定コミットから読み取り。真QはScopeRankTopGuard0711 P、追加Capなし。原earlyRankJump1520 := L a b<c ∨ b<a+2 ∨ expected a b c≠expected a (b-2) (c-2)+a。a6,d1のrank跳躍はb20/21、最初b6/7。小幅初期PencilGateの旧依存22件は今回未回収、既受理P50除外への接続も未実施。奇幅基点が通った場合の全b≥20 tailはCheck/WidthSixOneOdd1716.leanに保存（未検証）。C側のDirectUnboundedRankJumpSixThree1550本体451名の原閉包未回復、公式累積除外とは区別。
17:29時点：SixOneEvenLeaf1716の真early leaf（元Qをそのまま保持し追加Capなし）受理。sixShortOneEvenTailHit1716 a b c := a=6∧20≤b∧b%2=0∧c=b+1。valid_six_short_one_even_tail1716 と early_leaf_without_six_short_one_even_tail_iff1716 Q。Cの単一pending合成は DirectUnboundedRankJumpSixThreeTailRemainders1716（旧D根の全依存待ち）。
奇幅原ReducedRows/ReducedPartsRows/CachedReduced/WordParity/FastPartsの5ソース、Base現checkOld、Cache実リテラル受理。Base strict9.767s/1255700KiB、K3.672s/899764。Cache strict8.753s/2734768KiB、K2.395s/2257236。旧と同じソースだが現オブジェクトのใหม่strict/audit/K受理・原オブジェクトSHAの記録なし。旧SHA一致復元と区別。Transpose/Slice0再開。
## 17:34:33: 奇幅証書現在位置
全旧入力、5新規再構成core、Base/Cache/Transpose受理。Slice0〜2は原8行モジュールそのまま厳格・K受理。Kそれぞれ16.997,15.359,16.954秒（各17秒内）。Slice3原はstrict/audit合格後K17.071s exit124、数学的失敗ではない。RejectedFullSlices/ShortSeed6_21_22Slice3に原失敗ソース/ログ/未独立objectを隔離。二つ4行Half0/Half1を旧宣言・証明文字列そのままで分割し双方厳格/audit/K合格。元Slice3名import-only合成も厳格/K合格。真prefix32/67（q=0..31の四条件全部）。Slice4以降は同じK上限の実測を踏まえ4行単位に分ける。Slice4Half0検証中、最終更新は下欄。
新規公式cut0、条件付きだけでなく真無条件の偶幅tail GridSpanと実一般Q early leaf除外を供給。累積P50は未合成。
## 17:35最終凍結
Slice4Half0 (q=32..35) strict/audit/K受理。奇幅真証明36/67、残31 q（Slice4Half1, Slice4 import-only, Slice5〜7各8q, Slice8末尾3q）・FinalCached・奇幅tail。現GridSpan(6,21,22;59)は未完成。今回はoriginal sourceとliteral完全回収、旧support exact12、旧width閉包exact55、原証明を現strict/Kで再構成する実受理が成果。原Slice3K停止→half分割受理を区別。新投入停止。Check/ACCEPTANCE.tsv とDIRECT-INPUTS.tsv、FIRST-PROVIDER.tsv、ODD-LEGACY-FIRST-PROVIDER.tsv、RESUME.ja.mdを保存。既合格偶幅tail無条件と真Q early leafを保持、公式cut0。親のみGit。
