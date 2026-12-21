# 長方形H3 0453：P38復旧と原配置の証明

基準 59346ce2a41814951b9642bf6be77158a43fcdc3。研究ブランチのみ。
第4版・統合稿・第24版と既受理成果を維持。公式提出・PRなし。
公式目標の実名・定義は Official/Target/PUBLIC-TARGET.ja.md の固定上流ソースを参照。

## 公式根：P37。新規公式除外0

RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 :
  H3Exact ↔ Ends scopeAfterG29D2425660203

(4,27,72;77) の無条件 GridSpan は0412で厳格・独立・公理監査受理済み。
元 .olean をSHA ffaf01477828a3f954206fe59ca77a85eade53b77df117e58342c23fea3670d1 で再利用し、
固定点の数値証明を再走していない。

P38の実消費は未実行。原ソース Official/OfficialD242772AfterP370203.lean
SHA 01dfd0ddb502740556ac58b5e0e412a2799b4fd49bc9688c74deef43011db2b2 のまま待機。
次の3宣言は検証すべき型であり、この回に受理した型ではない。

- RectangularH3.Backwards107.valid_fixed_d2_42772_0203 : Valid fixedD242772Hit0203
- RectangularH3.Backwards107.official_after_g29_and_d2_both_0203 :
    H3Exact ↔ Ends scopeAfterG29D2Both0203
- RectangularH3.Backwards107.no_second_deficit_after_g29_and_d2_both_0203
    {a b c : ℕ} (hs : Strict a b c) (hp : scopeAfterG29D2Both0203 a b c)
    (he : deficit a b c = L a b + 2) : False

元の25境界のうち21件の旧オブジェクトを復旧。
15件は原受理SHA一致（後から原本一致を発見したDirectAxesを含む）、6件は原ソースの不足分のみ再構築し厳格・独立受理。
元の境界でなお不足の4件は EarlyThirdGridFromQuotas100、EarlyThirdGroupBalance100、
ThirdGridReceiptBridgeNext、ThirdOfficialAfterRestored387Ends。原ソースあり、依存の不足と分離。
旧G29の17件（元の25境界に含まれる8件と新しく露出した9件）は受理票とSHA一致で復元した。

末尾の同一メタデータ監査：P37単体は1333研究＋79直接標準、
P38合併は1482研究＋79直接標準。未解決先端は双方40。
合併時の149増は既受理のD2証明の依存で、先端の追加は0。
元の25と新しい40は異なる探索境界であり、数学的な未解決証明数ではない。
P38厳格・独立・最終公理監査未実施。P38のOOM・タイムアウト・証明失敗ではない。
主な次の依存は Case3aLocalAbstract0848、旧SharedSpine/HIGHER実幾何、
Early/Thirdの原配置。既受理の論理／固定点そのものを再研究しない。

## 永続復元

CHECKPOINTS.tsv：最大5モジュールごとの原ソース・両相ログ・受理票・oleanの不変SHA。
METRICS.tsv：検証の実測と原ログを別記。測定値が無い相は空欄。
OfficialReplay/ORIGINAL-25-ACCOUNTING.tsv と P37/P38-EXACT-FRONTIER.tsv：
解決済み元境界の型別分類と、今見えている推移依存先端。
Official/Recovery/ORIGINAL-ARCHIVE-PARTS.tsv は旧31アーカイブの固定コミット、
順序付き部品、部品Git blob、全アーカイブSHA。既受理の同じアーカイブは再アップロードしない。
G29-LEGACY-RECEIPTS.tsv は17原オブジェクトの個別source/object/log/receipt付き復元指定。
空ディレクトリへGitHubから実復元：G29原オブジェクト2件と1015原アーカイブ1件を試験、
SHA一致。これは最終P38を空環境で独立検証したという意味ではない。
Exact P38の両相合格後に完成閉包を確定する。REPLAY-P38.md と
OfficialReplay/REPLAY-PLAN.md を使用。重複名・SHA選択未確定では起動しない。

## 中央X.2

同一所有者枠の実LiteralDonor.y読戻し、(78)階数、短枝のhLead/hz/hkill供給、
例外Hallの同じ商での下界、(71)(72)四係数の共通因子除去を受理。
原行列一致と分母・小行列の特殊点非零を仮定したη→θ→δ戻しも受理。
長枝・全ロスター・全Hall・全係数読戻しと特殊点非零は未供給。
X.3/X.4大量算術は起動せず、新規中央GridSpan、Valid、公式切断は0。
正確な宣言と残りは Central/ProofMap/REMAINING.ja.md と封印したソースを参照。

## 一般G9

t=4混合特殊受信先で、原順序と所有者を保持する除去後の実ドナー選択器、
橋を一度数える実ledger費用、所有者商の正確な原係数評価、
P側の同じ原ラベル上の非零多項式引戻しを受理。
条件付きの同一点全余法線消滅は、全対の元行列の hLocal を依然必要とする。
残りは全受信先の実割当、各対の正規化全射、Q側転置の原ラベル照合、
元G2と同じ点のhzero、一般GridSpanと公式根消費。全橋同時δ=0は採用しない。
新規一般領域GridSpan、Valid、公式切断は0。G9/ProofMap/REMAINING.ja.md参照。

今後も実際に必要な義務は 現Scope ∧ Strict ∧ Cap → GridSpan(expected) の全称。
中央とG9だけで残余を尽くすという定理はまだない。

## 計算記録

二相を保存した新規原ログ：旧依存復旧67、中央8、G9 12。これは証明率ではない。
実測欄がある82件の成功試行のみの合計は純厳格230.989秒、別公理監査120.223秒、
独立248.854秒（待機・探索・生成・保存を含まない）。
計測例：中央H0厳格3.526秒/2,443,000 KiB、K3.923秒/2,097,000 KiB、
監査1.979秒、ロック待機11.711秒/保持9.547秒。
G9 t=4実配分・費用：厳格6.177秒/2,645,372 KiB、K5.495秒/2,221,868 KiB、監査2.032秒。
G9同一点の旧巨大型展開は22.084秒・3,057,744 KiBで打ち切り（独立未実施）。
同じ内容の名前付き実ブロック分割は厳格2.212秒、監査2.149秒、K3.064秒で受理。
P38は依存不足で未起動。上のタイムアウトとは別。
空環境への復旧試験はG29原2件のネットワーク含む21.874秒、
旧1015アーカイブ1件1.571秒。新規証明時間と混ぜない。
保存はCHECKPOINTS.tsvで別に追跡し、共有ロックのイベント合計を壁時計とは扱わない。
