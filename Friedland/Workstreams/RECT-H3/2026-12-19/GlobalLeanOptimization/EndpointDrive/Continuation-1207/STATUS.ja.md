# 長方形H3：12:07継続の検証と再開
指示の旧資料は73fd08813259ff2efbe21728df98a95482908e81。後続の受理票を照合し、今回の実起点は86b2e451b3b14cb10e27b55fae3be1e835e64256、研究ブランチ research/rect-h3-global-lean-plan-20261219。第4版・統合稿・第24版・既受理成果を変更せず、公式提出・PRはしていない。
 
現行の正式根はP37。RectangularH3.Backwards107.official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203。P38本体と3原宣言は未起動。今回新たに閉じた無条件GridSpan領域と公式除外はともに0件。元の公開H3Exactは未完成。旧図式の型とScope/CapはAudit/BASELINE.ja.md。
 
## P38の依存と復元手順
69束を束単位で再取得せずにSHA照合し、最新閉包の182個の取得元とメンバーを確定。固定遠隔束1件（spine-06）から空ディレクトリへ3件をまとめてSHA一致で復元。ダウンロード2.436秒、照合・展開0.080秒。元証明再実行なし。これは完全な空マシンへのP38再現ではない。索引と手順・試験はOfficialReplay/ARCHIVE-INDEX.ja.md。
 
ThirdGridReceiptBridgeNextは元ソースと直の2importのSHAが一致し、厳格・公理監査・独立を通過したが、新オブジェクトfe118b1a…は歴史pin 1cdd4fb8…と異なる。分離された下流ThirdAllocationPacketDispatchNextが新Bridgeを消費して厳格・独立・標準3公理監査に合格し、Dispatch自身は旧SHA 007f4308…と一致。これはBridge自体の完全復元または旧公式根への消費ではない。最新閉包にはBridgeの別オブジェクトを無断選択していない。旧参照のPacketReceiver、PacketFibre等の推移の差も記録。原因は断定していない。OfficialReplay/BRIDGE-DECISION.ja.md、Recovery/Early/BRIDGE-*.tsv、分離消費のSealsを参照。
 
## 中央X.2
正余りの零欠損近接枝で near_canonical_owner_actual1207 が、同じηと元ラベルから実標点・実モーメント重み・補償を作り、非零εで実受信行列の転置単射を与えた（ρ=0、元所有者についての次元・標点適合などの前提は残る）。near_restore_physical_tail1207 が同じ所有者の実列を保って非零ρへ移す。x2_same_exceptional_frame1207 は固定した射影P・所有者Uiの下で、所定の(77)の交わりとHall用の基本像次元を一体として実現。すべて厳格・独立・標準3公理で受理。全所有者の同じ配置と全受信行列の転置核、共通H0、全Hall/Rado、原Mの大域h0/hReadは残る。長枝は近接証明に置換せず独立義務。Central/EXIT-CHECK.ja.mdに次の型を明示。
 
## 一般G9
g9_even_wide_special_schedule1207 が偶数費用の純広幅枝（t≥6等の実算術条件の下）で、同一の元割当から全binのhsel/hcover、特殊受信先とfull受信先（u≤j.val）の実hLocalを供給。普通受信先 j.val<u のhLocalを含まない。g9_owner_annihilator_reads_tail1034 と g9_literal_slice_quotient1034 で元tailと両軸の同じ元sliceを読み戻した。左右P/Q原試験、残る各binの局所全射、同一raw点、G2のhzero、元GridSpanは区別して未完成。G9Allocation/CONSUMER-BOUNDARY.ja.md、Verifiedに型と原ログを保存。

## 最終の原SHA選択と計測
旧Early直前2名（EarlyThirdGridFromQuotas100、EarlyThirdGroupBalance100）を旧.olean SHA一致で解消。元25境界では前回21にこの2件を加えて23個が選択された。しかし上流のEarlyThirdReceiverCeiling100、EarlyThirdAnalyticBalance100の旧SHAはなく、受理済みの別バイトを使わず旧pinで再計算した結果、2入口が新たに露出して厳密な未復元先端は18から18のまま。EarlyThirdBudgetIdentity100にもさらに上流のバイト差がある。試算の17（全新候補を無検証で採用した形式のimport調査）は正式な再開数ではない。P37選択研究1457、P38 1606、標準境界とも100。旧39～40境界区分との単純比較ではなくFinalUnion・差分・元25再集計参照。
 
起動78、全三相受理56、未受理22、未起動24、SHA不一致による検証前の却下1。古い失敗と新しい受理版は別データ。根の未起動、数学的不足、局所的なLeanエラーや検証時間切れは別分類。固定 Lean 4.33.1、現行Mathlib、-j1 -M3350、warningAsError、厳格22秒、独立17秒、メモリ床4,450,000 KiB。名前付き監査の許容は propext/Classical.choice/Quot.sound。Sealsは各3件以内、型と原ログのSHAはMETRICS.tsv。純時間・ピーク・キュー・ロックはOperations配下。未起動・棄却は証明の否定ではない。今回もCI実行、公式提出、PRは行わない。
