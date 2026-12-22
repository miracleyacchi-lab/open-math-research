# P38 Early / Third 再開

基準 `73fd08813259ff2efbe21728df98a95482908e81`。現行公式根はP37。下の作業は旧依存の復旧であり、新規GridSpan・公式除外ではない。第4版・論文原稿・既合格証拠は未変更。

## 元の旧キャッシュの正確な回収

| 元の保存名 | SHA-256 | 未変更オブジェクト | 根拠 |
|---|---|---:|---|
| third-legacy223-closed-pinned.tar.zst | 4e0cc97d1609b80a544d333461c70cf17f5e21883828bd1f819c343f43b85580 | 37 | 旧1932 Third/RESULT-387.ja.md、アーカイブの LEGACY-223-CACHE-SHA256 全件一致、旧正式合成ログ |
| third-wing4-pinned.tar.zst | dfd29924e6962bd88a40506c5e0494eb13d1e583b2266a8db3276c19b3165f7a | 65 | 旧1925 Third/WING4-CACHE-SHA256 と同一な内部台帳を全件照合 |

旧223とWing4を当時の保存済みバイナリ＋元証跡で回収した。両アーカイブは依然保存された元のファイルを使用し、新規証明・再検証の件数には含めない。A10 B0/B1は、元ファイル発見前に必要最小限の元ソース再構築を実施しStrict/独立判定・公理監査に合格し、後から旧原オブジェクトとSHA-256が一致した。残る旧223の一括再構築を中止した。

同名比較は ORIGINAL-OVERLAPS.tsv。唯一バイナリが異なる PencilWideGlobal はWing4の保存ソースと現行0412の正規ソースが同一だが、公式根の既存選択 0412 OfficialLegacyScopes/ad2ecb4e… を維持する。PencilWideBudget/PencilWideGate はWing4と現行0412のオブジェクトが同一。旧アーカイブの選択で公式根の既存オブジェクトを上書きしない。

## 再開

- 元Gitソースは tree `3753132904af88cf5bf045fdf1e0c02e34af32e9` の SOURCE-GIT-PINS.tsv。fetch.sh で元Git blob一致を確認。候補名が複数の場合は発行されたアーカイブ台帳を優先。元アーカイブ以外のローカル文書は再梱包しない。
- FRONTIER-post-archives.tsv は局所ソースDAGの元葉先行順で、公式根の全ヘッダ閉包・受理票ではない。元バイナリ選択に必要な SHA とヘッダは別管理。特に既に旧元のバイナリが戻った ThirdHistoricalNegative387RestoredClosed は消費先の受理と区別する。
- 旧387の復元済み元オブジェクトには ThirdHistoricalNegative387Next と ThirdAllocationPacketDispatchNext の未消費の経路が必要。後者の手前 ThirdGridReceiptBridgeNext は正規 EarlyCanonicalPurePhysical101、正規Glue、算術橋を要する。前者は残存元配分の suffix (ThirdFiniteAllocationGridResidualNext) を要する。最新合格の独立キューを使い、この必要依存だけを進める。
- EarlyThirdGridFromQuotas100 と EarlyThirdGroupBalance100 は EarlyPureNumericGrid102 以下の正規局所物理配置を共有。既合格 EarlyTwoClassRound103/EarlyExactProportionalRound103 を0412から元SHAで再使用。
- 検証は run.sh の一本ずつの共有ガード、固定 Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474、-j1 -M3350 warningAsError、Strict22/K17、4450000KiB床、三公理のみ。検証済みの各成果は .accepted で再利用。部分待ち・期限切れ・実行前失敗を数学的失敗扱いしない。
