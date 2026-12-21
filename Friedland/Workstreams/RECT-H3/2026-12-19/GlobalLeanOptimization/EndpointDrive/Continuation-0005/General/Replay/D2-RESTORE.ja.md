# P32 第二欠損の復元

基準 6a1abb4539597e6722aa43502bab820c479b5ff5。
親の実消費は RectangularH3.Backwards107.official_after_mixed_d2_literal_2342。
P30 の p30_second_exact_five_2342 と5件の Scope/Cap を再検証せず、P31/P32 の
当実ゲートを消費。P32 の (4,11,25),(4,25,66),(4,27,72),(6,11,43) は候補で
あるだけでなく、同一 Scope・Cap として個別に照合する。検証状態は個別受理記録参照。

## 旧証拠を再生成／復元する根拠

原収録コミット c6cab75e84e4975c24e842bc53fe0d92b6df7419。
* (4,11,25): Friedland/LeanArchive/2026-12-16/Wave10/FirstPressure/Parts/first-pressure.tar.gz.part000。
  展開前 SHA256 ce05824afb4bf0184d660f199b6e7b931c0992e6247448978d7dfc41cd9cb43a。
  旧 GF5 数値層をそのまま用い、再計算探索はせず、現在未保存の依存だけ復元。
* (6,11,43): Continuation-2342/General/Replay/D2-61143/ で元 GF(2) Data を再生成済み。
  同ファイルの SHA256 329345aac97fd1b46993186c9198e875955ddbf4262829e15a8f04919599044d。
  元の QuotientLift / PackedQuotient / FactoredMix / ReducedSound を供給。
* (4,25,66) と (4,27,72): 前回復元した Wave11 の固定ソースは保存維持。
  旧 42566 の Math0 のみで厳格 50.587 秒。旧 42772 の26製品シャードは厳格小計320.339秒、
  P6 一つでも23.633秒。この他に原係数照合、独立検証、実消費がある。
  したがって旧バッチをそのまま全実行しない。必要なときは split-archived-proof-module.py
  で元宣言タイプ・本体をバイトのまま分け、旧モジュール名の import 集約を作る。
  この分割候補は未検証で、残りの公式除外には算入しない。

## 実行

現在の受理証跡を凍結し、P32 の verified path の順序と INPUT-PINS.sha256 を使用。
チャンクごと Strict は -j1 -M3350 warningAsError、22秒、独立 leanchecker -v 17秒。
共用 flock と 4,450,000 KiB の開始条件を維持。ソース・原証拠・新ログを区別。

(4,11,25) の旧 GF(5) exact source closure を現在の両相で復元。
RectangularH3.Packed5.Odd5_4_11_25.grid :
  GridSpan 4 11 25 (expected 4 11 25) （expected=29）。
厳格 13.415 s / 2,650,316 KiB、独立 2.507 s / 2,159,264 KiB、標準3公理。
この復元バッチは待機97.102秒・保持186.708秒（別々、重複計上なし）。

GF5 復元の不変アーカイブ: Archives/GF5Restore411250005.tar.gz、
SHA256 457986a2402ae3e93709c585d896f19ce06169eba21e5ba34ea0108ff60ea81d、
4,065,893 バイト。厳格・独立で受理済の21モジュールと原ソース、オブジェクト、ログ、
メンバーSHAと順序を収録。重複を防ぐため General の Verified へ再コピーしない。
