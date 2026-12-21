# G29 bank 670: 実行列依存の復元
固定公開資料のチェック範囲では Small67 の受理済み .olean は見つからず、元の八依存ソースの SHA-256 は全て SOURCE-PINS.tsv と一致した。元 ProjectedLift 等は既存 .olean を使い、再実行なし。元の G29 時間窓ワーカーと別の依存復元で、共有lean.lock・4,450,000KiB床・Lean4.33.1/-j1/-M3350/warningAsError・独立kernelを維持した。
G29Small67Literal、G29Small67Address は Strict/K 受理。元の G29Small67Allowed は checked_allowed の2208件一括判定を含み、Strict 4.924s、3,436,256 KiB、exit134（interpreter OOM）、独立未実施。元ソース・ログを保存し、同一の元proofは再走しない。
先行Small01の受理済み戦略に従うAllowed overlayは、sideMask・classifyAllowed・Decidable実装を完全同一のBaseへ分離し、11×192＋96件に分割、元checked_allowedの命題と全公開名を保ち、下流定理証明本文も元と逐語同一。元ソースは無変更。今回の確認はBaseと最初の範囲だけに限る。
数値逆行列生成およびAX=I試験は未実施。Tail0に到達した後も、その同じ exactScaled とテープ行を結ぶ一範囲のチェック、packed equality/桁上界、mod1009の選択成分を一本に接続する必要がある。古い時間窓キューを変更していない。

受理の実測: Literal Strict 7.119s / 3,048,396 KiB、K 2.991s / 2,644,652 KiB。Address Strict 3.562s / 3,074,120 KiB、K 3.072s / 2,645,368 KiB。AllowedBase Strict 2.682s / 3,053,436 KiB、K 3.205s / 2,644,956 KiB。AllowedRange00（元行0–191）Strict 2.610s / 3,064,612 KiB、K 3.628s / 2,655,108 KiB。分割の残り11範囲・Allowed合成・Arms/FullLift/Bank/Peel0/Tail0、実行読戻しは未実施。基底・最初の範囲のみのbounded trancheは完了し、追加ワーカーは動かしていない。

## 続行: 追加受理
Allowed の残り11範囲と同名合成が Strict/K を通過。checked_allowed は propext/Quot.sound のみ、pointRows_allowed/pointRows_support は標準3公理。元の Arms、FullLift、Bank、Peel0 の Strict/K を確認した。元 Tail0 は通常の型・lint エラー（メモリではない）。保存済み PENDING-PHYSICAL-SHA256 と一致する修正版 c283abf8… を隔離採用。Tail0そのものが Strict 3.354s / 3,142,640 KiB、K 3.193s / 2,724,180 KiB。fixed実行列の定義と成分は旧ソースから変更なし。
行0の packedActual と元 A0 の固定wordを照合する bank0_phys_packed_row0_1353 は Strict 2.412s / 3,148,984 KiB、K 3.135s / 2,725,096 KiB。これは元行列の一行の物理読戻しであり、全807行の等式ではない。

## 実 AX=I の最小試験（1行×8列のみ）
exactScaled_times_tile_row01353 (t : Fin 8) :
  (exactScaled * tileRight1353) 0 t = if t = 0 then 1 else 0
を実行列上で Strict 2.443s / 3,145,340 KiB、独立 3.039s / 2,724,780 KiB、標準3公理により受理。列0–7の候補生成0.823s（pin cc480f8f…、逆の候補はmod1009の固定行列から決定的に再生成）。元行0の読戻しは上記別測定 2.412s+3.135s。入力値は10-bit、商は22-bit範囲で観測最大4,604。Leanは候補の外部正当性を仮定せず、同じ実行列行0の accepted packedActual 等号、actual_mass と各列の整数疎和等式を使ってmod1009の値を得る。β=2^24の807桁全行packをLeanで検証した測定ではなく、1×8の疎読戻し試験のみ。全逆・行列式・G29公式除外は未証明。実行中ワーカーは残していない。
