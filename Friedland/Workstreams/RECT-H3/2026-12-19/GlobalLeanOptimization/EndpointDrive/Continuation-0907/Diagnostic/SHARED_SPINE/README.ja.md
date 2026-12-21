# 通常 elaborator と分けた補助検証

`Case3aThinReplay.lean` は既合格の定理の式を読み、標準 `Complex.isAlgClosed` を適用した宣言を、同じLeanカーネルのチェック付きで組み立てる。拡張テーブルの初期化を省き、通常のソース elaborator とは異なるため、通常の strict 合格や公式残存範囲からの除外として扱わない。`leanchecker -v` の成功は対応するログに exit=0 があるもののみ確認済み。

局所宣言付き .olean の SHA-256 は 404ca806674bc633916c16264ee1665c4ac4f5b4fbcffea535a0b07a8e3e70a5。局所カーネル組立 12.167秒、独立カーネル 3.586秒、許容3公理。公式 root 段は共有ロックの120秒上限で Lean 起動前に停止、定理の失敗とは扱わない。

通常 Lean のヘッダーだけ（`import Case3aLocalAbstract0848`、`import Mathlib.Analysis.Complex.Polynomial.Basic`）でも失敗：共有ロック待機113秒、MemAvailable 8,951,648 KiB、処理6.174秒、RSS 3,566,044 KiB、exit 134（interpreter memory_exception）。定理本体がなくても再現し、明示 instance や公理監査変更では解消しない。
