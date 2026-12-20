# CENTEREDの同一マスク接続とG29の核ベクトル検証

- CENTERED: `fixedTokenPick_pair_weight` と `fixedTokenBlocks_read` が同じ決定的な座標を参照する。`donorBandsOfFixedTokenPaint` は実際の `Plan.paint` と選択座標を合わせる仮定から既存容量判定に渡す2帯を構成する。未完: 全域の個数・dropパラメータと実際のpaint等式の供給、容量の全域検査、GridSpan。第4版・容量ゲートは変更していない。
- G29 Block01: 固定した核ベクトル2本を実行列の全2,206行で検証し、`both_ordinary_physical_kernels01` に統合した。区間被覆は巨大なBoolean探索を避けた比較木で証明した。`block01_surj_from_leading_only` に残る入力は2系の先頭1,103次正方行列の単射性だけ。対角ピボットとpacked積の接続補題は検証済みだが、実行列全体と固定PLU積の一致は未証明。Block01無条件全射および38ブロックのGridSpanは未完。

厳格Lean・独立カーネル・標準公理を確認。Lean 4.33.1、mathlib 0df444a360eaa60ab8c11dca51a86af692955474。アーカイブには追加の行区間モジュールと合成を収録。アーカイブ SHA-256: 29027743a78807009058148fde9d526fa54a42ef49c103368d1abdd2d2f45e61。
