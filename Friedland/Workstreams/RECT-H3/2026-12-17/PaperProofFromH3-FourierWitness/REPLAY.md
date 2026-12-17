# 検証の再現

Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`)、
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` を使用。
前回の固定コミットでの [依存元](../PaperProofFromH3-FourierLean/README.md) と
Mathlib を含む依存 .olean を解決できる状態で、各ファイルを依存順に再検証する。
同じ作業ディレクトリ内に出力された .olean を Lean の探索経路に加える。

```sh
lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

- `ORDER.tsv` は今回の新ファイルだけの依存順。第二列は今回の依存、第三列は前回のパケットの直接依存、第四列はそのほかの直接依存。
- 各ファイルと検証ログは `SHA256SUMS` で固定した。公式提出用コードとの同一性や公式環境でのリソース上限は別の確認事項。
- 性能の比較は [Bench/REPLAY.md](Bench/REPLAY.md)。コンパイルとカーネル再生の時間は合算し、プロセス間の待ち時間を含めない。
