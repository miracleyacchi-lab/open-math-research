# 再現と進捗区分

同じ [依存パケット](../PaperProofFromH3-FourierWitness/REPLAY.md) を使用する。
検証済みの変更箇所だけに下記を適用し、作業中のファイルは依存に入れない。
この版は、公式チェッカーの全体検証を省略できることを意味しない。

```sh
lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

証明を書いた段階、Lean がコンパイルした段階、独立カーネルで再生した段階を区別する。
本番の `.lean` は個別に後二者まで実行し、同名のログを保存した。
`Draft/` は証明本文の保存だけであり、依存を全て確認した成果とは別扱い。
ファイルとログは `SHA256SUMS` で固定している。
