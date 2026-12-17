# 検証の再現

前の固定親と同じ Lean 4.33.1 / Mathlib 環境を使う。
`Dependencies/` の2つの置換ファイルは同名モジュールなので、元の2ファイルと混用せず、
このディレクトリを探索パスの先頭に配置する。証明本文は変更していない。
両置換版をコンパイルし、前回までの同一ツールチェーンの実証人モジュールを読み込んで、
`ShortSiteMasks131`、`ShortBatch131`、`FourierPositiveDispatch131`、`FourierStationaryClose131`
を検証する。対応する Lean ソースと実行ログを同梱。モジュール依存順は import 宣言に従う。

```sh
lean -j1 -M3350 -DwarningAsError=true -o MODULE.olean MODULE.lean
leanchecker -v MODULE
```

`FourierStationary132` は同じ結論の分割された検証経路。幾何側の証人2本と、
配分側（`FourierDispatchLight132`）を別に検証して接続する。
個別の実行ログは各ソースの隣にある。公式のチェックや全依存の新規ビルドは未実施。
