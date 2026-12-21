# HIGHER sqrt/no-discount: 実記録の構成、11:04–11:15

新規の二モジュールを Lean 4.33.1、`-j1 -M3350 -DwarningAsError=true`、
既存の shared flock と MemAvailable 4,450,000 KiB 下限で検証。
独立検証は別プロセスの stock `leanchecker -v`。従来の合格済みモジュールは再実行しない。

| 構成 | 検証ログ | 厳格・ピーク | 独立・ピーク |
|---|---|---|---|
| `HigherPrivateCoreFixedProjection1104` | R4 | 2.682s / 2,237,764 KiB | 2.802s / 1,918,380 KiB |
| `HigherRetainedSharedVectors1104` | R3 | 2.641s / 2,429,744 KiB | 3.087s / 2,100,780 KiB |

公理は `propext`, `Classical.choice`, `Quot.sound` のみ。
源ファイルと実際に検証した .olean の SHA-256：

```
3f47834e7b3c6a286cbe35fcdea5e5a1095e74caa771c68ef758f8a1bae05c92  HigherPrivateCoreFixedProjection1104.lean
ebff05ca5a999e799e6dd756a86660440041921be880b357b44edab08307aafd  HigherPrivateCoreFixedProjection1104.olean
2d3240c1fd00f68231b01ee5b654cf270523f2f9139ccf587ebe37afeaa9c0e2  HigherRetainedSharedVectors1104.lean
e29090a18bd131e5f81cad59af3cdc0cee862db489cecec3bfd6780aaabdda8c  HigherRetainedSharedVectors1104.olean
```

`HigherPrivateCoreFixedProjection1104` は HIGHER §3 の同じ残差射影 (P₀) の下、
指定された私有 B-plane を像とする真正な単射を作る。最初の二つのブロックの
同じ ker((P₀)) への値（単なる像でない）を全同型に延長する定理も含む。
`HigherRetainedSharedVectors1104` は各共有セルに同じ一つの値を与え、
二つの指定接平面の交わりに置き、各標点の全共有値を同時に一次独立にする。

次は同じ標点で私有セルを補って全接平面の基底を作り、保持セルから
既存 Schubert normal frame への固定 pivot 読戻しを構成する。
真正な全保持記録の支配性、元の最大 normal 点への移送、
静的 Schubert の数値仮定、無条件 GridSpan、公式根への統合は未達。
動く (Z) を必要としないのはこの proper-support の静的分枝だけ。

添付の `replay.sh` は、既存の依存配置を持つ同じ親作業領域で
`bash h3-higher-1104/replay.sh MODULE TAG` として再実行できる。
失敗した import／型の elaboration のログも別名で残す。
