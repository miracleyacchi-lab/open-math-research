# 高欠損公式合成：BのLeanモジュール小試験

固定Lean 4.33.1、-j1/-M3350、warningAsError、同一guard・独立leanchecker。
同じ公開命題 True を、同じModuleLeaf内の非公開import
Mathlib.LinearAlgebra.Matrix.Determinant.Basicに依存する証明から読む比較。
これはH3や既受理の証人の再検証ではない。

| 消費側 | strict秒／ピークKiB | 独立秒／ピークKiB | 結果 |
|---|---:|---:|---|
| module（公開型 True） | 0.246 / 313,564 | 2.453 / 1,804,580 | 受理 |
| legacy（同じ公開型 True） | 1.461 / 2,084,192 | 2.345 / 1,804,808 | 受理 |

この範囲で本当に軽くなったのは通常Leanのmodule消費側。
独立checkerのピークはほぼ同じであり、私的証明依存が審査不要になったわけではない。
ModuleLeafは独立でも受理、許容3公理のみ。両実験の同じ公開命題とソースはsrc/にある。
別の対照実験 ModuleOverLegacy1312 は通常Leanが
cannot import non-module LegacyLeaf1312 from module と拒否し、独立未実施。
受理済みの現公式根・高欠損供給の旧ファイルをそのまま薄いmoduleでは包めない。
移行する場合は現消費経路のlegacy境界も正しくmodule化し、通常／独立の両方を測る必要がある。
合成の同一2-importヘッダは再実行せず。H3に対する実削減・新規公式除外はなし。

Pinned source-DAG census (MODULE-MODE-CENSUS.json): union 5,749,
legacy 1,031, module 4,718, originals of both consumers legacy.
This is a source-header census, not an object traversal or a peak
memory prediction. It rules out treating the whole current dependency
chain as already module-mode. No mass conversion or same-header retry.
