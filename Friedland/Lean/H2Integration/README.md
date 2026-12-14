# Friedland H2 の Lean 統合原稿

2026年12月14日の作業ブランチ。検証に使う版は Lean 4.33.1、Mathlib 0df444a360eaa60ab8c11dca51a86af692955474。公式の親命題を [UpBoth.lean](current/UpBoth.lean) に転記した。どちらも有限格子上で因子を固定してから任意の複素テンソルを量化する。

## 長方形

[非平衡鎖の原証明](../../Workstreams/RECT-SHARED/2026-12-12/unbalanced-chain-complete-h2-paper/PROOF.md) 第6節は、[狭い帯への帰着](../../Workstreams/RECT-SHARED/2026-12-12/shared-pole-structured-repair-narrow-strip/PROOF.md) と以前の補題を使って全範囲を扱う。原稿の依存関係をたどるには、[RectOpen](base/RectOpen.lean)、[実際の極の行列](base/ActualCauchy.lean)、[左側の補間](base/FreeSlots.lean)、[フーリエによる階数](current/FourierRepair.lean) の順に参照する。旧版での残件との同値は [TwinWidth.exact_iff](base/TwinResult.lean) にある。

## 正方形

[全域の分割](../../Workstreams/SQUARE-H2/2026-12-13/complete-coverage/PROOF.md) から [107組の証人](../../Workstreams/SQUARE-H2/2026-12-13/diagonal-stack/PROOF.md) に進む。旧版 [Fixed74](base/Fixed74.lean) は33組の個別証明を使用する。さらに [8組の個別証明](current/Additional.lean) を加えた。[残件表](finite/pending66.csv) はこの経路でカーネル証明が必要な組。外部計算で全組の階数を確認している。107組は数学上の未解決例のリストではない。[Coverage](current/Coverage.lean) の単独検査は WidthStep を仮定している。

## 検査の範囲

[旧版の測定記録](records/prior/results.json) と [独立環境での検査](records/isolated/status.txt) はそれぞれの原稿に対する過去の記録。base と current は同名の定義を含むため、別々に検査する。これらの部分証明の成功だけで両 H2 の無条件の証明や公式検査の成功は主張しない。finite のスクリプトは NumPy を用いた計算の再現に使う。
