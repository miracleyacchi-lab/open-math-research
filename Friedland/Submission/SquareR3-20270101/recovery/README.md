# 正方H2の復旧・照合（2027-01-01 JST）

## 判定の範囲

- 2026-12-15 の R3 配布物は根と子2件まで。両アンカー族は未解決だった。
- [12月17日の統合](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49939793405) では61組と SquareAssembly を検査後、最終宣言名が衝突した。[修復](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/50019535235) は OMA.solution を ResearchVerification.Friedland.SquareH2.Review.solution に変更。元の目標 OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1.H2 に対して guard と kernel が成功した。この実行は研究用で公式提出を含まない。
- [今回の再検証](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53120562363) は15,031件の検証済みオブジェクトを再利用し、最終1件を再コンパイル。Lean 4.33.1、formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53。許容公理は propext、Classical.choice、Quot.sound。report.json は過去のハッシュ照合で、全モジュールの新規ビルドではない。
- [PR 296080](https://github.com/lefttosolve2/open-math-agents/pull/296080) の基準は a63119c9e46eddf580c07b6f35163686cb5f4582。有限116組中81組を既存の提出でカバー、Square61 の内訳は26組と残る35組。left.json はR3以降のパスと残りの対応。20単独目標と15組の一括目標。Restore35.lean は親の定義本体を取り出し、各組の verified_* から compact_seed、smaller_seed、Square61.at_width を経て導く。

## 公式形式での試行

[公式ツール](https://github.com/lefttosolve2/open-math-agents/blob/625f40beb5d1e1f3ac06961835f9d9b20c05d59a/tools/lint.py#L1115-L1138) の tools/check.sh を21件で実行。direct.py は各目標の依存を連結した試験入力を生成し、検査後に削除する。direct-checks.json に各入力のハッシュ、サイズ、判定を記録。全件が 1,850 KiB を超え lint で rejected。34,261,049～133,909,090 bytes。連結後の名前解決や型検査は未実施。特例上限4,096 KiBも超える。sizes.json は全件共通134モジュール（32,769,419 bytes）を引いた試算で、固有部分だけでも20件が通常上限超過。これは単純連結方式の制約で、別の証明の最小サイズを意味しない。公式提出の追加は0件。

## 35組の再検証

[修正版の実行](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/53121184850) で21定理すべての Lean、leanchecker、公理確認が成功した。Restore35.log で checked0～20 を確認できる。研究用の SquareAssembly を import した検証で、公式提出環境にはこのモジュールがない。
