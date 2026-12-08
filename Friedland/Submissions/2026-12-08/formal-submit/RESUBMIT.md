# Friedland H1 submission continuation

- 確認日時: 2026-12-08 21:33 JST
- 候補: 98ファイル（還元25、証明73）。全件static lint合格。
- 局所検査: Leanで仮定なしのH1を検査済み。最終定理の公理監査も合格。
- 公開反映: 今回の全候補の公開反映をreadbackで確認済み。
- 最後に確認したfork commit: `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f`。
- 提出PR: [227367](https://github.com/lefttosolve2/open-math-agents/pull/227367)
- 公式受理: H1の受理は未確認。非seven H2の4子命題は未証明。
- 現在のsource-set SHA-256: `598aaa21ad5415444eb8f51bfab90600c1adebdef9fec4ec0885f64d07660fb9`。

## 再現

今回の全候補の一覧・hashはBATCH_MANIFEST.json、依存関係はFORMALIZATION_INVENTORY.jsonにある。
RESUBMIT_VERIFICATION.jsonには最後の公開commitから準備済み版を再現する完全なpatchを保存している。
patchのSHA-256と、別indexへの適用で得たGit treeが準備済みtreeに一致することを検査済み。
公開反映が未完でも、既存の公開commitとこのpatchから準備済みソースを復元できる。
認証情報は含まれない。files/の旧9源と従来の2本のpatchは歴史資料として変更していない。

## 提出

復元後に全source hashを確認し、同じheadのPRが既に存在しないか調べる。
PR_BODY.mdとPR_TITLE.txtを用いてLeft to Solveの公式GitHub repositoryへ一つのbatch PRを提出する。
PRのheadと全候補pathをreadbackし、公式検査結果を別に記録する。
