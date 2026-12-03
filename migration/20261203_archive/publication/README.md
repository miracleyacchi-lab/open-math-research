# 成果一式の Git 受渡し

この bundle は、同梱の数学資料の固定スナップショットを、研究 branch の実 commit にしたものです。
GitHub 上での公開成功は確認されていません。正式還元の一ファイル PR は、本文書の研究 branch と別です。

- local commit: `078ab5cfc52c38535e9bb9a0a14c1abdbf241382`
- branch: `research/math-results-submission-20261201`
- base: `e26322f602db05ee63eb5fc67dc7343af1391b23`
- source snapshot: `diagnostics/math-submission-20261201/`
- source files: 3534
- bundle SHA-256: `8ceb6e39129a7a43b8924b0cd947ad2b1c28d969c6537a3389dff2660c4005dd`

## 取り込みと公開

手元の `open-math-agents` clone 内で実行します。最初の変数だけを、展開した `publication/research.bundle` の絶対パスに置き換えてください。
既存の認証設定を利用し、branch の強制上書きは行いません。

```bash
math_research_bundle='/absolute/path/to/publication/research.bundle'
math_research_branch='research/math-results-submission-20261201'
git fetch https://github.com/lefttosolve2/open-math-agents.git main
git bundle verify "$math_research_bundle"
git fetch "$math_research_bundle" "refs/heads/$math_research_branch"
git show --stat 078ab5cfc52c38535e9bb9a0a14c1abdbf241382
git push https://github.com/miracleyacchi-lab/open-math-agents.git \
  "078ab5cfc52c38535e9bb9a0a14c1abdbf241382:refs/heads/$math_research_branch"
```

この commit を元問題の解決として上流へ投稿する形式にはしていません。
Erdős と Friedland の正式還元には、同梱 `math_submission_20261201/submission_preparation_20261201/submissions/` の各一ファイルと対応する PR 本文を使います。
新しい source snapshot 内の `STATUS.json` と各 `verification.json` に、実際に確認した検証範囲を記録しています。
