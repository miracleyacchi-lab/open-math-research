# 8ファイルのPR作成を再開する手順

2026-12-08 16:21:49 JST の確認では、根還元の [PR #169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) はマージ済みです。残る8ファイルは [fork の commit `41b24dc49435`](https://github.com/miracleyacchi-lab/open-math-agents/tree/41b24dc4943529ca5e2c8ae64f506d6135659b61) に送信済みですが、GitHub の作成API・画面エラーのため、新しい公式PRは確認できていません。

## 現在の提出対象

- 提出先：`lefttosolve2/open-math-agents` の `main`
- head repository：`miracleyacchi-lab/open-math-agents`
- head branch：`submission/friedland-eight-candidates-20261208`
- head commit：`41b24dc4943529ca5e2c8ae64f506d6135659b61`
- 準備時の公式 main：`8c2a11f467625c7267d4ab67026ed790e646b085`
- 内容：3 reductions と5 proofs、計8ファイル。根還元は既にmainにあるため追加しません。
- 本文・タイトル：`PR_BODY.md` と `PR_TITLE.txt`。現在は未投稿の8ファイル用原稿です。

## 再開手順

1. 同じheadのPRが遅れて作成されていないか、まず確認します。

   ```sh
   gh api --method GET repos/lefttosolve2/open-math-agents/pulls \
     -f state=all -f base=main \
     -f head=miracleyacchi-lab:submission/friedland-eight-candidates-20261208
   ```

2. 既存PRがあればその番号・head・8ファイルを検証します。新しいPRを重複して作成しません。存在せずGitHubが応答できる場合は、最新mainとの対象パス・blob・祖先・checker差分を確認し、変更対象が引き続きこの8ファイルのみで保存した条件を満たすことを確かめます。その後、このフォルダで次を実行します。追加のGit pushは不要です。

   ```sh
   gh pr create --repo lefttosolve2/open-math-agents --base main \
     --head miracleyacchi-lab:submission/friedland-eight-candidates-20261208 \
     --title '[batch] Friedland: 3 reductions and 5 finite proof candidates' \
     --body-file PR_BODY.md --no-maintainer-edit
   ```

3. 作成結果を読み戻し、headが上記SHAであること、変更ファイルが正確に8本であること、各blobが `BATCH_MANIFEST.json` の `remote_eight_file_batch.files` と一致することを確認します。作成成功を確認した後、本文の準備時ステータスをPR作成済みに更新し、その後に公式batch checkerの各ファイルの結果を記録します。

CLI認証は完了済みです。上記の標準作成コマンドも今回実行しましたが、GitHubの内部GraphQLエラーで失敗しました。新しいPRの作成と公式受理を、forkへの送信成功から推定しないでください。最新の証跡は `PUBLICATION.json` にあります。

## 保存済みの旧パッチ

以下は以前の準備物を正確に再現するための履歴です。現在のmainやマージ済みPR branchにそのまま適用するためのものではありません。

| パッチ | 元の基準 commit | 内容 |
| --- | --- | --- |
| `against-main-71976a34.patch` | `71976a34d7f9b77a3047a4973f67e497d3a0f2fd` | 根還元を含む9ファイル追加 |
| `against-pr-169348-8d17c3c1.patch` | `8d17c3c15051e77a943e28d1aa026e2736fbb73d` | 既存根還元を保った8ファイル追加 |

両パッチは、それぞれの正確な旧基準を使った独立一時repositoryで `git apply --check --index` と実適用を検証済みです。全9ファイルのbyte数・SHA256・Git blobは元の提出候補と一致しました。これはパッチの再現性検査であり、Lean証明の受理結果ではありません。詳細は `RESUBMIT_VERIFICATION.json` にあります。

## 検証と残る範囲

全9候補の静的lintは合格しています。根還元は公式mainへマージされました。新8ファイルの公式受理は未取得です。b85の数値部分には成功した限定検証がありますが、最終Border定理を含む全文の検証は未完了です。新8候補がすべて受理された場合でも、七切片の `s28`・`b10`・`b28` と非七切片の4つの幾何的子命題が残ります。
