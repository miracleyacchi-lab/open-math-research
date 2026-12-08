# 旧研究資料の移管・整理記録

**資料の移管と、選定した旧ブランチ147本の削除が完了しました。** 旧forkは221本から74本になり、選定対象の残存は0本です。

確認時刻: 2026-12-09T00:20:03.373677+09:00（UTC: 2026-12-08T15:20:03.373677+00:00）。

## 実際に確認した変更

| 項目 | 結果 |
|---|---|
| 選定ブランチの削除 | 147 / 147件 |
| 選定ブランチの残存 | 0件 |
| 旧forkのブランチ数 | 221 → 74 |
| 保護対象の参照 | 74件すべて元のSHAを維持 |
| 復元の前提参照 | 13件を固定SHAで維持（既存branch 8件・lightweight tag 5件） |
| Actions artifact | 24件 / 8,940,201 B → 20件 / 14,061 B |
| 削除済みartifact容量 | 4件、8,926,140 B |
| Gitオブジェクトの物理容量削減 | 未測定・未確認 |

[機械可読の最終受領記録](CLEANUP_RECEIPT.json)に削除済み・残存参照と正確なSHAを記録しています。削除コマンドの成功件数ではなく、完全な最終heads/tags一覧との差分で集計しました。

## 復元可能な保存と公開

147件の固定tipと前提境界より上の910コミットを[公開Release](https://github.com/miracleyacchi-lab/open-math-research/releases/tag/legacy-research-archive-20261208)に保存しました。履歴の途中で変更・削除されたファイルも保存対象です。独立したオブジェクトストアでネットワークを無効にして復元し、厳密なGit整合性検証を通過した[復元記録](https://github.com/miracleyacchi-lab/open-math-research/releases/download/legacy-research-archive-20261208/RESTORE_VERIFIED.json)があります。

bundleは27,885,473 B、SHA256 `233e4352dba1955636c92d4238afee0d86409aea48dd06e46d3f037b5bfb1c28`。Release全体は15 assets / 37,092,169 Bで、全ファイルの公開後の内容を照合済みです。共通の基準スナップショットは研究mainに一括複製せず、旧forkに保持した[13前提参照](https://github.com/miracleyacchi-lab/open-math-research/releases/download/legacy-research-archive-20261208/PREREQUISITES.json)を使います。[復元手順](https://github.com/miracleyacchi-lab/open-math-research/releases/download/legacy-research-archive-20261208/RESTORE.md)を参照してください。

[参照対応表の公開コミット](https://github.com/miracleyacchi-lab/open-math-research/commit/09972a02cabafbe6670da8bd8623ec62514e6a26)と[案内追記の最終コミット](https://github.com/miracleyacchi-lab/open-math-research/commit/5a325a5d6873dee2e12280bda2658c2facb8ea10)を記録しました。歴史資料の本文を保ち、現在のREADME・workflow説明・2つの台帳に案内を追記しています。

## 残した74ブランチの用途

| 用途 | 本数 |
|---|---:|
| open PRのhead/base依存（mainを含む） | 56 |
| その他の正式提出用途 | 8 |
| 上記56本に含まれない既知の正式提出head | 3 |
| 提出準備の出典・経緯 | 3 |
| 運用基盤 | 3 |
| checker検証用 | 1 |

これらは保存専用と判断できないため、元のSHAのまま残しています。74本とは別に、復元に必要な基準点5個を軽量タグで保持しています。移管した147本は、研究保存120本、過去の数理診断22本、過去の構成研究1本、旧未提出証明案2本、役目を終えた提出用ブランチ2本です。

## 正式提出・検証情報の保持

正式提出7件（#20540、#20987、#22061、#36794、#169273、#169348、#227367）のheadは固定SHAのまま残っています。削除前に確認した旧forkのopen PR 48件のhead/base参照、およびchecker関連参照も保護しています。最終読戻しで旧forkのopen PRを48件確認しました（一覧の完全性: 確認済み）。

[正式PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367)のhead `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f`を維持しています。最終API読戻しでも open、non-draft、未マージでした。正式PRの作成時刻は2026年12月8日21:29:07 JSTです。この整理作業で新しいLean検証や正式受理を確認したわけではありません。

4件の大きいartifactは保存ZIPの公開後照合を終えてから削除し、各HTTP 204応答と最終artifact一覧を確認しました。 [削除記録](ARTIFACT_DELETION_RECEIPT.json)と[元ZIPの対応表](ACTIONS_ARTIFACTS.json)を保存しています。ワークフロー実行・ログは今回削除していません。過去の統合専用ジョブが旧artifact IDで取得する場合は、Releaseの保存ZIPを使う必要があります。

## 容量と確認範囲

確認できた容量減少は旧Actions artifact一覧の8,926,140 Bです。branch参照の削除数、Release容量、GitHubが表示するrepository size、Git物理オブジェクトの回収量は別の指標です。Gitの物理容量や課金対象量が同額減ったとは判断していません。 最終GitHub APIの repository `size` は1,783,727でした。429の再発が解消したかどうかも、この整理の完了からは判断できません。

証拠ファイルのSHA256、公開先、最終観測値は受領記録にまとめています。完了判断は最終heads/tags一覧に基づきます。途中のGit更新で発生した `commit_refs_rules` エラーやAPI内部エラーは、成功の根拠に含めていません。

## 残存候補

残存候補は0件です。147件すべての旧branch参照の削除を確認しました。


## 現在の参照案内

[旧ブランチ名と保存済みtipの対応表](SOURCE_REDIRECTS.json)は削除完了状態に更新しました。Release添付の各メタデータは保存・検証時点の原記録なので、そこにある削除待ちの記述はこの最終報告・受領記録で補います。
