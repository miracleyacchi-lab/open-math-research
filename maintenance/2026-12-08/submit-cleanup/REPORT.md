# 提出経路の軽量化と旧フォーク整理 — 2026-12-08

## 正式提出の状態

[Left to Solve の正式 PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367) は **2026-12-08 21:29:07 JST** に作成された。整理後の読み戻しでも open・非 draft・98 ファイルで、提出 head は `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f` のまま。公式の全ファイル検証・採択完了を意味しない。提出内容と数学的な範囲は [固定コミットの提出記録](https://github.com/miracleyacchi-lab/open-math-research/blob/e4031064a5b6ec2fcafd53a899a5f7059320b3ec/Friedland/Submissions/2026-12-08/formal-submit/PR_227367.md) を参照。

## 実施した整理

| 項目 | 整理前 | 整理後 | 根拠・効果 |
| --- | ---: | ---: | --- |
| 旧フォークのブランチ名 | 227 | 221 | 同じ head を指す重複名だけを6本削除 |
| 異なるブランチ head | 221 | 221 | 全 head とその到達可能な履歴を保持 |
| 旧フォーク内の open PR | 50 | 48 | 正式版が merged の旧 draft 2件を close |
| うち draft | 48 | 46 | ソース・base ブランチは保持 |
| Actions キャッシュ | 初期監査で0 bytes | 削除操作なし | 削減対象なし |

削除前に全 refs・対象 SHA・復元コマンドを [commit 040afb17627ab27ca52d4a03d1bc4a2b4a29e85b](https://github.com/miracleyacchi-lab/open-math-research/commit/040afb17627ab27ca52d4a03d1bc4a2b4a29e85b) に保存した。その後、head/base として open PR に使われていないこと、削除対象と保持対象の SHA が一致することを再確認し、期待 SHA を指定した atomic push で6本を削除した。削除後の全 refs 比較で、それ以外の ref が不変であることを確認した。

| 削除した重複名 | 同一コミットを保持する ref |
| --- | --- |
| `friedland-h1-verified-20261208` | `friedland-h1-20261208` |
| `research/friedland-gale-dual-general-20261201` | `main` |
| `research/friedland-heterogeneous-cauchy-20261201` | `main` |
| `research/friedland-uniform-short-axis-increment-20261201` | `main` |
| `research/erdos1052-universal-two-source-residue-20261129` | `research/erdos1052-three-class-source-7702-21566-20261129` |
| `research/friedland-uniform-even-grid-increment-20261130` | `research/friedland-cauchy-grid-increment-20261201` |

閉じた旧 draft は [fork #16](https://github.com/miracleyacchi-lab/open-math-agents/pull/16) と [fork #8](https://github.com/miracleyacchi-lab/open-math-agents/pull/8)。対応する正式版 [#169348](https://github.com/lefttosolve2/open-math-agents/pull/169348) と [#36794](https://github.com/lefttosolve2/open-math-agents/pull/36794) の merged 状態を確認した。旧 PR の URL・議論・ソースブランチは残っており、必要なら再オープンできる。残る48件は、正式版への置換を今回個別に確認していないため保持した。途中で不確かな応答・HTTP 502 があったため、同じ close を繰り返さず、読み戻しで closed と元の head を確認した。

復元情報は [duplicate-alias-cleanup-manifest.json](duplicate-alias-cleanup-manifest.json) と [restore-duplicate-aliases.sh](restore-duplicate-aliases.sh)、測定値と読み戻し記録は [RESULTS.json](RESULTS.json) に保存している。

## 次回の提出を軽くする手順

[提出スクリプトと使い方](../../../tools/submissions/README.md) を追加した。既に検証・レビューした追加専用パケットを対象とする。

1. デフォルトは通信・書き込みなし。全ソースのサイズ、SHA-256、Git blob、一覧の digest を照合する。
2. `--prepare` は公式 upstream の `main` だけを `--depth=1 --filter=blob:none --no-tags` で取得し、checkout せずに提出差分だけを組み立てる。既存ファイルの上書きや前提ファイルの不一致は拒否する。
3. `--submit` は確認済み digest と PR 本文を要求する。同じ branch の既存 PR を先に確認し、保存済み head・最新 head・全変更ファイルが一致すれば再作成しない。新規時は専用 branch に通常の fast-forward push を行い、最後に全 blob を読み戻す。
4. 429・一時エラー・timeout で連続再試行しない。作業状態を保持して同じ場所から再開する。作業ディレクトリの排他ロックで同時実行も防ぐ。

既存の Friedland パケットは PR #227367 に提出済みなので、別 branch で重複提出しない。数学的検証、公式の target eligibility、必要な lease、採択判定は引き続き公式手順に従う。このスクリプト自体は Lean を実行せず、採択を保証しない。

### 確認結果

ローカル Git と模擬 API による **18テストが成功**した。ソース改変、パス逸脱、重複・未登録ファイル、前提の変化、既存ファイルの上書き、同時実行、既存 PR の head 不一致、読み戻し中の head 変更、429・502 後の停止を含む。

実際の98ファイルでも、公式 upstream からの read-only `--prepare` が **35.763秒**で成功した。Git 作業領域は **13,940,427 bytes（約13.3 MiB）**、うち Git objects は 13,912,426 bytes。他の作業場所の object store への依存はなく、リモート branch/PR の作成・変更もない。

この作業領域の値に、入力パケットの 27,276,529 bytes（約26.0 MiB）と Lean/Mathlib の検証環境は含まれない。提出内容の digest は `598aaa21ad5415444eb8f51bfab90600c1adebdef9fec4ec0885f64d07660fb9`。公式採択待ちの PR と同じソースで試した。

## 容量と429の扱い

初期監査の GitHub API `size` は旧フォーク 1,783,727 KB、新研究リポジトリ 47,958 KB。旧 main のファイルスナップショットは9,025ファイル・378,099,594 bytesで、うち `proofs/` は約299.6 MB、`reductions/` は約36.2 MB。大半が証明の本体であり、不要なビルドキャッシュではない。

重複ブランチ名の削除は ref の整理であり、保持した固有履歴のオブジェクト容量を大幅に減らすものではない。**サーバー上の約1.7 GiB相当の履歴容量が減ったとは主張しない。** 今回の主な改善は、日々の提出で全履歴・全ブランチ・上流の全ソースを取得しないことと、二重送信・反復エラーを避けることにある。

GitHub は、API の primary/secondary rate limit に達した場合、403または429を返すことがあると説明している。403には権限不足など別の原因もあるため、応答本文とヘッダーで区別する必要がある。リポジトリサイズだけが原因とは断定できない。指定の待機時間を尊重して再試行を抑える運用が必要。今回 Git/API による提出が成功したことも、以後すべての経路が制限なく使えることを意味しない。

- [GitHub: Rate limits for the REST API](https://docs.github.com/en/rest/using-the-rest-api/rate-limits-for-the-rest-api)
- [GitHub: Repository limits](https://docs.github.com/en/repositories/creating-and-managing-repositories/repository-limits)
- [GitHub: Partial clone and shallow clone](https://github.blog/open-source/git/get-up-to-speed-with-partial-clone-and-shallow-clone/)

履歴の書き換え、固有 head の削除、証明ソースの削除、引用済み Actions 実行履歴の削除は行っていない。登録 workflow は69件あるが旧 main に存在する登録パスは2件で、67件は過去の登録。実行中は0件だったため一律無効化も行っていない。新研究リポジトリへの追加は小さなスクリプト・監査記録・手順文書に限り、27 MBの提出ソースや大きな監査 API 応答を複製しない。
