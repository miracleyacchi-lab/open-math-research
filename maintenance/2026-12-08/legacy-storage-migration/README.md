# 旧研究保存領域の移管（2026-12-08）

旧 `miracleyacchi-lab/open-math-agents` から、保存用途の147ブランチの研究履歴を、新 `miracleyacchi-lab/open-math-research` の [Release](https://github.com/miracleyacchi-lab/open-math-research/releases/tag/legacy-research-archive-20261208) に移管する記録です。**147本すべての移管と旧ブランチ参照の削除が完了しました。** 旧forkは221本から74本になり、必要な74本は元のSHAを維持しています。独立した復元検証とアップロード後の全バイト読み戻し照合も完了しています。[最終報告](REPORT.md)と[削除・保持の最終記録](CLEANUP_RECEIPT.json)を参照してください。旧Actions成果物4件も移管後に削除し、一覧上の保存容量は8,940,201 bytesから14,061 bytesになりました。Git本体の物理容量削減量は未確認です。

## 保存範囲と形式

| 項目 | 内容 |
|---|---:|
| 保存対象の旧ブランチ | 147 |
| 明示した共通基準点より上のコミット | 910 |
| アーカイブ内の Git objects | 5,876 |
| アーカイブ対象 objects の非圧縮 bytes | 104,701,818 |
| `research.bundle` の bytes | 27,885,473 |
| 共通基準点 | 13 |
| 保存する元 Actions ZIP | 4件 / 8,926,140 bytes |

現在の提出・未完了PR・検証基盤・提出準備に必要な74ブランチは、元のSHAのまま保持しました。147本は、研究保存120本、過去の数理診断22本、過去の構成研究1本、旧未提出証明案2本、役目を終えた提出用ブランチ2本で構成されます。詳細な事前分類は Release の `ROLE_CANDIDATE_SELECTION.json` にあります。

本アーカイブは、13の明示した基準点から各対象 tip までの**すべての親経路**をたどり、途中で変更・削除された版も保存しています。基準点の snapshot と、それ以前の共通上流履歴はアーカイブ外です。[PREREQUISITES.json](PREREQUISITES.json) の正確な13コミットが復元に必要です。8件は保持する旧ブランチの当時の tip、残る5件には旧側に専用の軽量タグを確保し、最終照合で正確なSHAを確認しました。これは共通の上流資料を新 `main` に重複して入れないための境界です。

既に新リポジトリに移されていた Lean 原本などは再利用します。研究 bundle と元ZIPは Release 添付で保存し、通常の Git clone の取得対象に追加していません。新 `main` には対応表、照合記録、復元コードを加えました。

## 旧リンクから原本を探す

[SOURCE_REDIRECTS.json](SOURCE_REDIRECTS.json) の `branches` で元のブランチ名を検索すると、正確な tip SHA と分類が分かります。保存済みの原本・報告書内の古いURLを一括改変せず、この対応表を現在の README・研究手順・台帳から案内しています。復元後は、その SHA と元のパスで原本を取得できます。

```sh
git --git-dir=restored-legacy/restore.git show '<exact-commit>:<original-path>'
```

過去コミットへの参照も、基準点より上であれば同じ復元履歴内で解決できます。元のファイル名・ファイルモード・blob・コミットIDを保持しています。

## 検証結果

[manifest.json](manifest.json) は147 tip、全 tree/path/mode/blob の digest、910コミットの digest、必要な object 集合を記録します。[RESTORE_VERIFIED.json](RESTORE_VERIFIED.json) は次の検証の成功記録です。

1. bundle の pack を空の object store で読み、thin pack ではなく自己完結した archive object 集合であることを確認。
2. 別の空の Git repository に13基準点の完全な snapshot だけを入れ、bundle から147参照を復元。
3. ネットワークも object alternates も使わず、元と同じコミット・tree・path・mode・blob inventory になることを確認。
4. `git fsck --full --strict` を実行し、中間版を含む object 内容の整合性を確認。
5. Release 添付を実際にダウンロードし、保存前の bytes と SHA-256 に一致することを確認。

復元コードは [tools/legacy_archive](../../../tools/legacy_archive/README.md) にあります。削除済み中間版、merge の両親、binary、symlink、実行モード、不足 blob、隠れた shallow parent、改変された manifest 等を扱う9個の fixture test が通過した同一コードを使用しています。

これは研究内容を保存・復元できるという検証です。数学的な証明の受理や公式 checker 合格を意味しません。正式な [Friedland PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367) の head `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f` は保持対象で、再提出は行いません。

## 復元方法

Release の `research.bundle`, `manifest.json`, `manifest.sha256`, `archive_history.py`, `PREREQUISITES.json`, `RESTORE.md` を同じディレクトリに取得します。`PREREQUISITES.json` の各 `commit` を exact SHA で旧リポジトリから取得し、取得後の SHA を照合してください。通常の作業用 clone を変更せず、新しい bare repository に `--depth=1 --no-tags` で基準 snapshot だけを取得できます。

```sh
git init --bare legacy-prerequisites.git
git --git-dir=legacy-prerequisites.git remote add source https://github.com/miracleyacchi-lab/open-math-agents.git
# Repeat for each exact SHA in PREREQUISITES.json:
git --git-dir=legacy-prerequisites.git fetch --no-tags --depth=1 source '<SHA>:refs/prerequisites/<SHA>'
python3 archive_history.py verify --manifest manifest.json --base legacy-prerequisites.git --work-dir restored-legacy
```

完全復元の検査には大きい共通上流 snapshot が必要です。今回の13 snapshot の重複を除いた object は非圧縮3,644,256,040 bytesで、通常提出時の取得量を示す値ではありません。基準点より前の親履歴は復元範囲外です。復元ツールは取得・push・checkout・保存コードの実行を行いません。

## Actions 成果物

[ACTIONS_ARTIFACTS.json](ACTIONS_ARTIFACTS.json) に元 artifact ID、run ID、head SHA、元ZIPの bytes・SHA-256、新しい添付名を記録しています。対象4件にはそれぞれ `.olean` が1個入っています。二つの `quarter-4` は内容が異なるため別々に保存します。

74保持 tip と2生成元の103 workflow blobs、および直接呼び出される350 script blobsを調べ、別 run から対象4件を必要とする処理は見つかりませんでした。元 workflow は同一 run で生成した quarter artifact を同一 run の integrate job が使う構成です。旧 artifact 削除後に過去の integrate job だけを再実行すると、元の直接取得はできません。元 compiled bytes は Release のZIPから復元できます。workflow全体の実行では quarter の生成も行われますが、この保存検査は再コンパイル成功を保証しません。

小さい20 artifacts（14,061 bytes）、うち12件の verdict は一覧のメタデータに変化がないことを確認しました。run logsとPRも保持しています。旧 Actions の保存容量減少と Git repository の物理容量減少は別です。ブランチ削除後も GitHub が object を保持する場合があるため、Git の削減 bytes は別途確認できた場合だけ報告します。

Release添付のメタデータは保存・検証時点の原記録です。削除待ちを示す記述は、このディレクトリの最終報告・対応表・受領記録で補っています。
