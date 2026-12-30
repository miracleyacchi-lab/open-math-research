# 長方形H3・第24版　2026年12月30日 20時39分の保存分

[進捗と正確な範囲](H3_U2_2039.ja.md) ・ [Claudeの担当](Claude_H3_U2_2039.txt) ・ [dotの担当](Dot_H3_U2_2039.txt)

U2、FA、FBは未完。公式側で独立再検査まで済んだ起点は official1275。公式側の統合・再検査をdot、第一辺5の新しい構成と有限検査をClaudeが担当する。各自がこの保存版から別の作業ブランチを作り、保存版は変更しない。

## 取得と復元

GitとPython 3.9以上を使う。既存のチェックアウトがある場合は対象ディレクトリ内で最後の2行を実行する。

~~~bash
git clone --depth=1 --filter=blob:none --sparse --branch research/h3-recovery-20261230 https://github.com/miracleyacchi-lab/open-math-research.git h3-2039
cd h3-2039
git sparse-checkout set friedland/h3/recovery-20261230/U2-2039
cd friedland/h3/recovery-20261230/U2-2039
python3 restore.py
python3 -m zipfile -e H3_V24_U2_2039.zip unpacked
~~~

restore.py は58分割の全片、復元ZIP、内部1,444ファイルをSHA-256で照合する。展開先は新しいディレクトリを使用する。Lean 4.33.1 と固定のMathlib・既存基底が別途必要。unpacked/parents 内を遡り、過去版の検査先を用意してから replay.sh を使う。空の環境での依存込み再構築は未確認。

## 直接読めるファイル

- BridgeAA1318.lean、HeightAA1316.lean、BoxAA1315.lean は検査済み。BoxAA1315 の同値には ready1315 が必要。
- JoinV1306.lean、AllAA1324.lean、PivotAA*.lean は作業中。全ソースは展開先の src と work/run に分かれる。order.txt は検査済み分の順序。
- 追記として TriAAP3Pay.failed.log に初稿の失敗を収録。305組という集計はLeanで否定された。エラー時の sorryAx を含むログを検証証拠に使わない。
