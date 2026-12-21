# チェックポイントからの再開

固定SHAの `CHECKPOINTS.tsv` とこのディレクトリの `restore_checkpoints.py`,
`verify_batch.py`, `seal_batch.py` を同時に取得する。次の例は原本のダウンロードと
完全性確認のみで、Lean再実行ではない。

```bash
python3 Operations/restore_checkpoints.py CHECKPOINTS.tsv restored --only 'D2/'
```

各行の不変コミットから全片を復元し、アーカイブ全体SHA・内部マニフェスト・四つの受理票の
照合に通ったものだけを保存する。既存ファイルを上書きしない。受理済みの証明は
前回の環境を複製するための部品であり、入力を変更して再利用しない。
単一アーカイブのB10（実hDonor）と3分割のB11（記号P0–P4）を、固定GitHub URLから
別ディレクトリに再取得し、どちらも内部ファイルまで照合した。

実行再開では、先に0203アーカイブと固定0134のPendingソースを別の作業ツリーへ復元。
`D2/Replay/prepare-symbolic-0330.py` のような分割生成は未受理専用ツリーで行い、
その後に受理済み片のソース・オブジェクトをハッシュ照合で置く。ログは別保存。
全ての物理前提を揃えるまでは末端Gridも公式P38も受理扱いしない。

固定工具：
- `Operations/TOOLCHAIN.ja.md` のLean版・配布SHAとMathlibのイミュータブルなrevision。
- 研究プロジェクトの `D2/Replay/ProjectPins/` はMathlib自身のロックファイルと区別する。
- Mathlibキャッシュの受理済みデータを取得し、必要な追加importのみ回収する。
  読み取り専用ホームを使用せず、書込可能な作業領域の `MATHLIB_CACHE_DIR` を設定する。
- 旧Kオーバーレイのモジュール選択は、全体を盲目的に結合せず
  `Official/Recovery/` の調査記録から順序と一致を確認する。
