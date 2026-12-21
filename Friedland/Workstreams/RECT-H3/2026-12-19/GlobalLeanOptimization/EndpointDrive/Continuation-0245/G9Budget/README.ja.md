# G9 当該チェックポイント（02:45継続）
このディレクトリは**原ラベル上の費用**担当の成果で、G2の原実配置担当
`../G9Physical/` と区別する。基準コミットは 1a117c2175bf24c9810007e0c5c6b8d45762aa87。
合格済みの全枝・幾何について独立再検証をするディレクトリではない。

- `acceptance.tsv`: この期に Strict と独立カーネルの双方で受理された
  バイト列だけの計測表（ソース SHA-256、壁時間、子プロセス RSS）。
- `*.accepted`: ソース・オブジェクト・厳格・独立・各ガードの固定ハッシュ。
- `DRAFT-SOURCES.txt`: 非合格という意味ではなく、当期に完全な二重の合格
  receipt がないもの。未実施・時間切れ・型エラーは個別ログで区別する。
- `STATUS.ja.md`: 具体的に供給した最終引数と残余（公式除外はなし）。
- `verify-sequence.sh`: 既存 Lean 4.33.1、strict `-j1 -M3350 -DwarningAsError=true`
  22秒、独立 `leanchecker -v` 17秒、共有 `flock` と MemAvailable
  4,450,000 KiB。Lock の待機時間だけ `G9_WAIT_SECONDS` で設定可。再開は
  source/object/log がハッシュ一致する `*.accepted` を再走しない。

実行する場合、先行 `*-PINS` で固定した環境と成果物を準備してから、
共通作業ディレクトリを第一引数、未合格モジュールの基底名のみを後続引数として渡す。
`ThirdG9ActualSpecialBridgeProjector0245` は別レーンの
`ThirdG9JoinedOccupiedProjector0245` の exact accepted source/object log を消費
する設計なので、その receipt と import 位置が未復元なら実行しない。
