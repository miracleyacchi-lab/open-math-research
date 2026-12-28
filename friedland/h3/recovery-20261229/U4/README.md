# Friedland 長方形H3　U4の復元用データ

2026年12月29日版。U4に関する旧版から Mixed493 までのZIPと引継ぎ文書、親の Range117 を収録した。元のバイト列とSHA-256を維持し、複数のZIPにある共通の圧縮データをまとめた。U4の全域を証明済みとするものではない。

このフォルダで Python 3.9 以降を使って実行する。外部ライブラリは不要。chunks の各ファイルを単純に連結せず、index.json と restore.py を一緒に使う。

```sh
python3 restore.py --list
python3 restore.py --check
python3 restore.py H3_U4_Kernel61.zip H3_Range117_Lean.zip
python3 restore.py H3_U4_Resume493.txt H3_U4_Mixed493.zip H3_U4_Join438.zip H3_U4_Parents418.zip
```

全件を復元するには次を実行する。既存ファイルは上書きせず照合する。復元先は restored フォルダ。各分割ファイルと復元結果の SHA-256 を検証する。

```sh
python3 restore.py
(cd restored && sha256sum -c ../SHA256SUMS)
```

Kernel61 の再検査は復元した ZIP の README.ja.txt と RESTORE.ja.txt に従う。verify/ に主要なソースと検査ログの閲覧用コピーを置いた。検証済みの52本と、実行中にカーネルで検査した接続定理を区別する。後者の一括 .olean の生成は未完了。Mixed493 は別途の進捗で、導入手順は H3_U4_Resume493.txt にある。
