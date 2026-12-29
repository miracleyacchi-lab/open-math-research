Erdős #1052　2026-12-30
一般の有限性は未証明です。研究ノートの「結果と残る問い」「検証資料の使い方」を参照してください。
このフォルダで次のコマンドを実行します。

sha256sum -c SHA256SUMS
python3 verify.py
python3 verify.py --rerun

Python 3.12、64 ビット Linux、g++、GMP C++ 開発ファイルを使用しました。ネットワーク接続は不要です。
count2.cpp と rcheck.cpp は定理 A、threefree.py と threefree_alt.py は定理 B、split21.py は補論 1 に対応します。
定理 C と補論 2 は紙上証明です。verify.py に含む鎖の計算は既知の 5 解での検算です。
inputs.txt は過去の研究資料の照合用です。再実行に元のアーカイブは不要です。
