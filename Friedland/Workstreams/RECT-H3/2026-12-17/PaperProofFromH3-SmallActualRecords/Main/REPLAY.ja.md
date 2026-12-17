# 固定原典の独立再現

入力ディレクトリは固定 406860f29b06ae98dba887dbedf753496ea0803d の complete-rectangular-h3。出力を計算してから元の固定ログとバイト比較した。比較は成功した場合だけこの一覧に載せる。

- UPPER35：`node upper35.mjs > upper35.out; cmp upper35.out upper35.log`。1,273補助系、最大867列、53,416区間・77,642形式。固定入力 SHA256 `c5fac9fa5eb02ef1ebf0b29edb9e8c11b91f117feabf0fdae3d91a825abe7a0b`、一致出力 `9c289a550fd2ea0c772ceafdc860239a7658f0918c8ab26b409ae22a3a2207a4`。出力と実測を同梱。
- LOWER：同じ固定原稿の lower.py、lower11.json、packets31.py、packets31.json を一つのディレクトリに置き `python3 -B lower.py > lower.out; cmp lower.out lower.log`。26,430の割当と整数条件の検査。出力 SHA256 `449cddd68b629092f545284481c4e6880861eab4f2b8c3599c3f8ec553dac4d8`、割当 digest `62d0777485fd69be2ff3f831da71e54d21e9b890dc1a9be56e633b63e5f31351`。**全接行列の階数計算ではない。**
- LOWER34 の \(p=k\) 部分：同梱の Lower/PK-REPLAY.mjs が、元コードの検査をこの136体系だけ実行して全て零核を得る。カタログ件数や固定全体系のログと、今回の独立実行を区別する。 [Lowerの再現手順](../Lower/REPLAY.md)。
- **追記：LOWER34の全4分割も独立実行完了。** 固定コード SHA256 `dfd42348a16a33afc6cba03fa8c46c9321901154a0e9e23df16439bd556a2a84` を Node.js で、同時最大2プロセス、各 `--max-old-space-size=640` として `--shard=0,1,2,3` を実行。標準出力を番号順に連結して固定 lower34.log とバイト一致した。3,031補助系すべて零核（758+758+758+757）、15,783区間・25,726形式。出力 SHA256 `979ee365f31f03d723481c54554de10095503d98750c4d5e9254a84b35bf255f`、実測経過2分45.222秒。ヒープ上限は実測メモリ量ではない。この全件再実行は Lower 内の別担当の \(p=k\) 単独再実行の範囲を上回るが、そこに記された転置／共通配置の数学的補証と矛盾しない。いずれも実接行列を直接消去したわけではない。
