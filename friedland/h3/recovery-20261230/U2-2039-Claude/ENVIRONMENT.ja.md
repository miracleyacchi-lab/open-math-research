# 検査環境の復元記録（不足名と代替）

2026年12月30日。replay.sh が要求する $BASE 一式は GitHub 上に揃っていない。以下の手順で同等の検査先を組み、どの部分がハッシュで公式と一致し、どこが代替かを記録する。

## 取得元

| ブランチ | コミット |
|---|---|
| research/h3-recovery-20261230（U2-2039） | e84ba23cb8087d46dce0c1f9d2dbe9f784aed623 |
| research/h3-recovery-20261229 | e09b5dffd4b693f7495189956f364337886bca68 |
| research/h3-recovery-20261227 | a38138f31a2ed39821d378e8a4f8690391c6044b |

U2-2039 は restore.py で復元し「Verified … 75912f038f71aebbd99579c82974648918072bfc29194ba46355fc2b8c910213」、`sha256sum -c SHA256SUMS` 失敗0。親版 1241→1212→Direct1189→Direct1146→Axis1119／Main1114 を展開し、objects1114.tar.zst（100 objects）も展開した。

## replay.sh・prepare.sh の入力と対応

| 必要なもの | 公式の版（SHA-256） | 今回 |
|---|---|---|
| H3-P50-Lean-runtime.tar.zst | 31fb2084…6278 | **GitHub に無い**。Lean 4.33.1 の公式ツールチェイン（commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6、README-RUNTIME65 が固定する commit と同一）を使用 |
| runtime/n.so（RuntimePatch65 内） | — | 取り出して確認した（Batteries の NameMapAttribute のネイティブ部）。今回のツールチェインでは不要で、`--load-dynlib` は付けていない |
| H3-P50-Mathlib-2918.zip | bcfc64d1…946d | **GitHub に無い**。Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 の lake ビルドを使用 |
| H3_RuntimePatch65.zip | 95ddfe59…5e59 | 20261227 ブランチから取得、一致 |
| H3_Proofs65.zip | 419fbb5d…5425 | 同上、一致。LeanProofs65 内の inside65.sha256 も一致 |
| H3_Common64_1/2.tar.zst | 7cc95b89…、39834aaa… | 20261227 ブランチ |
| H3_ProofPool63_1/2.tar.zst | d0c9145d…5df、7e4cf07a…5e80e4 | 20261227 ブランチから取得、一致 |
| check65/local-objects | routes65.tsv の 8,215 件 | 上の3系統から再構成し **8,215 件全て大きさと SHA-256 が一致**。H3ConjHelperSlim2135 の .olean.server/.olean.private/.ir は LeanProofs65 の check65 から |
| H3_U4_Objects950.tar.zst（cache/objects） | 165117c9…ad02 | **GitHub に無い**。20261229 ブランチ U4/ 以下の各 ZIP（1,065 objects）と chunks から restore.py で戻した28個の ZIP（1,901 objects）で代替。Join992 の old/registry.tsv が cache 系統として挙げる **86件は全て SHA-256 一致**。同名で内容の違う重複は0 |
| H3_U4_Recovery951.zip（prev） | 0fdf35a3…38ab | **GitHub に無い**。U4/Root951 の H3_U4_Root951.zip（4eb61039…dd8a）と inputs951.tar.zst（9aea2ab4…9374、旧340 objects = oldlink）で代替 |
| H3_U4_Root950、Seven709、Eight721 ほか U4 各版 | 各 whole.sha256 | 一致 |
| H3_Reduction993.zip（scope） | 58ff5db0…cebf | 20261229、一致 |
| H3_Join992_U2_996.zip（arch） | 754ad535…bb10 | 20261229、一致 |
| H3_U2_Senders1011.zip（now） | ec612346…64b1 | 20261229、一致 |
| H3_FC_Root979.zip（fc） | 0788c0be…461a | 20261229、一致 |
| H3_U1_Handoff.zip（restored133/live66） | f25b757d…94ca | **GitHub に無い**。Root269 の閉包（old/parent、8,907件）のうち 306 件が欠ける。main・small 系統の対象の閉包には不要と確認。oldpath の結合（JoinV 系）はこのため再実行できない |
| H3_Grid10_65.zip、StandaloneGridFirst49G | b3497cb7… ほか | 未使用（今回の対象の閉包に不要） |

## 検査系統（LEAN_PATH）

公式 replay と同じく二つの系統を分ける。両者を同じファイルで import すると `RectangularH3.Nodal.Ann`（Actual683 と NodalGeneric）などが衝突する。

* main：U2 と親版の objects → check65/local-objects → Reduction993/bin → FC objects979 → Senders1011 objects1011 → U4 代替 → Join992/old → Mathlib
* small：U2 と親版の objects → Reduction993/bin → FC objects979 → Senders1011 objects1011 → U4 代替（Root951, oldlink, U4 各版） → Join992/u2 → Mathlib

olean の import 表を Lean で辿る `tools/Closure.lean` で確認した結果、small 系統の Cut1267・BoxAA1315 は 6,268 モジュール、main 系統の StarAA1320・MiddleAA1311・HeightAA1316・WidthAA1313・BridgeAA1318・TriAAP3 は 11,483 モジュール（Mathlib 等を除く）で、欠けは0。`import BoxAA1315`（small）と TriAAP3 等（main）の読み込みも成功した。

## 実行していないこと

* 空の環境からの replay.sh 全通し（P50 ランタイム、U1_Handoff、U4_Objects950、U4_Recovery951 が無い）。
* JoinV 系の環境結合（restored133 不足）。
* 代替で置いた U4 オブジェクトのうち、registry に載らないもの（cache 系統の86件以外）は公式の U4_Objects950 との照合ができていない。
