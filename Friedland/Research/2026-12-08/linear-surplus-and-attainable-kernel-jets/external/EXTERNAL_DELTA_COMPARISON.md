# 外部研究との追加比較確認

2026-12-08 JST。比較基準は直前の保存コミット
`37a1803391706dada981cf7b6ee0deb4d89bf0f6`。
前回の比較報告、採択済みソース、LICENSE/NOTICE は `baseline/external/`
にそのまま保持する。本稿は今回確認した差分と利用判断を追記する。

## 確認範囲と結論

Left to Solve の Friedland 本問題を再取得したところ、親問題は依然として
open と表示され、R3.H1/H2/H3 と一般の残余枝も未解決であった。
該当する7件の PR を GitHub API で再取得し、さらに
`"Arxiv.0805.3777"` を更新順で検索した上位30件を比較した。
これは限定した公開差分確認であり、世界中の全論文や非公開研究を網羅した
という意味ではない。既存の原論文と先行研究の一覧は基準スナップショット
に保持している。

| 対象 | 今回確認した状態 | 今回の証明との関係 |
|---|---|---|
| PR187667、187396、190253 | 全て open、merged=false。head も前回と一致 | 三切片の進行中候補として保持。今回の一般奇数正方形の証明前提にはしない |
| PR200324 | open、merged=false。head は前回と一致 | 局所 4×v×3 条件の候補。複数の actual mixed groups の同時単射性を代替しない |
| PR169348 | open、merged=false。head は前回と一致 | 本プロジェクトの未採択還元を採択済みとして使わない |
| PR219231 | merged。四切片正方形 witness | 既知の小さい第一軸の formal coverage。今回の a>=97 の改善とは別範囲 |
| PR220977 | merged。odd paired marking | 同じ因子を共有する配置の参考。特殊な臨界等式と ordinary specimen 入力を満たす必要があり、任意の mixed map には直接適用しない |
| PR221490、@oneski | merged、2026-12-08 04:37 JST。サイトは既証明 H3 の shorter proof と表示 | 立方体 n×n×n、n>=1、n!=3 の接空間 witness の短縮版。一般 a×m×m の残余幅を新たに閉じたとは扱わない |

最初の7件の API 記録は `PR_STATUS_READBACK.json`。更新順30件の
対象番号・状態・作者・更新日時・関連本文行は `RECENT_PR_SAMPLE.json`。
関係のない併合 PR の別問題の本文は調査範囲から外した。

## 立方体の短縮証明の正確な範囲

PR221490 の現ソースの冒頭、最後の一般定理と最終接空間への変換を読み、
対象が次の量化子であることを確認した。

\[
\forall n\ge1,\ n\ne3,\quad
r=\lceil n^3/(3n-2)\rceil,\quad
\exists\text{固定した }r\text{ 個の三因子}\quad
\forall T\quad\exists u,v,w.
\]

三つの元の接空間腕を全て保持する。ソースは Lickteig の立方体の定理を
明示的に参照し、9 以上の辺長について分割と有限の初期構成を使う。
公開ページの活動履歴は、今回を「既証明の命題への短い証明」と表示している。
したがって、この更新を Friedland 全予想や一般正方形残余の新しい解決とは
解釈しない。今回その長い Lean ソースの全依存を再構築したわけではない。

比較対象ソースの Git blob は
`67f2850362f6c8acf95c5f2bd6d3116453eaca20`、PR head は
`317c30c3b9eef2a2966ea0ca3e4fec80a9f2cadc`。
`CUBE_SHORTER_PROOF_METADATA.json` に読んだ範囲と状態を保存した。
これは比較資料であり、新しい証明依存には加えていない。

## 実際に利用した先行の補題

前回保存した採択済み PR186099 の
`ThreeEvenWitness.surjectivity_polynomial` と
`ThreeEvenWitness.simultaneous_surjectivity` は今回も利用できる。
一つの実際の全射標本から非零小行列式多項式を作り、同じ因子空間上の
有限個の非空な階数開集合を同時に満たす根拠となる。

今回の reserved tail の基底変更、有限個の座標削除条件、各補助階数条件、
高次項による inactive group の補完は、この共通パラメータの考え方と整合する。
ただし、個々の非零性は今回の Segre 基底集合の計算、実際の因子の変形、
または具体的な小行列式から別途証明した。採択された同時化補題だけで
未証明の非零性を結論してはいない。

その結果、外部の進行状況と重複を確認しつつ、今回の本体では
全 nu=1 surplus cap、実際の非零 E tail 構成、到達可能な核と受け側の
最低次項を使う補題を進めた。外部の別課題を深掘りして証明本体を
置き換えることはしていない。

## 一次資料

- 本問題：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical
- 立方体 H3：https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_cube.R1.H3
- 短縮 PR：https://github.com/lefttosolve2/open-math-agents/pull/221490
- 三切片候補：https://github.com/lefttosolve2/open-math-agents/pull/187667
- 三切片候補：https://github.com/lefttosolve2/open-math-agents/pull/187396
- 三切片候補：https://github.com/lefttosolve2/open-math-agents/pull/190253
- mixed 局所候補：https://github.com/lefttosolve2/open-math-agents/pull/200324
- 共通パラメータ補題：https://github.com/lefttosolve2/open-math-agents/pull/186099
- 既存の未採択還元：https://github.com/lefttosolve2/open-math-agents/pull/169348

日時は API の UTC を JST に換算して記載した。外部への投稿、コメント、
共同作業の占有取得は行っていない。公開された root ページの現在人数から、
別枝や非公開研究の不存在は推論しない。
