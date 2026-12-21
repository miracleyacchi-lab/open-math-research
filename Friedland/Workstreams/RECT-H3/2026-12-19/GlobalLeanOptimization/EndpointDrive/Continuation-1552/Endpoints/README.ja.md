# BAND / D8：同階数区間への公式接続準備

最新の無条件公式根は 1104 のまま。以下に GridSpan の証明は含まれない。代表点 BAND=(13,13,95;135)、D8=(13,38,375;437) の無条件定理を入手した後、同一階数での既合格の射影 case3a_from_fixed_rank_endpoint を消費し、現行の Scope と Cap のまま切断する。

- CoordinateEndpointRanks1552.lean: 全自然数 c について、BAND は expected 13 13 c = 135 ↔ 92 ≤ c ∧ c ≤ 95、D8 は expected 13 38 c = 437 ↔ 369 ≤ c ∧ c ≤ 375。切り上げの二つの上界判定から従う。未解決の幾何を仮定していない。
- 厳格 2.297 秒 / 3,043,460 KiB、独立 3.187 秒 / 2,628,980 KiB、許容3公理。原ログは log/CoordinateEndpointRanks1552.{strict,kernel,accepted}。
- generate-cut.py は代表点ソースとoleanを封印した受理表を受けてから公式consumerを生成する。新しいconsumer自体は最終公式根と合わせて別途厳格・独立の両方を通すまで未受理。先に一方が合格した場合はその根・scopeを後続の生成時に指定する。
- 依存は受理済み1104の読込順。DEPENDENCY-PINS.tsv に最低限のハッシュを保存した。
