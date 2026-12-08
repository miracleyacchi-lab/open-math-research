# 最新履歴の読取専用比較

2026-12-08 JST。比較は研究 repository の 342a8bb から 39dc908 まで。
fetch と fast-forward は親担当が実施し、この担当は repository を変更していない。
作業開始時の status は clean、HEAD と origin/main はともに39dc908。

## 差分の範囲

Friedland に関する変更は、台帳への2項目追加、forest-collision-transfer の
新研究5ファイル、formal-submit の既存記録11ファイルの更新、
新しい ForestCollisionBudget.lean とその root import である。
同時期の Erdős 側変更は保存し、この比較では数学レビューの対象外とした。

前回の actual normal chart・shared-slot theorem の原証明に変更はなく、
今回の差分に「すべての q≤w(w−1) を扱う像次元定理」は含まれていない。

## 新しい forest-collision-transfer の数学的範囲

この論文は、既存の repeated-slope donor および tagged-triple receiver の
実際の幾何学的補題に依存する。依存先全体をこの差分で独立に再証明した
ものではない。

1. Receiver の総点数 V を固定すると、整数凸な需要
   w(v)=max(0,B−hv) は均衡配置で最小となる。その値を
   max(0,GB−hV,b(G(q+1)−V)) と表し、既存 donor capacity の
   3個または4個の affine/floor 上界と比較する。固定 G での実行可能性が
   一つの整数区間に還元される。普遍的な実行可能性は主張していない。
2. Donor cluster のサイズ k から path の k−1 本の差分を作り、
   各 receiver 色は cluster ごとに最大 floor(k/2) 本を受け取る。
   総需要と最大色需要の二つの max-flow 条件を満たせば、同色の辺を
   matching にできる。異なる色の間では実際の label の共有を許す。
3. 辺差分を積分して一組の actual first factors を作り、元の tangent
   column の正規化極限から receiver ごとの方向を得る。最後に同じ実際の
   factor 空間上の非零 minor 条件を同時に満たす。

記録された3例 (35,54,724)、(83,126,3958)、(93,129,4435) は、
指定された旧 double-cluster gate に対する改善である。公開文献全体や
過去の全構成の和集合に対して新しい tensor-rank 被覆だとはしていない。
perfect slack が0の場合には size≥3 cluster の損失が許されず、
この拡張だけで perfect case の障害は消えない。

有限検証は、需要・容量式、整数区間、receiver 配置の照合、および
(8,12,40) の元の Jacobian に関する二つの有限体上の確認である。
最後の例は critical rank が39なので、40点の full rank は機構の確認であり、
その例の sharp な rank 証明ではない。大きい3例の全 Jacobian を
直接計算したという記録はない。

## Active Lean の範囲

ForestCollisionBudget.lean は次の3個の整数算術補題を含む。

- pathCollisionCostIdentity：cluster cost の恒等式。
- forestCollisionSlack：予算条件から損失・負 deficit・parity cost の上界。
- perfectForestLossZero：非負の三項の和が0以下ならすべて0。

root import の追加は確認した。これらは ring / omega による算術命題であり、
Segre 幾何、実際の tangent の全射性、一般の割当親の Lean 証明ではない。
本担当はビルドを実行しておらず、以前の別 commit の CI success を
新しい39dc908の成功とは読み替えない。

## Formal submission 記録の重要な更新

f155cea の「root merged」は
[PR 169348](https://github.com/lefttosolve2/open-math-agents/pull/169348)
の還元が2026-12-08 16:11:06 JSTに merged となったという保存済み観測である。
merge commit は b9b49a39aca29b69856b326d8e727f00147a13fb。
**原予想または割当親そのものの完成証明を意味しない。**

残り8ファイルは、3還元と5有限証明候補であり、保存済み記録によれば
fork の head 41b24dc4943529ca5e2c8ae64f506d6135659b61 への push が成功している。
2026-12-08 16:21:49 JSTの記録および16:29:21 JSTの追加 readback では、
その exact head に対応する新しい公式 PR は確認されていない。
本担当は今回 GitHub を再照会していないため、これは repository に保存された
時点付き記録の読解である。

原本 bytes、static lint、fork push、公式 PR、公式 acceptance を区別する。
b85 の全体の standalone check は timeout のままであり、
後の numeric-prefix 成功は完全な Border theorem の検証ではない。
未解決の七次元 seed/boundary 入力と他の幾何学的子問題は残る。

## 今回の継続に対する判断

新しい forest 構成は actual donor/receiver の別方向の前進であり、
normal-map における共通 ell の制約を消す定理ではない。
前回の normal-chart 主定理を保ったまま、固定 full-spark ell に対する
Grassmann span map の支配性を別途証明する余地が残っている。
その独立レビューは FIXED_ELL_DOMINANCE_REVIEW.md に記す。
