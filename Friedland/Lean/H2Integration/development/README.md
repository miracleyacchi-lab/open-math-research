# 検査中の証明

ここは検査が終わっていない原稿の退避先。検証済みのファイルは [integration](../integration/) と [検証記録](../records/integration/) に置く。ここにあるファイルには未解決の Lean エラーがあり得る。公式の提出物には含めない。処理済みのものから個別に移す。

[原稿のハッシュ](pending.json) は内容の同一性だけを示す。RECT と SQ は独立した作業単位とする。

- RECT の StructuredResponse では、紙面証明の第3節の二つの向きで、極を固定して右側の節点を動かす。
- RECT の LeftSamples と PoleCoordinates は第2節に対応し、前者は残差の補間、後者は三角形の重みを使った評価行列の係数を扱う。MotionBridge は読み取り行列を動かして階数条件と対角検査を同時に満たすための原稿である。自由係数の割り当て、正則条件と最終的な接続は別に必要である。
- SQ の SeedAssembly は検証済みの RectSound、KernelScatter などを用いてブロックとテンプレートを結合するための原稿である。具体的な 61 組に適用した結果は、この原稿からは主張できない。
