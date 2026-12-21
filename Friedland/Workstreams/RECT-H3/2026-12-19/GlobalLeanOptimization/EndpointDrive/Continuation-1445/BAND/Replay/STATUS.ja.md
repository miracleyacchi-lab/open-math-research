対象は BAND pilot (13,13,95;135)。D8 (13,38,375;437) ではない。1422に合格した一代表の大Gale→小Gale零拡張、共通開集合gluingを使用。既合格定理・数値の階数は再検証していない。

実係数の読戻し：原標点pilot1395におけるPairの二変数方程式はBANDのpilotPairMatrixと一致（Galeの(j,i)と原表の(i,j)を明示交換）。元17標点の実Gale腕から、旧BAND pairPilotNに制限したretainedArmRowsの全方程式を得る。これをD8で既合格の一方向因子化定理に渡す消費側で必要となる数値仮定は、PairActualReconstruction1015、全17実標点で物理腕解を真のHに再構成すること、単一170×170 reduced 行列の単射性である。小160次の再検査、旧窓搬送136段、旧Z重みはこの経路では不要。

Pending/mark95-inputs.json は最初の標点 t=95（Fin 135）で24個の実腕×34成分を供給するB=2^26のパック整数入力。1422の固定NPZから、数値順位を再計算せず生成し、各行のパック等式をPythonで確認し、既定の先頭24列から左正規化入力も生成しただけ。Lean検証・物理標点と桁の読戻し・左正規化による完全な腕解回復は未実施。一切をGridSpan合格または公式除外と数えない。

BandPilotGalePhysical1445 の実機受理：厳格 3.151秒 / 3,135,024 KiB、独立 3.801秒 / 2,708,356 KiB。3宣言とも propext, Classical.choice, Quot.sound のみ。GridSpanを返す消費側は条件付きで、新規公式除外なし。元135行の物理等号は先に受理済みのため再計算していない。前3回の局所型診断はDiagnosticに保存。最終パッチは (j,i)→(i,j) の明示的なmulVec読み戻しのみ。
