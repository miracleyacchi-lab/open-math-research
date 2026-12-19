# G29 Block01：Geminiの受領原稿と検証版の照合

受領は最後の単一 Lean ファイル。無編集の別保存は external-unverified/G29Block01.lean、添付サイズ11,542バイト、SHA-256 2b84618a3a7af405144f62e4439541d1c3cdf6ae5a0eb2da055de5b7f3a37d6d。原稿と合格した部品は別。原稿は既存4 import を固定版で解決した後に厳格Leanが失敗。独立カーネルは実行しない。診断の sorryAx は失敗箇所の代替処理で発生し、原稿が明示的に sorry を記述していたという意味ではない。

## 宣言別の採否

| Geminiの宣言 | 採否・対応 |
|---|---|
| aDim, bDim, cDim, rDim, modP | 数値25,47,75,608,1009は一致。既存の型の数値と合わせて使い、別定義は追加しない。 |
| Fact (Nat.Prime modP) | 原稿の by decide は既定再帰上限で失敗。必要箇所だけに norm_num の局所インスタンス。 |
| ownerSize, ownerEnd, owner, mate, classify | 数値的には一致。既検証 G29Block01DataAudit の定義を優先。同じ意味で ownerEnd は区間の前端、endExclusive は当該ownerの次の前端。原稿の omega は opaque な略称の自然数境界を展開せず型検査に失敗。 |
| mate_involutive, classify_eq_iff | 前者とclassify_mate、class 0の正確な同値は既検証。一般の classify_eq_iff を今回の固定証明に追加しない。 |
| exponent, exponent_pos | 同じ i+1。実配置の exp01, exp01_pos へ接続。 |
| starRoster01, starCenter | 固定表の全66要素、順序、末尾ラベル中心の意味は一致。G29Block01DataAudit と RosterAudit を置き換えない。 |
| mkThirdVec, sharedP | third01 と localP01。選択された星の実keyが一意で存在することを証明。全38用の共有Pを今回のlocalP01で置換しない。 |
| parkMillerStep, parkMillerAt, rawZInt | 更新→採用、ストライド72、先頭25/後続47の式は一致。原稿は成分ごとに再帰を再評価し得るので、一度生成するpmTapeと数学的pmAtの点ごとの等式を証明。 |
| rawXInt, rawYInt, rawX, rawY, rawXMod, rawYMod | rawX01Int, rawY01Int, rawX01, rawY01、modLiteral01で同じ整数を複素数と法1009に写す。固定物理列に対するcast等式を作成。法1009→ℂの環準同型は使わない。 |
| PhysSpec, starCols01, recipe2210, selectedIntervals01, selectedIndices01 | 選択順15区間は一致。2,210候補・2,208選択・互いに素な区間の選択は既検証を維持。 |
| Arm01, J01, armRow01 | 2×47と2×24の直和、続いてFin 2208の構造を採用。普通の第二腕と自由第一腕の向き、u.succが軸0を除くことは一致。 |
| physRowOfSpec, selectedSpec01, rows01 | 既定値/getDを拒否。Finの証明付きアクセスとデータreadbackで同じ列を作り、rows01_allowed/rows01_supportをカーネル検証。 |
| thirdVecInt, rowThirdInt, rowFirstInt, rowSecondInt, intBlock01, modBlock01 | 原稿の三成分の向き・物理添字は正しい。境界型を明示し、検証済みrows01を共通デコーダとしてG29Block01Literalに接続。 |
| QIdx01, axisOfFin2, proj01 | 2×24×46と二軸の意味を採用。元の軸ごとの商の一般定理は既検証 G29OwnedKernel を優先。 |
| reducedMod01, ownedArmCoeffs | 式に現れる軸と分母を採用候補とする。select/matrix sumを先行検証のFin型で組み、所有腕の供給と片側literal行の接続を別に検証する。 |
| intBlock01_map_complex | 原稿の証明は分岐・cast simpが未解消。固定の同一rows01を使うintLiteral01_castを独立検証。 |
| block01_surjective_of_reduced | ProjectedLiftとModularLiftをつなぐ発想を採用。原稿はhker/hredを未証明の引数にしており無条件でない。既検証のブロック輸送部品と今回の固定側照合が揃うまで本定理へ昇格しない。 |

全import WideSharedBlockAssembly / ProjectedLift / ModularLift / SmallModGrid は実在。WideBlockIndex classify g a b の引数と行＝物理座標、列＝レシピという向きは一致。2,208縮約行列のPython転置との次元・列順の区別を維持する。原稿の無修正採用はG29の宣言としてはなし。レシピ、整数→複素数への接続構造と腕添字仕様は有用。削減した実装時間は比較対照がないので未計測。OUTERは別に原稿のまま承認済み。
