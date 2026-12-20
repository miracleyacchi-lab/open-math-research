# HIGHER §3 t=0: 実純積基底の短経路（研究段階）
算術と既存 HIGHER 初期コアを再検証しない。公式提出なし。
- K: HigherActualOneBlockProducts, a123583547ff0f8c07df35684882f4ee8a3f715a67630d521fbb867edc1ccc18。行間1ブロック変更に対し同一核の古い純積基底を保ち、新行の元純積を追加。入力は当該差分の固有基底。HigherActualCoreExtension の初期 (h) 行に続く。
- K: HigherActualZeroScalarRecord, d9d0d0cde556c4ca2e6bc274667e441e8c67b698a197f461ea79c35da8dbc0ae。t=0 で一般ψの横断補間を経由せず、原対角印、割当済み spare 行成分を持つ base の他の積、spare 自身の各座標の積の実 Basis。既合格 HigherZeroScalarBasis と HigherReserveActualSlots を使用。
- HigherActualHeightSlots は Fin h の同一枠を処方する実装。検証状況は logs/*.accepted を参照。h=3/4 の共通処方と一つの行写像を使うが、元の全配置での固有基底や接触矛盾を単独で与えない。
- K: FiveCoreThirdMarkedRecord, ccf1aab0051177be16240e3335c6fee1c03c748fd3d32f80496f652e06b28dc6。同一商 P で、元コア・固定対角・実補正純積を同一全マーク核記録へ組立。HIGHERにも任意有限枠 S で再利用可。ただし hcount, 同一枠と負荷等は別の実供給。
残る: 選択各ブロックの固有基底同時成立と原配置に渡す行列/枠の同一性、全記録の支配性、接触から GridSpan。算術合格と上記を無条件 LOWDEFICIT 出口と混同しない。
- K: HigherActualHeightSlots 377ef9623b35c0e05b47a49e1100b30590291ba9b7b81ac971e44056e2f41ae1
- K: HigherActualEdgeEigenbasis 5b4a0564d92bd5018e57c45de9ca771fc7f59aa1bb73dfaa219092363f393294。実差分 A の分離分解特性多項式から原Aの固有基底。
- K: HigherActualEdgeCommonOpen 486964613af272bbfb1274c92c63ba70517dde268cfdb0ce53441b2e1f29202c。固定次数Sylvester resultantによる同一zの全辺同時単純スペクトル。
- K: HigherActualEdgeAffineTable c1bca0f31131c39d82b68e300533330e9e7cae141c66d3bcfc511c91ec8d628c。共有する端点表と任意固定offsetから各edgeの実局所証人を構成し全辺を共通化。外部原稿の配置をこの表へ読む段階は未証明。
