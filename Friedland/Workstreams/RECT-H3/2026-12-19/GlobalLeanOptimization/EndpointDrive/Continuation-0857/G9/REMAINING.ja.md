# 一般G9 Step C — 同一の元ロスター（0857）

実際のQ側のスロット、尾座標、速度、移動ラベルの回復を解消した。
Qの普通Xは元の第二軸、普通Yは元の第一軸。特殊ラベルは相手α、保持k、移動iの順。
g9ActualQBridgePull0857 は G9BridgeSlot0453 O J I の各座標を、Pと同じ G9BridgeRaw0453 a b r の多項式に送る。元所有者の頭枠を単位行列にして、座標の成分ごとに評価を証明。
g9_actual_q_bridge_raw_section0857 では x_i=x_α と y_i=y_β を原ラベルの等式として同時に供給する（βはQ側所有者、αは埋め込みの特殊0）。
g9_actual_q_bridge_pull_ne_zero0857 は eval v P ≠ 0 から bind₁ g9ActualQBridgePull0857 P ≠ 0。抽象行列の転置の階数を読み替えていない。

g9_pair_augmented_onto_original0857 は一本の橋の非零δにおいて、左右の局所所有者腕と元radial 2本が選択関数 sel に含まれることを明示し、元選択列＋割った2列の全射性から元選択列だけの全射性を返す。
新たに仮定した腕ではなく、既受理 g9_pair_actual_divided_columns0412 を選択列の元ラベルに直接適用している。

本体の不足は、各対について、同じ元x/yおよび速度で
  hRank : Function.Surjective (g9PairAugment0857 D sel x y group extra l k rev i P Q v z).mulVec
を、x i = x α、y i = y β の零特殊点で証明すること。P/Q の各非零多項式を個別の元断面から戻すことと、元選択列から実際の商の階数障害を排除することは別。単独受信先も raw の元行列の hLocal の実証人が必要。Step Bの具体的 hsel/hcover と腕・radial存在の供給も必要。
全橋の同時δ=0は仮定していない。対ごとにδ≠0で原列のみに戻した上で、速度もδも含まない元raw環を使う。
新規無条件 GridSpan・公式除外は0。

受理追加：g9_pair_augment_poly_eval0857 と g9_pair_hlocal_of_augmented_zero0857。
同じ一本の橋を動かす多項式行列と、実元係数＋物理的な左右2列を係数評価で照合した。零点での hRank から、X() 非零と同じ非零小行列条件を共通に満たすδを選択。元の各局所列だけに戻し、
  ∃ p : G9SameOriginalRaw0412 a b r → ℂ,
    Function.Surjective ((g9OriginalRawBlock0453 group extra l k rev D sel).map (eval p)).mulVec
を既存 g9_same_original_raw_literal_dual0412 に渡せる型で返す。
厳格3.157秒・3,117,972 KiB、独立3.349秒・2,689,184 KiB、許容3公理のみ。

終端読戻しも受理：g9_raw_weighted_entry0857 により earlier/later/reverse と extra が元の G2 weighted special fibre の成分そのもの。g9_grid_of_literal_original_locals0857 は実 hsel/hcover/hLocal をそのまま既存同一raw消費 → 余法線hzero → 元 GridSpan に接続する。ここで未供給仮定は局所階数と実配分であり、終端の同一性ではない。厳格2.372秒・3,107,944 KiB、独立3.424秒・2,688,956 KiB、許容3公理のみ。読戻しのために原典 Git blob a9f36f029158aa34270cbc5fb295ae7350142ef6 の ThirdG9PhysicalGridTransport を二相復元し、旧原証明の書換・既合格再走はしなかった。

full t-owner の単独スライスについて実証人を追加：g9_full_owner_singleton_hlocal0857。
元所有者を各頭座標の単位対に置き、同じ原ロスターにおける未使用外部ラベルを各尾座標対へ置く。頭座標を含む全行は二種の元所有者腕、尾×尾の各行は対応する元radialで実単位列を作る。選択関数の腕・radialの包含とタグの単射を明示し、局所階数そのものは仮定しない。残る入力は元所有者と尾ペアのタグ、および元の選択関数に含まれること。full owner の外部個数は前提 r=t+(a−t)(b−t) から供給予定。一般の単独受信先や対の hRank が消えたわけではない。
厳格3.144秒・3,056,896 KiB、独立3.282秒・2,633,100 KiB、許容3公理のみ。
