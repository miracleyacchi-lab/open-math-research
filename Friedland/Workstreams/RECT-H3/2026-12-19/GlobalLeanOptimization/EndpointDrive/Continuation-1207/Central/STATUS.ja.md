# 中央 X.2・12:07 継続（ε 実配置）

既受理 near_same_eta_witness1140 は再検証しない。正余り・正末端・Kℓ≤Pn の零余法線局所枝で得た、同一の実η、元ラベル、第三評価表からの引継ぎ。
今回の注意点：通常列を「先頭2係数のみ」の式でε≠0に移送してはいけない。全通常列には高次Horner係数も含まれ、D₁ は固定定数でなく同じ元基本節点の根多項式の係数である。原点だけで高次係数が消え、D₁が正確に相殺される。

1. 受理：chain_nonspecialized_guard_0245、near_epsilon_same_minor1140。原点で先に選ぶ一つの正方小行列の同じ列ラベルで、ε≠0、全節点相異、元と同じ小行列の非零値を同時に供給。
2. 受理：near_horner_poly_eval1207、near_horner_bank_origin1207。全通常列を元基本根多項式の符号付きHorner係数で多項式化し、任意のεで実係数と一致、ε=0で旧の二項通常列と一致。
3. 受理：near_same_polynomial_physical1140。同じ一つのR、抽出位置とその先行3係数の等式を消費し、元物理受信列全係数に、必要なε冪と元next-ownerのρ補償項を保ったまま読戻し。
4. 受理：X2NearExactHornerMinor1207（正確な物理Horner銀行の同一小行列）、X2NearExactPhysicalMatrix1207（ρ=0実行列の列ごとの非零スケーリング）。受理：X2NearActualOwnerEpsilon1207（元Ui枠・実Next/Out・Horner根/係数抽出器、および固定した元y,zラベル）。正規化済みhkerを入力とするρ=0の局所階数を全物理H₀または最終Raw Rのhkerと混同しない。

新規無条件GridSpanなし。公式除外なし。公式提出・pushなし。検証時間と待機はMETRICS.tsv、根dispatchレシート、archiveのstrict/kernelログを使用。

大域出口の未解消点：固定共通ρについては既受理 near_all_receiver_physical_read0945 が全受信先・全所有者の成分を読戻す。未解消なのは同一の元標点族の構成、真の全受信矩形行列のρ=0における転置単射、同じH₀への配置、および必要な元θ・δとの照合。全原パラメータ用 x2_ordered_physical_minor0453 の不足は、同じ一つのM,d,Lで eval 0 (d * M.det) ≠ 0 かつ M.map (eval x) = eval x d • L x を元η/θ/δの同時配置について供給すること。単にδ/θをθで分母払いするとd(0)=0となり、この消費定理の条件を満たさない。局所ρチャートの復元はこの大域欠落を自動で解消しない。

5. 受理：near_receiver_label_transport1207、near_realize_third_marks1207。元ηに属する同じ評価表を、元ラベルの全単射を使って固定商Qに読戻す。対象p外の元第三標点は変更しない。
6. 受理：RectangularH3.X2.near_canonical_owner_actual1207。元の同じηから同一第三標点、非零ε、実Horner抽出係数、元第二標点、元全軸での補償、真のnearNativePhysical0922の転置作用単射（ρ=0）を構成。旧hker、hY、hmomを仮定しない。必要な元ロスター全単射e、全リンクの時系列と寸法、Kℓ≤Pn、色・根・節点、hfit、固定P/Qの全射、Uiの次元およびNext/Out予算は入力。厳格5.460秒、名前監査4.553秒、独立11.718秒、ピーク3,159,540／2,716,304 KiB、標準3公理。X2Roster1207-0006.tar.gz / SHA-256 ab8754e5b919f98401685e0c682e1e26826a31ae3a799dee46f157aa29fa0999。
7. 受理：near_restore_physical_tail1207 は既存の順序付き小行列消費を、同じ固定局所y,zおよび元の物理列に適用し、ρ≠0でも局所転置単射を保存する。全受信先の共通hkerの代用ではない。X2Roster1207-0007.tar.gz / SHA-256 f3cedf728834769d2e226e455b2b6d5e7b6bc5fbf217c7cc9fe737cf5e6384c7。
