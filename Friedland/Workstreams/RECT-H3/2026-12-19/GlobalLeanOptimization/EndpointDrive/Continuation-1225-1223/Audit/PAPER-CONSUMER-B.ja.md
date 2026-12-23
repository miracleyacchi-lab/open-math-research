# V24 原PDF・原ソースから P50 三有限箱の依存対応
基準の実型は DirectFiniteRankBoxInputs0711 P。∀a b r, 4≤a→a≤b→0<r→r<ab→smallRankLow0225≤smallRankHigh0225→DirectFiniteRankBox0711 a b r→L+5≤hi→3b<ab−r→P a b hi→GridSpan a b hi r。旧mixedを除く場合は direct_finite_box_iff_mixed_residual1140 と direct_finite_box_mixed_increment1140 を実消費する。真topを使うが残存所属を点ごとに証明しない。
## 原資料・有限被覆
V24 §7.32(2) p296、同証明完結 p315、Appendix S.1 p666 は a=13..24,b=a..64 に対し c=L+1..Upper−1 の臨界階数右端を扱う。原rank-box A ではこれに c≥L+5、E>3b を加える（§7.12 Tは外）。V24 PDFをpdftotextして該当節を読み、Source.zip の v17/v16/v15/v14/src14/accepted、verify.py を直接照合。A算術域全95,628 rank-top、sourceの該当95,628、欠落0（外部整数照合のみ、Lean受理・Scope live数・幾何証明のいずれでもない）。activeGrouped等の旧Hit否定探索を行わない。
|行ID|紙面入口と型|Box A原source数|既受理供給|最小未証明入力|実consumer|
|---|---|---:|---|---|---|
|A-D|6.86 pp189–195, a∣2r or b∣2r; GridSpan a b hi r|11024|旧allPencilSpare/Matching、旧balanced/centered等の実Validのみ（6.86全域とは同じでない）|偶数辺2次元部分の同一rawにおける残余商、式(24)の共通速度配分・非零条件|元GridSpan/Valid|
|A-P|7.18 p254以降, 4(E−L)≤5L (a≥7)|4107|旧HIGHER/Case3a/low/first-deficitの厳密条件のみ|7.18全域の共同接触rank・共有セル・同一配置。旧4E<5Lとは異なる|GridSpan/Valid|
|A-U|7.27 pp284以降（7.21 §7.57, 35≤b≤64; 他幅 §7.68–75）, c≥2L−5|57488|旧Pencil/Spare/Matching/G9/Case3a等のcut、個別D7/D8/D9|指定点商のrank排除・式(48)–(51)を実配置で供給。条件外の全rank証拠|GridSpan/Valid|
|A-H|S.2(2) p667, 7.38 p313–315, h,s窓比較|12538|EarlyTransport46.weighted_match（forbidden≤2全域Hall、一般h狭窓とは異なる）、旧physical pure packet consumer|全周期窓Hall→供給割当、系7.37任意分割、7.35予約と実rank|原GridSpan a b c r|
|A-C|S.2(3) pp667–669, 7.34 p302–303/7.35 pp304–305、1組bit|10184|元balancedOwner100、pure packet ladder/grid_of_canonical_pure_physical_plan101（全部同じ相手のpure planのみ）|二相手bit列の元共通速度摂動、全物理row provenance、同一受信先のslot全rank|grid_of_genuine_mixed_slots97 / grid_of_actual_plan_owners の実入力|
|A-B|同上2組まで|192|A-C同様|二組のcoreと支持分離・同じ予約席、全物理輸送|A-Cと同じ|
|A-J|S.4 pp672–674, 7.33|86|旧G9/個別GridSpan等に一致したもののみ|seed1009からO_gの最大rank、共通核と持上げ、第3段の実全射・整数→ℂ輸送|元GridSpan|
|A-R|S.5 第一試行 pp674–677, 6.18|7|旧一般Gale出口/区間輸送、対応する固定点のみ|元標点の核基底、全長さK_i、全rank、同一配置|grid_of_gale1920 等の全入力|
|A-S|S.5 第二試行|2|A-R同様|長さ2Nとの共同非零、全rank|同上|
|A-MIXED|8.7/X.2型で別経路|源Sの分類とは独立|grid_of_mixed_short_hit1015, valid_mixed_short1015, true-top七位相含有、GridSpan 13 22 55 179|残り全mark衝突/長門はA担当。七位相別cut不要|direct_finite_box_mixed_increment1140|
## B/C
B=25≤a≤47, b<4a,b≤187,r≤8227。c=L+t,5≤t≤L−6 の中央はV24 §8.117,8.121–122,+X.2 pp779–780、X.3 pp780–782、X.4 p782、旧V.6/V.7とV.11。X.3はa≥25のみ、非空箱に対して原(74),(75), δとX1を同時供給。残る上側 t≥L−5 は8.21 Iで別幾何。
C=25≤a≤47,4a≤b<400a,b≤18799,r≤827155。b≥100aは8.15外側、b<100aの内側でt≤L−6は8.22（b≥30a解析的A、またはX.4有限域25..163,b<30a）、上側t≥L−5は8.21 I。旧cutを当てた後の条件外。Box C全域 static HIGHER E≤2L不成立を1140で実証明済み。
|行ID|入口|既受理|最小未証明|消費|
|---|---|---|---|---|
|B-X/C-X|X.3 arithmetic boxes→ X.2 all receivers (74)(75)(78) X1|旧native mixed・真top補集合同値、A担当短門/衝突の一部|X.3境界を原rowへの同時実供給、固定M上共通チャート、長門/例外、有限分割からGridSpan|旧mixed/新X.2 consumer→Valid|
|B-U/C-U|8.21 I, L−5≤t|旧G29/Pencil/Spare/Matching等の実証明|元上側の条件(48)–(50)、(98a)の共通実rank|GridSpan/Valid|
|C-OUT|8.15、b≥100a|P46幅の条件付き/実cutの成立域のみ|幅条件外outer、紙面一般外側の実幾何|GridSpan/Valid|
この表は有限算術被覆と本当のrank証拠を分離する。A全箱閉鎖には全行IDの実証人と網羅性が必要で、上表の数値だけで完成しない。
### X.3短門交差の正確な追加上界
V.6の一様上界 M_i≤m1+1、q_i≤g*、e_i≤1、下界 ell≥l0 と p_i+e_i≤M_i が供給できれば、**m1+g*+2≤l0** は旧mixedShortの長さを全箱で供給する十分条件。V24原strong(z)自体にはこの追加比較が無い。原(75) P n_i≤K(ell−Q) から短門長さは導けない（長門が残る）。従ってこの交差を使う場合の厳密消費は uniform strong X.3 + short actual length → X3NativePointBounds1225 → mixedShortHit0853 → P50 actual mixed残余。長門はA担当の実§8.26–50の不足を待つ。
### A-D実消費の追加供給 (12:43)
親F担当の `RectangularH3.even_divisor_literal_first_coefficient1225` (h3-root-1225/Divisor86/EvenDivisorFirstCoefficient1225.lean) がstrict/K/audit受理。原式(24)の同一t,x,p,y,zとhYからλ一次実列を供給。除外全Dではない。残り6.157–160の二次速度・局所商全rank・共通配分・標数0 GridSpan実消費。
