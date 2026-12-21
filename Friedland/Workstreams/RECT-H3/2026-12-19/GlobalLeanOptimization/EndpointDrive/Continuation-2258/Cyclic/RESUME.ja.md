# G29　1受信先曲線の原接列からの構成

元の矩形テンソルの tangentMatrix が唯一の消費対象。元 Fin r ラベルを変えず、同じ所有者の添字 p j、p u について元の第3腕と第2腕の差を δ(s_j−s_u) で規格化。j=u は第1腕。重み付き列も元の同一接行列の range に属する。受信変数に物理射影を施した (54) の各成分式では、w の実 F_i 核条件により i+1 の頭が消えて θ が括れる。

η=0で分母が零になる組内については最初に恒等式を約分する。組外分母の積は一つの評価位置 u の全重み列に共通（項によって異なるスケーリングをしない）。非零な共通多項式は η と全所有者・評価位置の積。実際の状態で全傾きが離れ、η=0の各組外分母は中心の差で非零。これらは旧G29行列の数値に依存しない。

ファイルの依存順：
1. CyclicTangentLiteral2258 → CyclicTangentPackets2258 → CyclicProjectedPacket2258。元の接列、重み付き列、射影後の (54)。
2. CyclicEtaCleared2258 → CyclicEtaGlobalSlots2258。ηの分母払い、元の速度の読戻し、全ロスター共通ガード。
3. CyclicOneReceiver2258 は単一受信先に残る和の式、CyclicKernelNumerator2258 は実行列を固定ピボットで [A B] と分けたときの余因子による核列。受理の有無は対応 log/*.accepted のみ。
4. CyclicSpecialize2258.cyclic_grid_of_cleared_columns2258 が最終コンシューマー。非零 guard、ある seed で M.map(eval seed) 全射、guard 非零で全列が同じ実 tangentMatrix の range に属すことを渡すと公式GridSpan。一般 Contact.generic_surjective と Generic.and を直接消費。

未供給：固定60組の受信座標ごとの局所非零を、原 Y の隣接する枠と原 Z を共有する全25受信先の同じ raw 空間上で証明する。G29/LOCAL_TO_GLOBAL.md の逆巡回選択の実装、全射な F_i のピボット配置（共通非零の正確な読み戻し）、同じ第三商の座標指定、先に張る第2・第3腕の全行階数と商全射の結合を消費側へ。頭部を除去した商での形式等式だけでは、実接全射にはならない。δ・θ・η、Y/Zの多項式行列Mと seed の全階数、非零ガード点の各列の所属を実際に供給する。60組の整数合格のみでGridSpanは結論しない。

旧1192のモーメントは凍結。1224は生成のみ。不採用・破棄ではなく順番を変えた。新経路の非特異性証明を旧8残差のdetに転用しない。
