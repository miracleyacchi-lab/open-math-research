# FIRSTAXES: SIX_ONE d=1の実出口へ

対象は原稿の SIX_ONE、a=6,b≥27,E=2b+1 の奇数受信先。FIRSTAXES全欄とは同一視しない。一般の正規化三乗根は使わない。

1. 原稿の偶数ロスターは、b=3k+s に対する (k−1,k,k), (k,k,k), (k,k,k+1)。奇数は対応偶数に1を足す。実pB、pAと K*U≤2b+pA は SixOneOddBudgetD1/SixOneD1OddRoster の算術原稿。原稿が許す一つのロスターを採用する。pA≤2k+2 と K≥k を使う。
2. 検証済み odd_d1_balanced_bounds により、q≤ceil(pA/U) の各群は2q≤K及びq≤pA−q。剰余ラベル j%U と商 j/U の具体構成は SixOneD1ResidueGroups。群の外部点の選択は各局所評価だけに必要で、他群との排他を課さない。同時性は共通の変数上の式の積で証明する。
3. Cauchy 分母払いと核ゼロは厳格・独立済み。SixOneD1ClusterMinor では元の通常行 Y_j、微分行 Σ_h w_h/(u_h−u_j)·(v_h−v_j)·Y_h を同一ラベルで定義。局所評価だけ、Jの速度0、外部 q 点の速度1、JのYは前半、外部のYは後半の単位基底、余り0。I_q と Cauchy が対角になる。SixOneD1CommonMinor は同じY・速度変数で積をとり、非零Dの条件を保つ。D自身が実共通チャートで非零であることは別の義務。
4. 各群の第三ベクトルを異なる座標軸に置くと、第三座標の抽出で群係数を独立に復元できる。SixOneD1ThirdBlocks でこの直接和を形式化。
5. 自由な通常積の中軸因子は固定 U_i から、第三因子は同じ第三商への前像として選ぶ。選択先への全射は仮定でなく、実 P_g|U_i の構成と同じ所有者 H_i の可逆性で供給する必要がある。SixOneActualOrdinary143 は容量まで積を足す側であり、各投影の全射自体の証明ではない。
6. 実出口 grid_of_common_receiver_reduction に渡すのは共通η・ε・δの同じ列族。実B腕は hactual の一部。howner は ownerQ の核全体の被覆、hthird は epsActual O B P 0 による第三商の核の被覆、hR は O*R=B*W を同じ選択列で示し、hfactor は M ε のδ=0列の像を epsActual に一致させる。第1腕・所有者可逆チャート・全評価ラベルでのhR・同時ηリフトを別々の標点で証明してつないではならない。common-one 行の特殊化は局所存在用で、全受信先に同一ゲージを課さない。

検証記録がまだない草稿は無条件の局所定理や GridSpan の完成として扱わない。第4版は維持し、公式提出なし。
