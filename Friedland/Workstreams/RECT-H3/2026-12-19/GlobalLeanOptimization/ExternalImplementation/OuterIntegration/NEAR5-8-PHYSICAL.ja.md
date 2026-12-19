# OUTER near5–8: 同じ四所有者配置の実行監査

固定参照: research checkout d367950139538e540e52769a5f49dd9bf3ef0db7、2026-12-16/exact-contact-flags-and-additive-band/NEAR_DIAGONAL.md と 2026-12-16/affine-fiber-and-split-global-ranks/SPLIT_GLOBAL.md §§2–3,6。既存 `outer_near5_8_rounding` はそのまま。近側の元配達は full h→h+1, partial h→h+3。旧 `PacketStar` の h→h+1,h+2 は代用不可。各 g に partial h=g−3 が1つ、full incoming g−1 が1つ。partial h の full destination h+1=g−2 は receiver g の full incoming と別物。

## 該当 row と A₀ の選び方
独立な middle basis y_{j,l} の span を U_j、所有の商を P_j:B→B/U_j とする。z_{g,l}, z_{g−1,l} を合わせた第三軸部分空間 Z₀ を独立に選ぶ。この受け手の local zero-order row span は B⊗Z₀ + U_g⊗C。B、C の基底をこれらの所有・full ラベルに合わせて延長し、A₀ の真の独立行として B-basis×Z₀-basis と U_g-basis×complement-basis を取る。前者は自身の腕と g−1 の actual full rows、後者は g の所有腕で得る。残る座標は (B/U_g)⊗(C/Z₀)（寸法 K_g ℓ）。A₀ による消去・同一 P frame は既存 OuterActualKernelFrame, OuterNearReceiverClear56, OuterNearReceiverPivots57 を使う。受け手ごとの別 witness は実パラメータ共通族上の非零多項式としてだけ交差させる。

`OuterNearPhysicalRows.lean` は真正な full h→h+1 の行、及び `Σ w_j y_{h,j}+Σ u_j y_{h+1,j}=0` の消去から、真正な partial h→h+3 の有向差分行
[ e_{h+3}\otimes \left(\sum_j w_j \frac{v_j-v_i}{s_j-s_i}y_{h,j}\right)\otimes z_{h,i} ]
を同じ `transfer` に取り出す。対角は 0/0=0 であり、ordinary row を独立に残す。ここで u は実 +1 所有列の係数で、抽象的に置いた別の原点ではない。形式化済みかは同名の strict/kernel ログ参照。この部品は local rank 仮定を不要にするものではない。

## Narrow 特殊 bin を使わない実 no-left の数学的候補
固定 g、唯一の partial source h で M=M_h、d=M−K_{h+1}、K=K_g、ℓ=c−M_g−M_{g−1}。元の予算から Kℓ≤R−M_g−M_{g−1}+Md。t=5…8, b≥400a では D+y=(t+y)/2≥3 から ℓ≥a−1≥24。d≤6、K≥M−6、M≥5000。m' = ceil(M/ℓ) とすれば (d+1)m'+d≤M、(d+1)m'≤K。

z_i の残余第三方向を ℓ 個の座標に分け、各 group S のサイズ s≤m'。まず一つの S の非零小行列を証明する。各 r=1…d に S 外の互いに素な s+1 個の label を選び、s個を j(r,i), i∈S、残りを anchor とする。真の zero-sum w_r を各 j(r,i) に1、anchorに −s と置く。v_i=0 for i∈S、v_j=1 outside S。固定相異なる t_i を S に置き、t_{j(r,i)}=t_i+c_r ε（c_r は相異なる非零数）、anchor と余りの label の t は基点 t_i と異なる相異なる定数。ε≠0 の有限除外を避ければ slopes は相異なる。実差分行 r,i を c_r ε 倍すると、ε→0 で j(r,i) の単一座標行へ収束する。他の i' 寄りの分母は非零定数に収束し、anchor も同様。ordinary e_i は 差分行の支持と重ならない。したがって一つの S 内の (d+1)s 行の非零小行列がある。これは既存の limit_inj 型（または単純連続性）で実の非零点に戻せる。

Y=P_g|U_h を自由に選ぶ。s(d+1)≤K なので上記選択ベクトルを保持できる。全 S の条件は同じ affine t,v,W,Y 上の非零多項式（分母を払う）で、同一 witness を要求しないで積を取れる。W は zero-sum 基底 d 行: 単独 S で rank d の証人を構成済み。W を得たあと P_{h+1}|U_h:H:F^M→F^{K_{h+1}} を一行目 ones・ker=W となるよう選び、P_g|U_h=Y とともに ambient B に延長する。H の各 H e_i は非零なので、真の normalized full kernel at i は W の i 座標削除と一致する。この一局所設定に固定基底 G50B の安定化群や一般 vertical dominance は不要。

この partial donor の実 rows M(d+1) 本が残余商で独立。残る全 exterior は ordinary-only、P_g|U_j の全射は mixed M_j≥K のため各 j で非空 open。全ての A₀, partial 非零条件と同じ共通 invertible-frame chart で交わる。残った第三ベクトル・基底列は、P_j を固定してもその owner basis 内で自由に動き、残余空間の通常 decomposable rows を一つずつ供給できる。紙の予算不等式が足りる。取った満階数集合のみに対し corrected rows に左関係なし。余った行まで独立という主張はしない。

## 未検証箇所
1. 直上の slope-collision rank witness を Lean の同じ実 `rows` の小行列に組み込む。
2. common chart の補正を実 A₀,D,u,A₁,P に読み戻す（原行に定義されていない任意行列に置き換えない）。
3. 実 receiver ごとの left-relation test の満階数選択＋全 g の共通 open＋既存 GridSpan の出口。これは今回の数学的候補、全域Lean証明は未完。
