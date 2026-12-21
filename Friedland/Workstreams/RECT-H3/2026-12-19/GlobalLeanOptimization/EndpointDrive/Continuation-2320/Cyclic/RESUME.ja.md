# G29 23:20 継続 / P28: 原共通ガード・頭部・補償つき差商
基準507ce481057cbbc7cb896c6c7a3988204be386f1。既受理2258と60組を再走せず、旧時点1192保持。公式cut無し。厳格・独立受理の正本はVerified/SOURCESとlog/*.accepted。Pendingは非受理。

- CyclicRawVandermonde2320 / CyclicNativeRawGuard2320: 原608ラベルの共通RawYZ2320。Y_next全列＋任意の選択K_next列（47列）、Z_g＋Z_prev全列（75以下）のVandermonde先頭行minorは非零。Contact.generic_forall/andを同じ原Y/Z環で使用。各局所補完rankまで同じVandermonde点で成立するとはしていない。
- CyclicHeadSecant2320: 先行群の実headは元secantと同じD_u=etaProductで分母を払う。θ=0で D_u e_next⊗Y_i,j⊗Z_i,u。j=uは元第1腕、それ以外は元第2・第3腕の差。合法点では同じtangentMatrixのrange。η=0のD_u≠0は既存2258を消費。
- CyclicTensorHead2320 / CyclicHeadAssembly2320: tensor right-exactnessで2軸商核が二つのhead stripそのもの。全25行の核と同じ実射影全射から元写像の全射。単なる次元一致ではない。原seedθ=ε=η=0の Y-own⊗C / B⊗Z-own と Y-prev⊗Z-prevからY-own+Y-prevでB⊗Z-prevを埋める具体入力はCyclicRawSpan2320 / CyclicNativeHeadSpan2320を参照。未分割と初回分割はstrict22秒、独立未実施。
- CyclicCofactorRaw2320: A=[Y_next | Y_iの選択K_next列]、B=残りd_i列。[-adj(A)B·w ; det(A)w] の原Y_i係数と原Y_next相殺係数の物理47座標での和は零。式は環上で成立し、非零Aで真の商核をすべてパラメータ化。元ロスターへの具体接続はCyclicNativeCofactors2320。
- CyclicCompensatedPacket2320の実験ではなくLean定理：δ=θεと置く。元uの分母払いsecantに同じD_u倍の元Y_next相殺係数つきの実第3腕を足す。その腕は x_next⊗Y_next⊗Z_i,u であり、法外のe_next方向を仮定しない。原47座標でe_next頭部が消え、θ·補完項＋δ·相殺腕変化を合法なθで割った後でも多項式。ε=θ=η=0で補完項を保持。CyclicCompensatedRaw2320はその多項式評価・η0の定理を担当。旧(55)、τ/ρ、152周期、1192テープは未使用。

未供給：実60組の予約・補完標点・Q_g座標指定から同じ原Y/Zの全25局所rank非零（逆巡回の初期・最終ステップ含む）。各受信先の別の証人をそのまま一配置とはみなさない。原共通raw環の多項式minorへ分母払いし、同じ原cofactorで seed の補完packetを読み戻す。元通常腕・上記の頭部と補償packetを同じ全列Mへ実際に結合し、CyclicGridFromNativeHead2320の型のhY/hOwn/hPrev/hTail/hcolを埋め、既受理cyclic_grid_of_cleared_columns2258に渡す。ここまでのguard/head/packetの受理だけでGridSpanや公式除外は主張しない。

## 23:32確定
CyclicNativeCofactors2320 の native_cofactor_relation2320 / native_pivot_injective2320、CyclicCompensatedRaw2320 の eval_compensated_tail2320 / compensated_tail_seed_receiver2320 まで両相受理。共通rawguard、頭部、native補償、組内読戻しが正確な定理になった。CyclicProjectedFullSpark2320 の原商への特殊化は convert の型クラス差を修正したソースのみで、厳格・独立未実施。この分岐の過去の厳格ログは修正前。CyclicRawSpan2320とNativeHeadSpanは最初のspan供給を分割後も時間上限、別途局所の薄いrank証明で切り直す。CyclicGridFromNativeHead2320はソースのみ。残りは上記の通り。
