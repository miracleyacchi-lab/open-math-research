# Central X.2 — 2113 継続
旧 GuardOneRaw や R5 の再走なし。公式 GridSpan / cut はこの担当ではまだない。

## 実合格
- CapacityOneRaw (obj 58f80fdaf58fe412b82063aaf12c82c3b4a4090c91cba5b4fa26e6c65703ca), theorem RectangularH3.X2.x2_capacity_one_raw_generic_guard2033. 各元ラベルの single≤d, 2*d−single≤card basic, d−single≤out head capacity と元の cotype/third guard 条件から、同一元ラベル上の W/W′ と正確な次元を作り、存在 e,SY、真正 Generic cotypeNativeGuard、有効な Hall g-frame に全て共通の top split を一度に供給した。strict5.820秒/2453988KiB、監査4.704秒、独立13.463秒/2117996KiB。標準3公理。
- OutComplete / OutNextR2: 指定物理 Ui,Ug, P.ker=Ug, 真の i の X,Y=P∘X と元係数 N と rank(P|X(N))≥dim Ui−dim Ug から、同じ Out を i.Out=g.Next として構成。Out の元核=N、同じ Out と Ui/Ug の span は双方全域。obj 60c9c627…。
- NativeLocalZ: 同じ x と活性支え上における全元列と、g/p の used z frame 等号。p の y を不要に仮定しない。obj ce7ca4…
- NormalizedSupport: 固定 SY/SZ、二つの実 pivot frame 等号、i/j の物理列、選択 s の元 basic y を消費し、絶対 normalizedFullFree 行列全体の等号。
- OwnerSlots: 旧 (77) の局所 w/wp/wc と同一 x の固定物理 Next/Out kernel から、本物の原 raw slot の det/target/w/wp/wc/slope/speed/z/anchor 読み戻し（物理行を置換しない）。obj0cab8324…
- YColumnAlignR3: 物理 receiver quotient の座標同型を、(78) の通常・一次・二次差分列に実適用する係数等号。objfc13f93…

- NativeRankR3: RectangularH3.X2.x2_native_rank_from_active_slots2113。元の同じ raw/e/SY/SZ で、真正支えを入れた絶対 rank が nativeProfileMatrix の polynomial pullback の実評価で読める。obj 640b12b4…。

## 最終への現在の依存
- Plain H₀ は hall lane の short_on_original_owner / actual MassNative / GNext から、同じ primary Y→Next/Out→同じ secondary j の実 projection/frame→絶対 full-card が残る。
- Aug は 受理済み AugmentedYR5（同じ exceptional D′ を固定したまま onto 実 Y と saturation を先に供給）→ 受理済み ProjectedOutR2（Y の後に同じ物理 N と Out を選ぶ）→ AugPhysical → 受理済み ExceptionalOnto と staged AugPair。最後の合成 Incidence と絶対 span/rank には AugRank を使う。未受理分は source/log と明確に区別。
- 受理済み NativeRankR3 は actual active slots → 同一 raw の native profile numerator の絶対 rank の witness（旧 absent modules 不使用）。r2 は DecidableEq 節変数 lint のみ。EligibleProfile は hInv 搬送に対する受理済みの薄い旧 source 修正（旧 X2ConstrainedRawProfile0245 は unbuilt）。
- 固定 Ug/g.Next 上の g frame は FreshReceiverOut / ReceiverTarget / LocalAmbient の実データで先行を準備。NativePhysicalRank は paired quotient alignment を全 literal rank へ利用する段階。HallRankEnvelope は実絶対 rank witnesses の有限交差を同じ chart の Generic Guard + eligible covariance と一体で実消費する。
- 未証明: 上記全 actual input が同じ元 raw/e/SY/SZ に入った absolute H₀/各 owner witness を数え上げから実供給。そこから literal Hall 不等式/Rado と、元接行列の全列 hRead。count covariance だけでは Hall ランク証人にならない。


## 受理計測（個別純時間・ピーク KiB）
| Stage | Strict | 公理監査 | 独立 K |
|---|---|---|---|
| AugRank | 5.083s / 2425836 | 4.196s / 2396832 | 15.998s / 2101820 |
| AugmentedYR5 | 4.761s / 2432976 | 4.471s / 2397832 | 15.954s / 2102708 |
| CapacityOneRaw | 5.820s / 2453988 | 4.704s / 2413296 | 13.463s / 2117996 |
| EligibleProfile | 4.760s / 2442400 | 4.364s / 2403728 | 14.830s / 2108080 |
| ExceptionalOntoR3 | 5.443s / 2307796 | 4.111s / 2267368 | 15.554s / 1978724 |
| MassGuardBanksR4 | 5.655s / 2431340 | 4.253s / 2397976 | 15.986s / 2103068 |
| MassGuardCanonR5 | 8.750s / 2500708 | 5.384s / 2423808 | 14.381s / 2133708 |
| NativeLocalZ | 6.663s / 2457076 | 4.790s / 2392556 | 15.108s / 2101324 |
| NativeRankR3 | 5.950s / 2455880 | 4.611s / 2407676 | 15.473s / 2112556 |
| NormalizedSupport | 4.917s / 2419308 | 4.213s / 2388532 | 14.977s / 2093364 |
| OutComplete | 4.972s / 2298972 | 4.236s / 2259064 | 16.037s / 1969676 |
| OutNextR2 | 5.024s / 2303120 | 4.128s / 2267840 | 15.108s / 1978020 |
| OwnerSlots | 5.499s / 2439664 | 4.619s / 2398640 | 16.262s / 2103456 |
| ProjectedOutR2 | 5.094s / 2302248 | 4.263s / 2268112 | 16.311s / 1978680 |
| YColumnAlignR3 | 4.603s / 2421024 | 4.177s / 2387988 | 15.170s / 2092752 |
| YRankR3 | 4.749s / 2431920 | 4.702s / 2397472 | 15.963s / 2102376 |

## 物理 stripe 基底の整合性
CapacityOneRaw は一般の paired/single 基底の seed を使う。これは局所の shared-anchor MassNative の W と同一ではない。Generic の最終型そのものは W の値を固定せず、owner slot の raw 座標として W を許すが、同じ e/SY/SZ と元ラベルを明示して局所物理標点を入れなければ異なる witness を混用できない。
直接経路の未受理候補 MassGuardBanks/X2NativeMassGuardBanks2113.lean は exact MassNative の a,b,N に対し support、W′≤W、rank d,d−r、markedPhysicalDiagonal の Disjoint を供給する。続く MassGuardOneRaw/X2NativeMassOneRaw2113.lean は全 owner で同じ質量零 stripe を選び、これを既受理 x2_original77_one_raw_generic_guard2033 に直接渡す。余分に必要な厳密基本容量 d < card B は元 MassNative の必要入力。局所物理 rank と元接行列 hRead は別義務のまま。

## H₀/Hall の残存入力（Generic とは別）
- hOut: 既受理 OutNextR2 は一つの固定 Y=P∘X で rank(N.map Y)≥dim Ui−dim Ug を要求する。正の差（差1）の場合、既受理 GNext の mOut>dim S₀ と dim S₀<dim receiver を元ラベルの隣接二和・欠損容量から実供給する必要がある。g.Next=i.Out の同一性と g の fresh outgoing 補完を保持する。
- h0: 空 roster の本来の (78) 元 H₀ 列が full-card。aug saturation から推論しない。i の短い physical leading と j の literal regular/star 全次元・保持列、同じ Pg、実 subspace と quotient の読戻しを使う。
- Hall: 指定された各同一元ラベル owner subset の絶対 augmented rank を同じ polynomial origin 上で別々に非零化し、Generic guard・eligible covariance と有限積で交差させる。それぞれの witness が元 raw e/SY/SZ に入っている必要がある。別 raw の rank を数の一致で移送しない。
- hRead: 同一点の Hall 選択後、選んだ普通/一次/二次差分列を、元のラベル・傾き・速度・第三因子を保つ本当の摂動接行列へ一括して戻す。列毎の local coefficient 等号だけから全係数/pivot/非零判定を推論しない。
- EligibleProfile は paired obj ee238bc0…。証明済みなのは元実 chart における eligible owner counts の不変性で、H₀ 全列独立や全 Hall rank の絶対 witness までは与えない。
- 全 owner の星引数 star : ∀u,Q u⊕T u と d < card B の適用域は元短い枝の区分から確認する必要がある。extra が空の owner には実在しない星ラベルを仮定せず、starless 分岐または元定義に沿う別枝を使う。

## MassOneRaw import 実測
MassGuardBanksR4 は paired（obj 9d6f39d0dd976627f64445a7c95d312d81c5e8b1de56c17ad7c155b9725a23cf）。同一の anchored MassNative W,W′,N に対し必要な元支え・rank・transversality を供給。MassGuardOneRaw r1 は古い transitive guard module が見つからず strict 前に停止。r2 は既受理 Capacity の provider を正確に補ったところ、X2JointSource770245 と X2CommonOutgoing77_0330 の重複宣言 actual_77_rank_from_fixed_kernel_0245._proof_1_1 により import 自体が失敗（型・数学の失敗ではない）。MassGuardCanon r3 は一回の bounded 代替で、既受理元オブジェクトを変更せず、実 anchoring を同じ型の既受理 canonical select_outgoing_kernel_77_0245 のみに依存させて新しい最終定理を検査する。
Canon r3 は canonical guard の別の必須 module X2JointFrameAvoidance0245 の provider 不足で停止。r4 は受理済み ExceptionalBasic provider のみ追加し import 衝突を解消、実装の唯一のエラーは既存 import 集合で Infinite ℂ が自動探索できなかったこと。r5 は既受理 GuardOneRaw と同じ自然数埋込による標準証明を局所供給。追加公理・制限変更なし。

Canon r5 厳格・独立 paired。正式名 RectangularH3.X2.x2_mass_one_raw_generic_guard2113。src 856e2d9363a2c84e5bf445a408bbf29ca2e6b567242f2dca908befbd3b75aa37、obj 67d9c1457421b272b013e1e91869f7ee42fef141362389900f943ae36897855d。全 owner の元 d/r/o budget の下で真の anchored basic W/W′ と実 (77) N を選び、同じ銀行データから一つの raw e/SY/SZ と Generic NativeGuard + 有限の元 g-frame witness すべての top bijectivity を構成。無条件 GridSpan・公式切断はなし。条件が成立する marked 枝内での Generic 原核入場までで、上記 hOut/h0/Hall/hRead は未供給。
