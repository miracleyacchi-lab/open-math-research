# 18:58 中央 X.2: 原 raw の principal open

1818 の同一物理 Guard 一点は再検証せず凍結した。受理オブジェクトは
`h3-common-1818/KRetryExact/X2Original77CommonGuard1818.olean`、
SHA256 `b00b6ca509b3f1b0a6f1bb5274cfa589744d6d9294999a36450632e57f2c6466`。
一点存在から Generic は推論しない。

本回の出口は `RectangularH3.X2.x2_original77_generic_guard1858`:
元(77)の shape/cotype/実係数空間から、全ラベルと固定 e/SY/SZ/Pnext を保持した
`Generic (cotypeNativeGuard1444 star e NB OB MB g p SY SZ Pnext)` を返す。
GridSpan / Hall の全非零小行列 / h0 / hRead の閉鎖ではない。

## 証明の実依存
- `Pullback/X2CotypePrincipalPhysicalTest1521.lean`: **Strict・独立受理**。
  同じ raw origin 上で native pivot と全 owner source determinant を単一式にする。
  strict 5.721s, 2,435,416 KiB、K 15.805s, 2,103,284 KiB。標準3公理。
- `Poly`, `Origin`, `SourcePoly`: 実 cofactor frame と source の評価読戻し。
  原 raw の係数以外の独立変数を追加しない。
- `SeedRank`, `Seed`: 一点 seed を構成した同じ (77) payload を消費し、
  既に証明済みの Next/Out 核の交わりがゼロである事実から各 owner の実 Y 単射を回収する。
  既受理の同一 Guard 点の定理は変更しない。
- `RankDimR2`, `OwnerRangeR2`, `KernelOnOpen`, `PhysicalKernel`:
  文字通りに実 J の像が元の Owner の像に入り、両者の次元等式と
  対 cotype から Next との交差次元を強制する。source determinant が選択 W の独立性を与える。
  Pnext を多項式と仮定せず、既受理の実 quotient が ambient rank-open 上で持つ
  kernel を利用する。
- `JointOpen`, `GenericGuard`, `OriginalGeneric`: 全実 Y 小行列、
  既受理の ambient cotype 多項式の Sum.inl 引戻し、元の native pivot/source を
  同一 raw 環の有限積で合わせる。独立未検証の間は完成と数えない。

旧 `Kernel/X2CotypeOwnerKernelRead1521` は次元を仮定するため
`KernelOnOpen` に統合し、ticket を停止。OwnerRange r1 は
`id` の曖昧性、RankDim r1 は不要な未配置 Nonsingular import。
修正は r2 に限定し、旧ログを保存。

真に残る (77) 入力は元ラベル上の W の basic 支持と必要正確次元、WP⊆W、
WP の Out 容量、Ds WP と W および D0 W の二つの横断。
W の3容量は pair/triple 不等式と D0/Ds の単射で導出する。
全 Hall 幾何の witness は別途、同じ e と固定保護 pivot で読めることが必要。

## 追加受理・新 API
- `OwnerRangeR2/x2_cotype_owner_frame_range1858`: strict 5.755s,
  2,360,476 KiB、K16.317s, 2,036,408 KiB。実 Y 像の元 Ui への包含。
- `RankDimR2/x2_cotype_native_rank_dim1858`: strict4.991s,
  2,358,700 KiB、K15.616s, 2,037,796 KiB。元 Ui と実 J の全像を次元で同定し、
  元 next との交差次元を強制。いずれも標準3公理。
- 親担当で `h3-root-1858/CentralPair/X2PhysicalPairBanksR21858` 受理。
  原二傾斜ペアから、実ラベル内で W/W′ の支持・正確次元と二つの横断を得た。
  `RosterGeneric/X2CotypeCapacityGenericGuard1858.lean` はこの定理を
  元の slope と star で消費する最終 specialization。実入力は
  `single≤d`, `2*d−single≤#Basic`, `d−single≤o` と元 cotype/label/third。
  これ自体は Generic 本体の両検証後にのみ投入する。

- `SeedRank/x2_cotype_seed_frame_injective1858` Strict5.555s/2,422,644 KiB、
  K16.291s/2,100,000 KiB 合格（標準3公理）。同じ物理 Y の二つの核が
  既証明の W/O で交わりゼロなら Y 単射。原 seed の rank 追加 consumer を投入。
- `KernelOnOpen` r1 は span(set-range) と map(span) の最後の集合等号で
  `Set.range_comp` が lambda 入力に一致しなかった。r2 は元ラベルの同じ生成元を
  直接往復し、数学仮定や行列を変えない。

- `Poly/x2_cotype_full_polynomial_frame_read1444` Strict5.848s/2,364,648 KiB、
  K15.241s/2,037,360 KiB 合格。実元座標の cofactor 行列を多項式評価で読戻した。
- `KernelOnOpenR2/x2_cotype_owner_kernel_rank_open1858` Strict5.297s/2,440,096 KiB、
  K16.340s/2,102,576 KiB 合格。実 J、選択 W、実帰属・実階数、実隣接商から核の等号。
- `Seed` の rank 付き原 seed は Strict8.680s/3,227,756 KiB、監査6.857sで合格。
  K17.084sで終了124、同一物・同一6216 first-match providerの許可済み一回のみの再試行も
  17.076s終了124。両方保存、受理ではない。未使用の site/y/v/base x 出力を除き
  同一点での Guard と全 owner rank のみ返す `SeedThin` を別途投入した。
- `Origin` r1 の失敗は eval_X の引数数と、行列 map 中の rename の明示的読戻し不足。
  r2 は任意の ambient bank について rename/eval の行列等式を先に証明し、literal slope
  読戻しと分離。元 raw ring や source/target 定義は変更しない。

## 終端境界（19:27 JST 時点）
- **受理** `OriginR4/RectangularH3.X2.x2_cotype_native_origin_read1444`:
  `(fun i => eval t (x2CotypeNativeOrigin1444 star e Next Out Own i)) =
  x2CotypeNativeChart1444 star e (fun x u => (Next u).map (eval x))
  (fun x u => (Out u).map (eval x)) (fun x u => (Own u).map (eval x)) t`。
  Strict 6.757s / 2,451,640 KiB、監査4.600s、独立16.756s / 2,106,328 KiB、標準3公理。
- **厳格・公理監査のみ** `PhysicalKernelR3/x2_cotype_chart_physical_kernel1858`。
  入力は同じ ambient x での各 owner 列単射、対 Next/Out の全空間和、同じ source det、
  同じ実 nativeFullY 単射。出力は同じ物理隣接商 `NativeKernelCondition0203 Rec Pnext`。
  Strict6.223s / 2,455,332 KiB、監査5.366s / 2,410,116 KiB。
  独立17.122s / 683,596 KiB exit124。再試行なし。局所版 `KernelOnOpenR2` は独立受理済み。
- **厳格・公理監査のみ** `SeedThin/x2_original77_common_rank_seed1858`。
  要求された同じ Guard と全 owner の実Y単射だけを残した。
  Strict8.510s / 3,222,696 KiB、監査6.127s / 3,159,728 KiB、独立17.055s /
  951,992 KiB exit124。再試行なし。元の 1818 Guard 一点の受理はそのまま。
- SourcePoly determinant の正確な読戻しは `SourcePolyR4` の後続結果を参照。
  r1（lambda の Matrix 型）, r2（型未確定の change）, r3（simp 時に zero-extension Matrix を
  展開し過ぎ）を区別し、raw が変わらない r4 では型付き hW / hd とブロック等式だけを使う。

## 新しい幾何を重複しない次の最短経路
実 owner u ごとに literal polynomial `Y_u(i,l) := origin (.y u l i)` を用いる。
必要なものは `∃ t_u, Function.Injective ((Y_u.map (eval t_u)).mulVec)`。
各 t_u は同じ raw 変数空間上にあれば別々でよく、既受理1818の Guard 一点と同じ
t を強制する必要はない。次の直接ルートなら Seed の大きい再合成を避けられる:
1. 1818 の実 source-determinant を持つ raw slots と同じ固定 e/SY/SZ を選ぶ。
2. 既受理 cotype ambient open 上で、Next/Out の同一 Ui 内交差の次元と互いの
   直和を原物理行列から読む。
3. 共通 Ui のその二交差の基底と補空間を選び、行列列を実 polynomial generator
   banks の係数へ逆像を取る。source slots は一切置換せず、target slots のみ設定。
4. 適合基底 T の列単射と det S≠0から T adj(S) の単射を供給する。
   各 Y_u の非零小行列と native-pivot/source-det/ambient cotype の非零積に
   `Generic.and` / `generic_forall` を使う。真正 Pnext ker は上記 physical kernel
   theorem が開条件上で強制する。1点存在をそのまま Generic にはしない。

## Hall への受渡し
`native_constrained_chart_profile0245` の `origin` の literal eval は今回受理済み、
既受理 `x2_cotype_native_hInv1444` の同一 raw ラベル置換も保存。未供給は
最終的な `hG : Generic Guard` と、同一 fixed e/SY/SZ への全 Hall ランク証人の
admission（各 witness の Y/Z・固定 g/p 座標・原ラベルの一致）。
一般カウント型だけでは H₀ の元行列 rank を得ない。実 `h0/hRead` は H₀ の同一
normalized 座標および η/θ/δ 非零点で、
`eval t (Mcol i c) = eval t (dcol c) * L t i c` を全原列について供給するもの。
局所分子読戻しを全列同時読戻しとは数えない。GridSpan および公式切断はなし。
- **受理更新 19:27:26** `SourcePolyR4/x2_cotype_owner_source_poly_read1858`:
  `(cotypeOwnerSourcePoly1858 v star e).map (eval t) =
    cotypeOwnerSource1444 (eval t ∘ v) star e`。
  Strict5.556s / 2,366,516 KiB、監査4.742s、独立16.163s / 2,038,040 KiB、
  標準3公理。source det の評価はこの行列等号と既受理 map_det 消費で供給できる。
  JointOpen を最後に投入。Generic 本体は PhysicalKernel の K 受理を待つため未投入。
