# Central X.2 — 2033 再開記録
公式 cut / 無条件 GridSpan は今回のこの担当では未成立。同一物理 seed と主開集合を混同しない。旧 1818/1949 の paired 証拠はいずれも変更・再検証なし。

## 新規 paired（標準3公理）
- BudgetR4 / `RectangularH3.X2.x2_original_head_budget2033`: 元 (77) の head / Out / D⋆ 各次元条件。strict 5.100秒 2433776 KiB、独立15.981秒 2101516 KiB。sha256 は同ディレクトリ .accepted。
- GenericThin / `RectangularH3.X2.x2_cotype_generic_from_det_pivot2033`: 同じ原座標 (q₀ : Raw → ℂ) で source 行列式非零、NativePivotGuard のみから **Generic (cotypeNativeGuard1444 …)**。seed に NativeKernelCondition は要求せず、同じ raw ring の元の所有者 Y 小行列と ambient cotype 非零条件に強制する。strict5.744秒2469680 KiB、独立15.197秒2122484 KiB。
- JointYThinR2 / `RectangularH3.X2.x2_cotype_joint_y_seed2033`: source 行列式非零の元 raw (q₀) から、**一つの実 ambient 配置**上で全所有者の元ラベル y が単射の raw (t)。その t の source 行列そのもの、slope、third、anchor を q₀ と一致させる。別々の owner ambient を使わない。strict5.580秒2469320 KiB、独立16.240秒2118288 KiB。
- SourceThinR2 / `RectangularH3.X2.x2_physical_source_only2033`: 物理 W, W′ の元係数行列と D⋆ を使用。D⋆W′∩W=0、固定ラベル対応 e から、本物の cofactor source 行列式非零の raw owner assignment。Y や他所有者との共通配置を要求しない。strict5.249秒2435132 KiB、独立15.436秒2103784 KiB。

## 代替を取った重い元経路
From77R4 は strict22.067秒 exit124。それを BudgetR4 に分割した From77R5 は strict7.638秒3174184 KiB・公理監査6.790秒合格だが、独立17.067秒 exit124。元のオブジェクト・監査ログに手を加えず、固定した元ソース/オブジェクト/selector・6235件 first-match providers のハッシュを照合して root が一度だけ K-only 再試行（From77KRetry）。17.052秒913364 KiB exit124。From77R5 は独立未合格、採用不可。既合格 provider 同士の union 負荷と数学の不足は別。

## 薄い経路の正確な再開順
`SourceBasis` は原 W/W′ 上の元 basic lift と係数読み戻しから SourceOnly を消費（現在 pending）。
`JointPivot` は JointY を実消費し、同じ第三軸を維持した NativePivotGuard、source 非零を作る。そこに finite local witness family の全 literal g frames（仮定は単射のみ）も同じ SY に含める（現在 pending）。
`InitialSource` は SourceBasis に初期の星・零対角、e の実カード、元の g/p third pivot を実供給（SourceBasis 待ち）。
`GuardThin` はその上で新 GenericFromDetPivot を実消費（未受理）。`CapacityThin` は paired/single 原 bank 物理予算から W/W′ を供給（未受理）。REPLAY.sh に正確な dependency 位置。
元 (77) 全 chart 個別証人 x2_original77_common_guard1818 は引き続き paired だが generic 定理との直接合成は未受理。薄い経路はその巨大 olean を一切 import しない。

## H₀/Hall 物理接続
- 固定 k=2, a≥12 で j=i−1、g=i+2、p=g−1。i.Out = g.Next = U_{g+1}。二者を別の平面とみなせない。必要制約 `dim(U_g + J_i N) ≥ dim U_i`、正確に `rank(P_g J_i | N) ≥ m_i − m_g`。m_i≤m_g なら自明、差1時は balanced 二連和から N の余剰方向があるという hall lane の論証（未接続）。
- `OutComplete` / `OutNext` はその条件で Out を厳密に選び、`Out∩Ui=J_i(N)`、`Out+Ui=⊤` と `Out+Ug=⊤` を保持して元の kernel=N に戻す。未受理段階。
- `Ambient` は実 Ui をそのまま元 ambient 変数に符号化。 `ActiveLocal` は active i,j,g と s の実 donor の位置だけに固定 e の本物の係数源を要求し、残りの y の無関係な incidence を勝手に仮定せず、元 slope/third と g/p pivot だけをその位置に保存。
- `QuotAlign` は各実 receiver quotient P を同じ SY での native 正規化と同一核の線形同型で接続。 `YColumnAlign` / `YRank` は actual (78) 係数・全 basic third copies の絶対 rank をその座標変更で保存。未受理段階。
- 実 H₀ full-card と全 owner 飽和の **同じ raw 空間での独立した絶対 rank 証人**、共通 rank-open、Rado、物理全列 hRead はまだ必要。Generic のみから rank 仮定や物理 hRead を推論しない。

## 20:55 JST 更新・薄い実証人の前進（paired）
- QuotAlign / `RectangularH3.X2.x2_physical_projection_align2033`: 変更しない実 g bank に対し `ker P = range J` と物理 P の全射性、および固定 SY の pivot から、`E.toLinearMap.comp (actualNormalizedQuot0203 SY J h) = P`。strict5.535秒/2427832 KiB、独立15.370秒/2100136 KiB。同じ標点を別の射影で置換しないための rank 接続。
- SourceBasisR2 / `RectangularH3.X2.x2_physical_source_basis2033`: 実 W/W′ の basic-supported basis の readback から SourceOnly を実消費。元の e、p,wp,star、D⋆ の分母非零と交差0で source det を得る。
- JointPivotR2 / `RectangularH3.X2.x2_cotype_joint_pivot_seed2033`: 実 source q₀ の det と original zTop/slope を使い、同じ raw の全 y を JointY で満たす。選ばれた一つの SY がその seed の g bank と有限個の実 H₀/Hall g banks に共通。結果は source det と NativePivotGuard の同時成立を具体的な t で与える。独立16.375秒。
- InitialSourceR2 / `RectangularH3.X2.x2_initial_source_all2033`: W/W′・元の全次元条件から元 e、全 source determinant、全 slope、元の g/p third pivot の実 q₀ を構成。JointPivot の実入力。GuardThin はこの時点で queued。未受理の CapacityThin を先に消費しない。

## 薄い最終合成の資源診断と一つの raw 点だけを使う改訂
- GuardThin r1 の `x2_original77_thin_generic_guard2033` は strict5.635秒/2466372 KiB と監査4.355秒/2422424 KiBを合格、独立17.048秒/2127832 KiB exit124。unpaired、採用不可。同じオブジェクトは再走しない。
- GenericOneRawR2 / `x2_cotype_generic_from_same_seed2033` は source det・pivot と **全 y の実単射を同じ q₀** から取ることで、旧別々の実代入構成 `X2CotypeActualYWitnesses1949` import を削除。独立15.916秒/2119684 KiB、標準3公理。source499fcb14…、obj e2f3009e…。
- JointPivotR3 は旧、実際に証明済みだった hI を結論に残す具体的強化。GuardOneRaw はこの hI を GenericFromSameSeed へ直接供給するため別の実点選択を繰り返さない。最終合成未受理時点では Exact capacity と H₀ の Rank を主張しない。
- GuardOneRaw / CapacityOneRaw の selector は通常 Lean と leanchecker の自動 builtin 検索を利用し、同じ builtin path の重複のみを除去。削除前後の first-match 対応を完全一致確認し、選択 provider の SHA256 一覧を EQUAL-FIRST-MATCH-PROVIDERS.json に保存。標準ツールや資源上限は同じ。

### 実 H₀ 証人を同一 raw に入れる順序
1. i の実射影 Y_i と H₀ full-card または例外飽和を元マークで選ぶ。capacity seed の W をこの局所証人の W と等置しない。同じ raw slot 型・e に個別証人として読み戻す。
2. その Y_i で N を選び、S=J_iN の projected rank が m_i−m_g を満たす。同じ S で i.Out=g.Next を構成。i.Next=p は i の W を保持した別の元スロット、p の z pivot はここでの y の向きと分離する。
3. j は j.Next=Ui、j.Out=Ug の実核を元の同じ P_g と J_j から読む。full-card 側は既存 (78) proof が捨てた exact secondary pullback を再利用、飽和側は same_exceptional_frame の exact rank。
4. g は同じ g.Next と新しい g.Out に対する元の二交差を持つ任意の単射 J_g を選ぶ。ker P_g=Ug=range J_g。全 witness のこの J_g と真正 seed を含めて一つの SY を選択する。
5. x2_cotype_fixed_physical_owner1616 の各 active owner に原 x / 共通 e / 物理 frame、W,N と元 slope・z を直接渡す。inactive について不要な full-seven incidence を仮定しない。個々の絶対 rank から実多項式の非零性のみを取り、最終共通 t で Generic Guard と交差する。有限体上の同時存在や relative-rank 比較を使わない。

## 21:03 JST 停止位置
- Ambient / `RectangularH3.X2.x2_cotype_actual_ambient_read2033` paired: 実 Ui の原 ambient 評価の range を同一元変数で供給。obj946fc2ea…
- ActiveLocal / `RectangularH3.X2.x2_native_local_witness2033` paired: hOwner と既存 NativePivotGuard から active 全ラベルの donor, W, WP, WC, anchor をそのまま一つの t に入れる。全ラベル slope/speed/third/anchor は元のまま、g/p pivot も同一。inactive に無関係な incidence は要求しない。obj631ed8d5…
- JointPivotAllY R3 は strict/監査合格・独立17秒停止、未採用。
- LiteralPivot / `RectangularH3.X2.x2_literal_pivot_one_raw2033` paired: 既に構成済みの同じ物理 A の単射 g-bank と固定 SZ、元ラベル条件だけから SY 選択。finite Hall banks と同じ SY。旧JointPivotAllY を import せず、JointY を最終 consumer が一度だけ直接消費する。obj00f0833b…
- GuardOneRaw / `RectangularH3.X2.x2_original77_one_raw_generic_guard2033` は 21:02:57 -920 で root の最終単一検証キューへ。余計な builtin 重複の除去前後、6243件の first-match provider パス一致、SHA256 一覧を保存した。CapacityOneRaw は未投入。

## 最終受理 — GuardOneRaw
`RectangularH3.X2.x2_original77_one_raw_generic_guard2033` strict・独立・公理監査 **合格**。正確な全 Lean 型は `GuardOneRaw/X2OneRawPhysicalGeneric2033.lean` line 20ff。元の W/W′（basic-supported, W′≤W, D⋆W′∩W=0）、元 Next/Out の寸法・distinct/cotype、固定 star、元 g,p の eZ、有限個の単射な実 g-frame Y 等の条件下で、同じ元の raw 型の一つの e と SY を選ぶ。結論は
`Generic (cotypeNativeGuard1444 star e NB OB MB g p SY (cotypeOriginalThirdSplit1702 g p eZ) Pnext : (Raw → ℂ) → Prop) ∧ ∀ l, Function.Bijective (frameTop0203 SY (Y l))`。
source det・pivot・全実 Y の入力は同じ真正な t 上で実供給された。Generic を仮定に残していない。幾何条件・原ラベル支えは維持されており、capacity を無条件に落としていない。
- Strict6.232秒 2472420 KiB、named audit4.835秒 2421632 KiB、独立14.400秒 2129720 KiB、許容3公理のみ。selector queue0.197秒、外部待機0.008秒、保持25.609秒。
- Source SHA256 96b228473793e6755a67de2b53c871fda1858a1c5b367fdca598240124ba7018、olean SHA256 87256b3ac8a06a9fe27a89a8aa421df8d79fcbd6b74da3463edd979f9b9c915d。元 R5/GuardThin/JointPivotAllY の K 不合格ログを受理とは別に保存。正確な全 receipt は ACCEPTED-SHA256SUMS。
- CapacityOneRaw はソースを保存し未投入。次は実 roster の非空 star、paired/single と marked capacity を証明して供給。MassNative R4、GNext R3 の両 actual 証拠は Hall/root lane で paired。実 full-card H₀・全 owner 飽和の絶対 rank 証人と、同一 raw 上への実 admission、全物理列 hRead が未供給。無条件 GridSpan、公式残存域除外はなし。
