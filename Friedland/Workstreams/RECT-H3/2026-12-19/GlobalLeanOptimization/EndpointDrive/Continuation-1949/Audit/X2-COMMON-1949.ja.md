# X.2 / 19:49 継続: 同じ raw の実 Y 階数 witness

1858 の受理（実 native origin / 実 source-det / 局所 kernel equality）と
1818 の実 Guard 一点を凍結。17 秒で止まった旧 rank seed・旧 chart kernel の
同一オブジェクト再試行は行わない。

新ルートは Guard seed に実 Y 全単射を添付して再構成しない。固定 e・同じ source
slot の非零 det を 1818 の実一点から取り出し、owner ごとに同じ変数空間上で別評価
を選ぶ。既受理の ambient cotype open を評価し、元 Ui 内の Next∩Ui / Out∩Ui の
正確な次元と直和から両者の基底と補完を選ぶ。評価済みの実 generator bank の線形像へ
その列を戻し、元の target slot のみを書き換える。literal cofactor 積 T adj(S) の
単射を供給し、同じ origin の Y 小行列多項式へ読み戻す。全 owner の有限積と
ambient/pivot/source-det の積で選んだ実点で、真の Pnext の kernel を強制する。

必要な配線:
- Adapt → Intersect: 実 owner 内の両交差に適合する列基底、その ambient への読戻し。
- Frame: 元 target slot のみを変更して、source det を保持した T adj(S) の単射。
- Banks: 同一点の元 Ui・両交差・実 Pnext の kernel と次元。
- ActualY: ∀u, ∃ t : Raw→ℂ, Injective (nativeFullY0203 ((decodeNative... t).donor u))。
- Joint: 実 pivot/source-det と、別点でよい実 Y witness を同一 raw で Generic にする。
- Physical: Banks＋既受理の局所 rank-open kernel を合成。旧独立 timeout の replay ではない。
- Generic → From77 → Capacity: 真の Generic Guard に取り込み、旧一点を消費。
  Capacity は元 paired/single capacity から W/W′ を供給し、別 chart を作らない。

初期 enqueue は上記の依存閉包の葉だけ。未受理の source を Generic と数えない。
Hall 全 rank / 旧 H0 / 全列 hRead / GridSpan / 公式切断は別義務。

## 20:05 接続済み
- Banks / x2_cotype_actual_banks1949: Strict4.709秒、独立15.066秒。
- AdaptR2 / x2_cotype_adapted_target1949: Strict5.134秒、独立16.014秒。
- PhysicalR2 / x2_cotype_chart_physical_kernel1949: Strict5.832秒、独立15.715秒。
  実 x での全 owner rank、対 cotype と source det と実 Y 列単射から、同じ Pnext での
  NativeKernelCondition0203 を供給。1858 strict-only の aggregate を再走せず、
  Banks を独立検証した後の新 root。
- JointR2 は同一 raw の別点方式で Strict5.553秒、独立17.042秒/732076 KiB 終了124。
  再試行なし。実 Y-origin のみの YOpen と実 source/pivot のみの PivotSourceOpen
  に分けた。残りは同じ型の有限積を直接 consume。
- PivotSourceOpen / x2_cotype_native_pivot_source_open1949: Strict6.008秒、
  独立15.593秒、標準3公理。元の actual seed の native pivot と全 owner source
  determinant だけを正確な同一 origin の principal open にした。独立 Y rank
  witnesses との積はまだ出口で消費していない。
- FrameR3 / x2_cotype_owner_rank_target1949: Strict5.626秒、独立15.600秒、標準3公理。
  与えた独立な元列を Next/Out/Own の値域から取る三係数行列だけで実現。source と全
  保護スロットをそのままにして、元 raw cofactor frame の実 Y 列単射を得る。
  まだその入力列を全 owner の同一 raw chart へ供給する本体 ActualY の受理ではない。
- IntersectR2 / x2_cotype_target_intersection1949：Strict4.660秒、独立15.093秒。
  同じ実 Ui の Next/Out 交差の次元と直和から、元 ambient での基底列の所属を証明。
- YOpenR2 / x2_cotype_native_y_open1949：Strict5.005秒、独立15.791秒。
  各 owner ごとの別評価を同じ raw の Y 多項式の有限積へ。実際の入力は次行の theorem。
- ActualYR2 / x2_cotype_actual_y_witnesses1949：Strict6.042秒（2,459,976 KiB）、
  独立15.679秒（2,116,164 KiB）、標準3公理。実 raw seed の source det、固定 e、元
  cotype の計数と pair/triple 条件から、全 owner u について一つずつ同じ raw 空間の
  実評価 t_u で nativeFullY 全列単射。S/元ラベルを保持し、実交差基底の target 係数だけ
  を変える。1818 の受理点と t_u が同一だとは主張しない。最終同時点は非零積から選ぶ。
- Generic r1 は結論の WC 型引数が未指定（入力 q₀ では型確定、結論は明示が必要）。
  r2 は同じ元 C を明示。型の内容・仮定の強さは変更しない。

## 真の Generic Guard 合格
GenericR2 / RectangularH3.X2.x2_cotype_generic_guard1949:
固定 raw cotype chart, literal star / e / SY / SZ / Pnext, 元の型・正確な二つの
交差列数・ambient pair/triple 条件の下、
cotypeNativeGuard1444 (WC:=C) star e NB OB MB g p SY SZ Pnext q₀ →
Generic (cotypeNativeGuard1444 (WC:=C) star e NB OB MB g p SY SZ Pnext)。
Strict6.220s (2,467,908 KiB), 公理監査4.721s, 独立16.035s (2,122,924 KiB)、
標準3公理。各 owner の実 Y は別評価を許すが、最終の積は一つの raw 環で共通。
実 ambient quotient の kernel も真に供給。前回の独立未受理 rank seed を使わない。

上記の唯一の局所 seed 入力を、受理済み1818の元(77)構成から供給する確定型の
From77 を投入済み。Capacity はその受理後だけ投入し、B の paired/single 不等式
から実 W/W′ を供給する。Hall の物理 witness admission（H₀、saturation、
全列 hRead）・GridSpan・公式残存枝の切断は今回の Generic Guard から自動的には
従わず、未受理。

## H₀／Hall の次の必要入力
1. Generic 本体は Q⊕T の原 star を全 owner に持ち、固定された元 e と第三 split、および
   原の第二 split SY の同じ chart についてのみ主張する。元 cotype の形・容量を捨てない。
   (78) の正しい物理 H₀ と exceptional fibre の rank witnesses を元ラベル・同じ owner
   Ui と共通 P に読戻すことが次の実義務。count-only generic rank から必要な下界を
   推論しない。
2. 受理済み actual_witness_top_split1858 は、注入性が証明された有限 roster の
   全 literal top banks を同時に pivot bijective とする SY を選べる。最終 seed も
   その roster に入れる。既存の e・raw origin・SY/SZ を取り違えず、同じ原点の
   guard の nativePivot 部分だけを新しい共通 split で確認する。SY を任意に変えて
   既存の rank witness を自動承認しない。
3. native_constrained_chart_profile0245 には OriginR4 による literal polynomial eval、
   受理済み native hInv、今回の Generic Guard と guard 内の hPhys を供給できる形に
   なった。実 rank witness の全 admission、および H₀/saturation と各 owner の
   最終 Hall 基本列・未使用列の exact budgets は別に供給する。
4. 元接行列へは受理済み局所分子等式を、実 A/B/correction と同じ三パラメータ上の
   全原列の hRead（係数 dcol を含む）に結合する。局所 eta 証明、full Guard,
   Hall 実選択、無条件 GridSpan、公式根の切断は異なる段階。

## 原 (77) 最終消費の検証状態
From77 は既受理 1818 の actual singleton を引数として本当に呼ぶソース。
r1 の ∃ 区切り、r2 の Out 個数式の閉括弧を修正。r3 は Strict の型インスタンス探索で
元の slope lemma の B が未確定だった。From77R4 で原 B/Q/T を明示した実修正を保存。
これは GenericR2 本体または ActualYR2 の失敗ではない。最後の From77R4/Capacity の
独立受理を確認するまで、それらは原入力からの公式型として未受理。
- 今回の確定終了点: GenericR2・ActualYR2 を含む9モジュールの四点 receipt を
  ACCEPTED-SHA256SUMS で再照合した。From77R4 は未投入、Capacity も未投入。
  1818 singleton の受理済み provider は h3-common-1818/KRetryExact。
  次回 From77R4 の指定 provider は GenericR2, ActualYR2, IntersectR2, AdaptR2,
  FrameR3, Banks, PhysicalR2, YOpenR2, PivotSourceOpen と上記 KRetryExact。
  両受理定理の合成は数式上直接だが、修正版が実際に厳格・独立を通るまで合成結果を
  受理済みと表示しない。公式残存根を変更していない。
