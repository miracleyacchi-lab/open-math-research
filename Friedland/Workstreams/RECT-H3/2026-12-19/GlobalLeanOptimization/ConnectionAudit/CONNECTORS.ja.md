# 接続仕様と実装順
第4版固定。固定 `TYPES-v3` に既存の full headers、本文の表に13欄と未供給入力。旧幾何 `d367950139538e540e52769a5f49dd9bf3ef0db7`、item4 `32066b278cf308f941c30ba94b67afad085b5cc6`。フィールド型が確定しない幾何はL4のままにする。

## 1. 根：実際にコンパイルした境界
`RectangularH3.Boundary.strict_terminal_grid {a b c : ℕ} (h : Strict a b c) (hE : deficit a b c ≤ L a b) : GridSpan a b c (expected a b c)`。
`RectangularH3.grid_on_smaller_critical_plateau {a b c c' : ℕ} (hc : c'≤c) (he : expected a b c'=expected a b c) (h : SpanAt a b c) : GridSpan a b c' (expected a b c')`。大きい格子の値を小さい格子へそのまま cast せず、`complex_of_grid`、射影、小さい寸法での再補間。`Backwards107.all_iff_ends {P} : All P ↔ Ends P` の P は元の scope。`official_iff_ends : H3Exact ↔ Ends full`。試験 RootProbe は E≤L を既存端点に渡し、残りの Cap を残余型で受ける。(4,4,8) は Strict の実端点。公式 child import、`PaperRows child`＋`Middle` の全合成、3欄の新規再生は**別**。

## 2. CENTERED：数値ガードのみを新実装
`RectangularH3.Centered.FloorRoster.Plan.grid_of_numerical_masks` は既存。`D : Plan a b (expected a b c)`、`ha,hn,hc,hp,hs` から **その** `D.cyclicBanks ha hn hc g` と `D.cyclicPairs ha hn hc hp hs g` が定義される。君の e や owner labels を別定義にせず、原値の同一式を証明してから `cap,demand`。cap は `paddedCount` の全 t≤K+1、demand は左の必要数に対し二つの (weight−1) の有限和。算術実配列は `CenteredMaskWeight.rawColor_eq/weight_eq` で actual slots と対応させる。
 
L2候補（全ての binder を示す。まだcompileしていない）：
```lean
-- def finGet {n : ℕ} (f : Fin n → ℕ) (i : ℕ) : ℕ :=
--   if h : i < n then f ⟨i,h⟩ else 0
-- overlapCheck : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
--                       A         B         K   shift fuel lo len
theorem paddedCount_of_overlapCheck {m n e K fuel : ℕ}
    (w : Fin m → ℕ) (z : Fin n → ℕ)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n))
    (hm : m ≤ e) (hn : n ≤ e)
    (ha : Monotone (w ∘ p)) (hb : Antitone (z ∘ q))
    (hw : ∀ i, w i ≤ K) (hz : ∀ i, z i ≤ K)
    (ok : overlapCheck (finGet (w ∘ p)) (finGet (z ∘ q)) K
      (e-m) fuel 0 (n-(e-m)) = true) :
    ∀ t ≤ K+1, paddedCount e w t + paddedCount e z (K+1-t) ≤ e
```
len=0のみfuel枯渇時もtrue。非空ならA[lo+len−1]+B[shift+lo]で上界、通らないsingletonはfalse、その他はlen/2と残りで分割。fuel帰納法、`omega` で index 範囲、`Bool.and_eq_true.mp` と単調性。`Fin.castLEEmb`、`Equiv.Perm` で左右 padding、`opposite_iff`。候補マスクの探索最適性は不要。二パケット用 decoder と Hall の多パケット geometry は分ける。短い `CenteredHistogram` / `CenteredHistogramLabels` は新規再生K、全Plan依存のfresh再生なし。第4版の有限算術受理と区別。

## 3. BRAID：実行列への読戻し
`RectangularH3.PaperOuter44.Receiver.lift_normalized_minor` は M,L,N 正方 over F[X]、order、`hrows : L*M = ...`、det N(0)≠0、extra有限集合。実 J 行=出力、列=速度と C の実列結合から M=(J*C)ᵀ を供給するのが試験 BraidProbe。`Matrix.transpose_map` / `Matrix.det_transpose` / `Matrix.map_mul`、`Matrix.isUnit_iff_isUnit_det A` に A を**明示**、`Matrix.mulVec_surjective_iff_isUnit` と `Matrix.mulVec_mulVec`。y の積行列前像が w なら元の J の前像は C(t)mulVec w。`LaurentSecant153` は単項式差に限る。群の分母を X^v d(X),d(0)≠0 に分け、正規化で unit factor を払ってこの多項式経路へ。一般の valued-localization 理論は不要。
 
未確認は *実* J,Cの添字順、各型・各尺度の hrows、同じ slot slice で det N(0)≠0 の供給。`Split186.ReceiverPolynomialCertificate.readback` は特定 `ReceiverReady roster next D (y p) (z p) g` が結論、一般 BRAID exposed columns と定義的に同じではない。物理型が一致しなければ非零積の一般部分だけ使う。

## 4. Eleven/CORE_FANS：actual 基点・商
Eleven の順番は 351（actual max と基点 pivot）、294（ordinary range）、297（実 hSupport と交差次元）、549（dot dual と labels）、605（同じ raw x₀、固定x,y、実 W の一次係数）。下限だけなら `generic_same_gram_motion_charge561` は 0<a,b,r、L+2≤c、hDefect と actual max/seed を受ける次元汎用型。a=11にCORE_FANSの幅600を課さない。`stationaryProjectionPoly364`, `fixedPairMatrix364`, `fan_global_rank_open306` で全xの maxを基点から供給。QᵢW(t)=den·(QᵢT(t))·M(t) の読戻し後に `Matrix.rank_mul_le_left`、基点だけの可逆部分行列で等号（`rank_mul_eq_right_of_isUnit_det`、`rank_submatrix_le`）。`polynomial_first_coeff_relation295` に同一Wを渡す。moving pivot の全階数再証明と誤った固定支持への全射はL6。共通 record fiber の上界（元の式との読戻し）はL3/L4。
 
CORE_FANS hReal：614/615の同一点と基底、599/619/622の分割断面、618→620→624で同じ record 微分。hVert：558と629の同じ seed,Q,base、613の rational p/q と q(0)≠0 を保持、627→626/577→620。 597の `d'` を与える L1 の型は `FactorProbe` のとおり：`LinearMap.codRestrict₂ d j hj hr`、`hr : ∀ u z, d u z ∈ range j`、`codRestrict₂_apply`、`range_comp`、`Submodule.equivMapOfInjective` で値と rank。この抽象因子はfresh E/K。**hr の物理的証明には558/629の同じ境界残差が必要**。597はhrを自動生成しない。595で πA=dZ u、620で πHᵢ=(πA)Bᵢ、626で固定セル零。 hCharge は **同じ** dZ に対する `1+r*w ≤ finrank (range dZ) + c*(w+g)`。596/597/624/629 の live #check は E、全束は未compile。各 height の正準 gate を別に監査。

## 5. PROJECTIVE：108→142と142→143を分ける
108の `projective_record_after_radials_of_P ℂ q hk hka hab hda hpos hq hE hP` を destruct hOut,es,eb,Y,hY,hDense。
```lean
let e : ((Anchor k ⊕ (Σ j : Fin b, Outside a q j)) ⊕ Fin E) ≃
    Rim (Anchor k) (Tail a k) (Fin b) := Fintype.equivOfCardEq hcard
-- actual_projective_descended_contact_dense142 (J := Fin c)
--   es Y hY (ownerSel eb) e d hRank b₀ hb₀ hLong hDef hOutside hDense
```
hDense は同じes,eb,Y,Fin E で S/旧K の入力。hcardはk+(ab−E−k)+E=ab、k≤r、r=ab−E を明示。b₀ : MarkedState141 は actual literal max と同じ markを `Matrix.rank_submatrix` で再添字したもの、hRank全状態、hb₀ は literal kernel の Unit 列、hLong c>L、hDef d<abc≤r(L+c)、hOutside `strict_screen_room132`。108/142のlive oleanなし、再構築せず #check を主張しない。
 
142の ∀ test の実点は、143の一つの固定枠の record derivative onto ではない。前段が同一点で onto なら radialRecord は pr_W adj(G)ℓ_rest なので、radial側δℓ=0、δℓ_rest=(det G)⁻¹G·inr·δρ で任意の変動を戻す。`Matrix.adjugate_mul` を使い逆行列の微分は不要。参照される `full_record_differential_of_cuts` の宣言pinは一部未取得（L4）。数値のQuotasP/CapacityP、実基点の hF、same-point hActual/hConstraints と費用が残る。hDense をもう一度証明することはL6。

## 6. UPPER47：型の境界
入口は `∀ {a b c : ℕ}, Strict a b c → 25≤a → a≤47 → b<4*a → 2*L a b≤c+5 → 3*b<deficit a b c → GridSpan a b c (expected a b c)`。INT_CONTACT の compressed 小行列 room r−1<Upper は Strict 単独ではなく E>3b も用いる（scratch E）。signed cap の型は `∀ α H E N Hcap : ℤ, 0<α → H≤E−1 → α*H≤N → (E−1≤Hcap ∨ N<α*(Hcap+1)) → H≤Hcap`。δ→δ*、w→w*=L−m は和全体の単調性、Nat の飽和差を使わない（scratch E）。sqrt/二分探索の最適性はL6、integer model と実Hessianは未接続。
 
HIGHER/MARKEDは566/143。同じ record の `physical_mixed_restore_derivative_onto388` の出力を、各物理cellごとの `Module.Dual ℂ (sup owners Cᵢ)` に制限して渡す。`mixed_tests_onto388` は旧 single-owner で MARKED の共通cellにそのまま使えない。_CONCENTRATION_ の packed physical rank は別。positive の要求は Strict, L<c, 1≤s<a, s(L−s+1)≤E<(s+1)(L−s), E≤sL から GridSpan。half-aは `Strict (2*s) b c → 3≤s → L (2*s) b<c → s∣expected (2*s) b c → GridSpan (2*s) b c (expected (2*s) b c)`。どちらも現時点で追加既存定理として検証済みではない。 `long_of_either_divides` を half-a へ弱めない。元の数学はC1として照合待ち。
 
**実装順**：固定既知域/Capとプローブ群（短いL1）→ CENTERED paired 数値 checker と PROJECTIVE cardinal/record の L1/L2 → item4の現物基点・物理変分→ finite COVER＋原典依存 → child合成。実際の担当は第4版の6タスクを変更しない。既存定理を読むだけで不足入力が満ちると判断しない。新規本番コード、公式提出はまだ行わない。
