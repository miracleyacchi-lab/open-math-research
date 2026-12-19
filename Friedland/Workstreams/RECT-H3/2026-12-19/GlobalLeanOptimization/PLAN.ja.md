# 長方形 H3：公式命題から逆算した最小化・実装設計
2026-12-19 JST。設計のみ。新しい Lean 証明、既存ファイル変更、提出、実装担当の変更は行っていない。本書の「採用」は確認後の実装順序の提案である。

## 0. 結論と監査の粒度
**採用 E = B（既存終端の合併）＋ C（共有証明器）＋ D の限定適用（直接の実接行列を出せる枝のみ）。** 現行の最短母線は既にある `Backwards107.literal_h3_iff_paperRows`。10 個の残存要求を10担当・10個の独立証明に戻さない。狭幅3欄は再構築しない。残る幾何を、(i) 有限または一様な実接線証明書、(ii) 共通標点上の受信先証明書、(iii) 同じ実商での欠損排除へ寄せる。外形の10欄は当面薄いアダプタとして残し、別の14分割体系を新設しない。
 
**証拠ラベル** M = 紙面の数学的主張（仮定と参照を記録）、Cnum = プログラムの厳密算術・有限体再生（Lean でない）、S = ソースあり、L = 対応ソースの Lean コンパイル、K = 独立カーネル exit 0、O = 公式受理。K は記録の範囲のみ。S や局所 K は全域終端を意味しない。後述の義務分類 C（組合せ）と Cnum は別。A は K 証拠を伴うか、公式で受理済みの同一命題；L だけは再生待ち B(K) と記す。紙面の M と手詰まり E は、同じ「未形式化」として畳まない。別チャットで見たコードの記述は、Git blob または完全な証拠がなければ未照合扱い。

## 1. 根、量化、型、既存グラフ
[公式問題・Lean の定義・提出名](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3)。根は `OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3`。自然数で `Strict a b c = (4≤a, a≤b, b<c, c<(a-1)*(b-1))`、`L a b := a+b-2`、`r := expected a b c = (a*b*c) ⌈/⌉ (a+b+c-2)`、`E := deficit a b c = a*b-r`。標点 x,y,z の存在は任意の複素テンソル T **より前**。各座標の型は `Fin (2*(a*b*c)+1)`、最大許容値は 2abc。各 T には複素速度 u,v,w が存在し、接行列の作用は各セルで Σₜ(uₜyz+xₜvz+xₜyw)。T 依存の標点、境界等号の追加・除外、generic rank 等式への置換はいずれも不可。

固定研究ソース（パスは RECT-H3 から相対）：
- `2026-12-16/paper/Lean/Target.lean`、正確な `GridSpan`、`ComplexSpan`、`H3Exact`。`SpanAt a b c` は `ComplexSpan a b c (expected a b c)`。`exact_iff_grid : H3Exact ↔ ∀ a b c, Strict a b c → GridSpan a b c (expected a b c)`。
- `grid_of_complex : ComplexSpan a b c r → GridSpan a b c r` は `ResearchVerification.Friedland.BoundedGrid.bounded_of_witness`。選んだ最大小行列式の総次数は高々 2abc、格子は各変数で 2abc+1 点。逆向きは `RectangularH3.complex_of_grid`（`PlateauEndpoint`）。
- `span_of_paper_inputs : PaperInputs → Strict a b c → SpanAt a b c` は `Coverage.partition` を消去。`official_of_paper_inputs : PaperInputs → H3Exact` は上述の2補題を適用。
- `2026-12-16/paper/LeanWave15/Alignment/ExactScopeAlignment.lean` の `FriedlandRectH3Alignment.paper_target_eq : RectangularH3.H3Exact = UpstreamH3` は rfl。 `official_of_thirteen : RectangularH3.PaperInputs → UpstreamH3`（当時の公式定義抽出版）。`PaperAssembly.PaperInputs` の20欄版も同値だが採用しない。
- `2026-12-16/paper/LeanWave29/Terminal/Middle/TerminalReplay/MiddleFinal28.lean`：`official_iff_without_narrow_middle28 : H3Exact ↔ PaperWithoutNarrowMiddle28`。次善の回帰基準。旧型10欄を再要求するため第一選択にしない。
- `2026-12-17/LeanWave107/Reverse/{OfficialCore107,MiddleAndRoutes107,Literal107}.lean` と `PaperProofFromH3-LeanOrder/Order/PaperOrder126.lean`：`Reference.strict_literal : Reference.H3 = H3Exact`、`literal_h3_iff_paperRows (m : Middle) : Reference.H3 ↔ PaperRows full`。狭幅3定理を `Middle` へ渡す。公式提出ファイルは必ず公式 import で同じ型に変換し、同名公式命題を再定義した抽出版とは同時に import しない。
- `2026-12-17/PaperProofFromH3-LeanImplementation/Early/ReferenceExclusionsSlim136.lean` の `literal_h3_iff_paperRows_child_slim136` は同じ根を `PaperRows child` から閉じる別の K 経路。除外されるのは `(a,c)=(4,b+1),(5,b+1)` と `(a,b,c)=(4,2k,2k+2),(6,2k,2k+4)`。除外自体で目標を狭めてはならない。4族の証明を含む合成経路でのみ使用。現行の[公式 R1](https://github.com/lefttosolve2/open-math-agents/pull/186426)、[公式 H1 (a=5,c=b+1)](https://github.com/lefttosolve2/open-math-agents/pull/255100)も確認。R1 の H2 子は未解決で、別の「長方形 H2」を仮定してはならない。

```mermaid
flowchart TD
  O["公式 OMA.…H3"] --> A["H3Exact / Reference.H3 （定義的同型）"]
  A --> Old["official_of_thirteen → official_of_paper_inputs"]
  Old --> Op["span_of_paper_inputs → Coverage.partition → PaperInputs"]
  A --> New["literal_h3_iff_paperRows または child_slim136"]
  New --> Middle["Middle: smallLower・smallUpper34・smallUpper35"]
  New --> Caps["OfficialCore107: all_iff_ends → Cap; ThirdTail107"]
  New --> Residual["PaperRows の10個の到達型 → 未被覆点のみ"]
  Residual --> Known["既存の点・区間・無限族の終端＋同ランク射影"]
  Residual --> D["実接行列の直接全射・modular"]
  Residual --> C["共通標点 receiver certificate"]
  Residual --> G["同じ実商で欠損 → charged obstruction → false"]
  Known --> Grid["GridSpan expected"]
  D --> Span["ComplexSpan expected"]
  C --> Grid
  G --> Span
  Span --> Grid
```

矢印は根から見た要求（最下段のみ証人変換）。既存の K 経路はすべて条件付きの統合器。その存在を最終定理成立と数えない。

## 2. 13 欄：正確な旧型、証拠、担当番号
以下は **宣言順**。型はすべて `∀ {a b c : ℕ}, Strict a b c → [表の引数を矢印で追加] → SpanAt a b c`。`L=L a b; E=deficit a b c` は略記。管理順は early, firstAxes, smallDeficit, smallWide, smallLower, smallUpper34, smallUpper35, outer, braid, projective, centered, upper47, largeFirst。元管理番号4は宣言3番・smallWide。管理13は largeFirst。別チャットの担当は変更しない。

| 宣言/管理 | 欄 | 厳密な追加仮定 | 既存終端・証拠／残り |
|---|---|---|---|
| 1/2 | firstAxes | a≤12 | a=4 全域 K、a≤12,c≤L の各帯 L または K、終端 E≤L K。未完は他の既知結果を引いた長軸（5–12）。SIX_ONE の実 receiver 搬送、ELEVEN の実記録と最終排除、TWELVE 等。 |
| 2/13 | largeFirst | 48≤a | `AspectTerminal36.horizon_grid36/whole_layer36` K；`MixedTerminal40.balanced_grid40/tall_layers40` L。48–64、65–99、100–141、142–999、≥1000 の残り、Fourier と FORTYEIGHT の実プロファイル終端。938 行の数え上げは幾何でない。 |
| 3/4 | smallWide | 13≤a, a≤24, 65≤b | 複数の実 GridSpan pilot K、split/runtime/商補題 K。CORE_FANS の b≥600 上側は strict 版出力に actualCharge 仮定、すべての h/q・幅・support が未閉鎖。65–599 と下側の一様残りも別。 |
| 4/1 | early | c≤L+4 | a≤12,c≤L と狭幅11,296、偶数側対角、第3ギャップ 8,094＋125 の再利用。残り一般短軸、奇数対角、第1/2/4ギャップと第3ギャップの非収録薄枝。 |
| 5/3 | smallDeficit | E≤3*b | `SmallDeficit87.exact_split`、c≤L および E≤L+6 の出口。LongSecond と LongThird の実輸送／接線全射が残る。 |
| 6/5 | smallLower | 13≤a, a≤24, b≤64, L+5≤c, c+6≤2*L | `Packet.Lower26.smallLower`（Grid版 `lower_grid`）全域 K。26,430組。 |
| 7/6 | smallUpper34 | 13≤a, a≤24, b≤34, 2*L≤c+5, 3*b<E | `RectangularH3.SplitBatch27.Narrow.smallUpper34` 全域 K。25,726組。 |
| 8/7 | smallUpper35 | 13≤a, a≤24, 35≤b, b≤64, 2*L≤c+5, 3*b<E | `RectangularH3.SplitBatch27.Upper35.smallUpper35`（`grid13to24`）全域 K。77,642組。 |
| 9/8 | outer | 25≤a, a≤47, 400*a≤b | `OuterNearReceiverFrame59.corrected_onto_of_no_relation` L、受信先局所。SEVEN/EIGHT→LINEAR_MIXED 全幅接続なし。大軸用 OUTER-TAIL の q'≥150 を流用しない。 |
| 10/9 | braid | 25≤a, a≤47, 4*a≤b, b<400*a, L+5≤c, c≤L+b | 993,694区間、1,332,694,830形式の算術 Cnum。embedded/full/park を実 receiver に戻し、共通標点に合成する終端が必要。 |
| 11/10 | projective | 25≤a, a≤47, 4*a≤b, L+b<c | 型には b<400*a **なし**。実到達域では outer を先に通し b<400*a。`actual_projective_descended_contact_dense142` K だが hDense を仮定。1,202 箱の被覆と同時記録支配・幅と接触両終端が残る。 |
| 12/11 | centered | 25≤a, a≤47, b<4*a, L+5≤c, c+6≤2*L | 292,560形式の M/Cnum、`CenteredTightFinal146.centered_25_25_89` は K の実終端。旧帳票と数値条件を一般の実標点に戻す証明が必要。 |
| 13/12 | upper47 | 25≤a, a≤47, b<4*a, 2*L≤c+5 | 1,699,694区間＝3,108,036形式、有限体117系等の M/Cnum。接触集中、交差の費用、共通実記録・全高低分岐の橋が残る。 |

## 3. 被覆の証明と「残存」の意味
まず U = Strict。固定 K 被覆の集合を V とし、再生する B(K)・紙面 D は V に入れない。以下の点wise 式を維持し、ログや SHA が更新されたときだけ V を増やす。
```lean
-- 提案型。V は検証済み終端の前提の和。new Leanなし。
def Covered (V : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  ∃ d : ℕ, c ≤ d ∧ Strict a b d ∧ expected a b d = expected a b c ∧ V a b d
def Remain (V : ℕ → ℕ → ℕ → Prop) (a b c : ℕ) : Prop :=
  Strict a b c ∧ ¬ Covered V a b c
-- 証人のある V のみ渡す
theorem goal_of_covered {V : ℕ → ℕ → ℕ → Prop}
    (hV : ∀ a b d, Strict a b d → V a b d → Backwards107.Goal a b d)
    {a b c : ℕ} (h : Covered V a b c) : Backwards107.Goal a b c
```
`grid_on_smaller_critical_plateau` は `complex_of_grid`、複素速度の射影、**小さい方の寸法での再格子化**を使う。大きい格子の値を小さい `Fin D` にそのまま cast しない。V 自体の意味が Uᵢ なら `Remain V` は同ランク射影も Uᵢ に加えた厳密な集合差。全公開バリアントの terminal blob・ログが独立照合済みではないため、ここでの V を「全利用可能成果の最大集合」とは主張しない。以下の監査マニフェストに載る入口で近似し、未検証分は **候補** V′ に入れて再生後に昇格する。大域・無限の新規証明件数は有限の形式数では測れない。

**固定の V 中核（それぞれ U と交差）**：狭幅3欄；a=4 の `four_complete`；`E≤L` (`Boundary.strict_terminal_grid`)；偶数対角（および同ランク下方）;`ThirdUnified109.known_unified_grid109` と `ThirdWingGate110.third_wing_unified_grid110` の実在するキー；`FirstAxesTerminal127`（E≤L との重複は数えない）；`AspectTerminal36` の構成条件、Centered実1例、smallWide実4例、a=11 短軸 K、および `EarlyFiveShort136.short_five_plus_one136`。この列挙では局所階数や arithmetic box を入れない。Wing全域、Matching の普遍ゲート、MixedTerminal40 等 L の出口はハッシュ一致と独立再生後に V に移す。
 
**端点**：既存 `Backwards107.Cap P a b c` は `c+1<Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c`。`Ends P` と `all_iff_ends` を使い、Cap は full または既存合成済み child の上で **先に** 固定。既知点を引いた集合で Cap を再定義して偽の端点を増やさない。固定 a,b と臨界順位 r に対する最大 c は `plateauTop a b r (Upper a b-1)`。数値枝だけで cap を短くするなら枝上限を明示。上の Covered で枝をまたぐ有効な証人も拾う。
 
**排反分岐**（本文の `PaperRows` を採用する場合）：狭幅3と第3ギャップ既知証人は先行出口。残る `Need P` で早期 `c≤L+4`、次に小軸 a≤12、次に E≤3b、残り `Late P`。Late では a≥48、13–24、25–47 が排反。13–24 は b≤64（狭幅済）と 65≤b。25–47 は b≥400a、その補集合で 4a≤b を c≤L+b / L+b<c、残り b<4a を c+6≤2L / 2L≤c+5。Natural の離散性により境界で漏れなし。既存の `paperRows_iff_openCells`・`literal_h3_iff_paperRows` の K を再利用。新しい分割を文書で書いたことは新しい被覆の Lean 合格を意味しない。
 
**真に削れる重複**：`LowDeficit127.long_of_low_deficit` は Strict, a≥13, E≤3b ⇒ 3L<c。したがって smallLower/centered/braid と E≤3b の見かけ上の重複は空。outer と旧 projective は交差するが新しい到達型は分離。early と広い firstAxes、largeFirst、smallWide、outer、upper47 は旧型で重複。全域 low-deficit 終端完成後はさらに early→smallDeficit→firstAxes のアダプタを作ってもよい。a≤6,c≥L ⇒ E≤3b；a≤9,c≥2L でも同様。証明：ceil から E(L+c)≤abL、仮定から aL≤3(L+c)、b を掛けて正の L+c を約す。小軸の未完を low-deficit の未完へ移すだけなので、そちらが閉じる前に既存 FIVE/SIX 証明を捨てない。算術の一括ゲートは E=⌊abL/(L+c)⌋ ⇒ E≤3b ↔ abL<(3b+1)(L+c)（`critical_plateau` の積の上下限で証明）。この置換は型の E を変えるのではなく証明時だけ用いる。

## 4. 実装契約（新しい Lean コードではない）
以下はシグネチャ指定。内部の受信先・解析変数の型は参照元の型をそのまま使用し、別定義で包み直さない。`P` は full または child のどちらか一つをリリースで固定。全葉の共通引数 `∀ {a b c : ℕ}, ...` を省略しない。以下の各行では `N := Need P a b c`, `T := Late P a b c`, `G := Goal a b c`, `U₀ := ¬ Covered V a b c` を局所記法とする。表の矢印をそのまま Lean の関数型として使う。`U₀` の場合分けは組立ファイルが一度だけ担当。

| 義務ID / 新ファイル候補 | 点ごとの正確な Lean 型（∀ {a b c : ℕ} の後） | 証明実装と依存（A/B/C/D/E） |
|---|---|---|
| E0 `H3EarlyRemain.lean` | `N → U₀ → c ≤ L a b + 4 → G` | `EarlyScope127`/`EarlyDiagonal127`/`ThirdUnified109`/`ThirdWingGate110` を先に import。 `early_split` の6枝をそのまま使う。第3は `Need.third` と最新の lookup を接続（C）、有限負枝は開いたキーだけ `Split26.route_sound` または直接 mod（D）、無限薄枝は符号と実列配置の数学を照合（D/E）。奇数対角では `Boundary3D*` の局所接方程式を全域の共通点に上げる部分だけ（D/E）。 |
| F0 `H3FirstRemain.lean` | `N → U₀ → a ≤ 12 → L a b + 5 ≤ c → G` | `FirstAxesTerminal127` と `BoundaryPlateau` は先行出口。a=5〜12 の有限族は端点に投影（C/B）。`normalized_common_receiver_open` と `SixOneReceiverToGrid145.grid_of_common_receiver_reduction` へ、同じ物理列の第三核・所有核・因数分解を供給（D/E）。重い a=11 は E11 契約を参照。他軸帯の selector は `PaperProofFromH3-Integrated/Axes/PROOF.md` の FIVE / SIX / SEVEN–EIGHT / NINE–TEN / TWELVE から持ってくる。 |
| D2 `H3DeficitSecond.lean` | `N → U₀ → 13 ≤ a → L a b + 5 ≤ c → L a b + 6 < deficit a b c → deficit a b c ≤ 2*b → G` | `SmallDeficit87.exact_split`, `AxisGraph.Many.strict_through_sixth`、`LowDeficitProjection127` を採用。旧 width-free `b≥(a−1)(E−L)` はこの側のみ候補。紙面と実輸送を照合し、各 defect の横断位置を一つの selector として実接行列へ（D/E）。 |
| D3 `H3DeficitThird.lean` | `N → U₀ → 13 ≤ a → L a b + 5 ≤ c → L a b + 6 < deficit a b c → 2*b < deficit a b c → deficit a b c ≤ 3*b → G` | 定理型の下端を `3*b/2` に変えない。区間最大の不等式は再利用、実標点・追加接線の上側構成が不足（D/E）。D2 と共通で c の上端のみに rank gate を適用。 |
| W `H3WideRemain.lean` | `T → U₀ → a ≤ 24 → 65 ≤ b → G` | b=65..599 の有限・幅型、b≥600 の下側と上側を排反に分ける（`c+6≤2L` / `2L≤c+5`）。102 paired receipts は全域 K でなく、同一パラメータの `Split186.grid_of_receiver_polynomial_certificates` を端点に採用。wide下側では階数は各 c で増える（`SmallWideNearNoCompression148.lowerNear_rank_steps148` K）。全証明を個別生成せず、再利用できるタグごとの証明を作る（C/D）。CORE_FANS は WC を参照。 |
| O0 `H3OuterRemain.lean` | `T → U₀ → 25 ≤ a → a ≤ 47 → 400*a ≤ b → G` | `OuterNearReceiverFrame59.corrected_onto_of_no_relation` を局所因数分解として使用。SEVEN/EIGHT→LINEAR_MIXED（訂正済み参照先）で全幅のロスターを供給、finite family と無限の繰り返しを分ける（B/D）。`Split186` は形の一致を先に確認し、違う場合も共通非零積の補題だけを再利用。 |
| B0 `H3BraidRemain.lean` | `T → U₀ → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a → c ≤ L a b + b → G` | 軸の整数区間（embedded/full/park）を共通受信型へ。区間自体を再走査するのではなく、有限のタグ判定の健全性と完全性を別々に実装（D）。 `Split186` に必要なのは実列の読戻し。 |
| P0 `H3ProjectiveRemain.lean` | `T → U₀ → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a → L a b+b < c → G` | `ProjectiveDescendedContact142` の `actual_projective_descended_contact_dense142` を端点側で使用。1,202箱から幅か hDense 条件を供給し、hDense は全 owner・同一記録の数値容量から実微分の全射まで（D、数学の接続が未照合なら E）。`PROJECTIVE-GLUING` を実写像に照合。 |
| C0 `H3CenteredRemain.lean` | `T → U₀ → 25 ≤ a → a ≤ 47 → b < 4*a → c + 6 ≤ 2*L a b → G` | `CenteredTally137, CenteredTightRaw141, CenteredTightErase143.check_eq, CenteredTightFinal146`。受信先組合せと正負の予算を分離。単体試験点の 42 共通モジュールを複製せず、型付きタグ→読戻し→Grid を受信先の既存基盤へ。負予算の既存 guard が全域で成立する証明を Cnum と区別（D）。 |
| U0f `H3UpperRemain.lean` | `T → U₀ → 25 ≤ a → a ≤ 47 → b < 4*a → 2*L a b ≤ c+5 → G` | 既存の区間端点証明 `grid_from_rank_atlas`、有限体117系を direct lower gate に。 `UPPER47-COMMON.ja.md` から CONCENTRATION/INTEGER_CONTACT/HIGHER/CROSS_COST を同じ実記録に結ぶ（D/E）。CORE_FANS の閾値はこの域では偽。共通の比較だけ抽出し専用の容量証明を供給。 |
| L0 `H3LargeRemain.lean` | `T → U₀ → 48 ≤ a → G` | `AspectTerminal36`、`MixedTerminal40` 先行。`FortyEightActual*139`、`FourierStationaryClose131`、`FourierActualWord132` を import。一様な actual-profile 生成を図式化し、938行算術判定に一度だけ渡す。48–64、65–99、100–141、142–999、FIRST_1000/HALL_WINDOW/LINEAR_MIXED の残余は統合紙の既存説明を起点に（D/E）。旧 Stationary Fourier の L+c≤ab/q を使わず訂正 aL/q の仮定と a≥48 を保持。 |

D2/D3 は構造体の2欄に増やすのでなく `smallDeficit` への1出口で合成する。既存全域 `SmallDeficit87.LongSecond`/`LongThird` を副産物にする義務はない。早期・a≤12 は表の E0/F0 へ、E≤L+6 は共通出口に回る。E0/F0 の中で低欠損に早く dispatch する設計を採用するときは、D2/D3 の 13≤a や L+5≤c を落とす代わりに正当な補題を添え、D2/D3 を広げるコストと比較する。

### E11・WC・共通器：実装に渡す境界
1. **E11: `ElevenUpperActualToGoal.lean`**（予定 import: `Target`, 独立再生済みの `ElevenTangentWitness`, `ElevenUpperInterface`, shared quotient/charge 端点）。型：
   `∀ {b c : ℕ}, Strict 11 b c → L 11 b+5≤c → 3*b<deficit 11 b c → 70≤b → 2*L 11 b≤c+5 → SpanAt 11 b c`。
   公開 ElevenCore の `upper_scalar_package`、`adjacent_joint_tangent_witness`、`actual_joint_surjective`、`actual_local_bridge` を優先。 `B=b−6,H=E−13` と、紙面の有理の上界を算術モジュールだけで確定。残りは実第三軸 full rank、実 Gale 行列の kernel/range の同定と同じ標点の record readback、その接空間への最終帰還。提案された B1 や `ElevenGaleRestrictedDifferential`／`ElevenGaleSupportDifferential` は公開コミットで確認できていない。実物を取り込んで L/K を照合するまで設計上の候補。上側を一律に仮定つき階数公式へ広げない。b≤69 と b=70..599 下側は有限端点、b≥600 下側は NINE_TWENTYFOUR＋seam。 `eleven_all_short27` は短軸再実装不要。
2. **WC: `H3CoreFanActualChargeToGoal.lean`**（`CoreFanGridTerminal206`, splits; heavy modules are separate）。正確な不足入力：
   `∀ {a b c : ℕ}, Strict a b c → 13≤a → a≤24 → 600≤b → 2*L a b≤c+5 → 3*b<deficit a b c → (¬ SpanAt a b c → CoreFanChargedObstruction206 a b c)`。
   検査順：`CoreFanHighChartTests596.high_chart_pointwise_charge596` の hReal/hVert に、同じ基点の (F,H_i) と同じ正規化の余接を渡す。実側は 599/619 のアフィン raw を多項式 descriptor に分離し、618/620/621/622/623/624 を接続、`higherMarkedIndex377` と 600 で添字同一視。垂直側は 629 の共通 guard・固定 arm を露出、627 の凍結読戻し、597/595 の outer coordinate、626 の fixed-owner、620/590 の inner jets。最後に 561 の下限と比較し、高さ h=q+1 の真の fee を 206 に供給。h=q 側の `AllRows346` はソースと K を混同せず、row 3–5 の照合、同じスカラー・グラフの読戻しと低幅/支持枝を別に検査。h=q+1 だけで WC とはならない。メモリ例外の 619/625 合成草稿は import を分け、小さな terminal のみに依存を寄せる。
3. **直接証明**（既実装を使うため新型の実装を原則要求しない）。`ProjectedTangent.complexSpan_of_mod_tangent` は既存の `RectangularH3.complexSpan_of_mod_tangent`（ファイル名と名前空間は別）。実整数 marks の `tangentMatrix` を使い、mod p の `Function.Surjective ...mulVec` または疎な右逆証明を `int_matrix_surjective_of_mod_rightInverse` で ℂ に上げる。有限体→ℂ の準同型を仮定しない。複素直接の場合は `literal_span_iff293` が受ける下界の型：
   `∀ {a b c r : ℕ} (m : Mark293 a b c r), Fintype.card (Fiber293 a b c) ≤ (literalJac293 m).rank → GridSpan a b c r`。
   `Matrix.rank_le_card_width` で逆不等式、`grid_of_complex`。行/列の転置は `literalJac_apply293` に沿って統一。非零小行列は `Matrix.rank_of_det_ne_zero`、積の評価・再添字は pinned Mathlib の `Matrix.rank_mul_le_left/right`（適用するインデックス／型クラスは `#check` で確認）。
4. **分数なしの縮約**（数学的に証明できる短縮、各枝の証人は未構成）。実標点で (W=[x_t⊗y_t]) の r 行ピボット P が非零なら第3速度の列像は c 個の W の直和。自由行で π(v)ₖ = det(P)·v_free,k − W_free·adj(P)·v_pivot,k とすると、ker π は正確にその像（P を解いて比較）。各 xₜ,yₜ の非零座標を一つずつ固定しても、対応する放射速度は第3速度へ吸収できる。従って必要な確認は **cE 行、rL 列** の全射で、余裕は 0 ≤ rL−cE = r(L+c)−abc < L+c。直積の核、共通ピボットと列の実読戻しを証明した場合に限る。一般の線形型 `(J : X →ₗ[ℂ] Y) (π : Y →ₗ[ℂ] Z) → ker π ≤ range J → Function.Surjective (π.comp J) → Function.Surjective J` は、π v の前像を取り v−Jx を ker π で再び持ち上げればよい。既存 `grid_of_mod_projected_tangent` の `hp,he,hu,hD` に還元できる枝は新しい共通型を作らない。 `LinearMap.mem_ker`, `LinearMap.mem_range`, `map_sub`, `LinearMap.range_eq_top` を使用。
5. **共有受信先**（C、`SplitGeneralReceiverOpen186` import）。既存の型は
   `(h : ∀ g, Nonempty (ReceiverPolynomialCertificate roster next D y z g)) → GridSpan a b c r`。
   ロスター、物理変数 V、y/z は枝内ですべて共通。各 certificate は有限 Rows/Cols、matrix、非零 chart、局所全射の点、**chart 内任意点での actual ReceiverReady readback** を持つ。受信先毎の witness を直接貼らない。非零多項式の積は `Finset.prod_ne_zero_iff`、複素上の点は `MvPolynomial.funext` で得る。本体は既に実装済み。全域ロスター、selector、readback のみ残す。
6. **有限／区間**：既存 `grid_from_rank_atlas` のキーを（a,b,r）で作る。計算側は区間内カバーと端点データを返し、Lean 側で厳密比較・範囲包含・実証明書の読戻しを別々に証明。 `Split26.route_sound`／`grid_of_realized` が適合する AOP 木は利用、室量が正というだけで葉成立とはしない。汎用の単純桁計算は `omega`／`norm_num` 等、疎行列検査は既存のカーネル検査器。測定なしに `native_decide` や追加公理に置き換えない。
7. **最終出口**（手を付けるのは各純粋な stub が満たされた後）。`H3FinalAssemble.lean` は `PaperOrder126`, `ReferenceExclusionsSlim136`（child を選ぶ時のみ）、入口アダプタを import。型：`theorem full_rectangular_h3 : RectangularH3.H3Exact`；正式提出は `theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3`。内部で `Middle` の3欄を固定し、上表のエンドポイントを `PaperRows` に供給。各欄で先に既知和への所属を分岐し、否定だけを残余実装へ渡す。 `literal_h3_iff_paperRows` の .mpr → `Reference.strict_literal` の定義的型揃え。削除した外部似型の証明で穴を埋めない。

**D と E の切り分け**：有限体正証明書の再生と既存 paper 中の明示的な一般構成は D、ソースまであるものは B。共通配置・全域 selector・決定的な rank lower が紙面の独立仮定のままなら E、紙面に低/高枝の証明が揃い依存が全て照合できたなら D へ移す。特に E0 の無限枝、E11 の actual mark/Gale から record への接続、WC の全支配、P0 の hDense、U0f/L0 の actual profile を、紙面の目次だけから一律 D にはしない。詳細未照合の証明まで E と断定する意味でもない。
 
## 5. 経路比較と除外
| 経路 | 数学・Leanと再利用 | 依存・検証コスト・提出性 |
|---|---|---|
| A: 旧13欄 | 3欄を再利用するが、広い旧型の重複を各欄で処理し、紙面の全経路を形式化しがち。 | 型の対応は簡明。大きい依存の反復、保守・提出ソースサイズに不利。回帰基準に残す。 |
| B: 証人の合併・残存のみ | 既存の Cap・格子証人・無限族・狭幅3欄を再利用。幾何を共通化しないと残る。 | 既知域の source pin 要管理。先行 selector は小さく、独立検証を終端に集中。採用。 |
| C: 一般定理 | 非零 open、商全射、区間、modular certificate を一つずつ再利用。実配置の構築は残る。 | 小さい型なら低負荷。全部を一体 import するのは逆効果。実 readback を各枝の責任に保つ。採用。 |
| D: 新構成・分割 | 有限と構造型の実接行列には有効。無限全域に別の一般証明を求めるのは数学的リスク最大。 | 完成した証明書の検証は軽くできる。探索・巨大証明書の生成は別。削減が数学的に正当な枝のみ。 |
| E: B＋C＋限定D | **採用**。無限枝の難所だけ既存の欠損排除を使い、紙面の局所補題を一律に移さない。 | 低メモリ計測単位が明確。直行路が成立しない枝は既存ルートへ戻れる。数学的な最小性の主張ではない。 |

**F（除外）**：generic rank の等式の別証明、上端等号や別の H2、T に依存する標点版、格子サイズ改善、狭幅3欄の再実装、既存の同ランク端点がある場合の各 c 個別検証、直接の必要階数下界があれば不要な正確な階数等式、共有前の算術重複再生、直接証人で置き換えた枝の接触・局所切断・支配性、旧20欄、ZMod から ℂ の準同型、modular 手法の逆向き完全性。物理 readback、ロスターの全域性、共通点、strict cap は除外不可。
 
他の有効候補：`Boundary.Matching.grid_of_cover` の三軸 matching（端点の独立ログは未照合）。`WIDTH_FREE_UPPER` は b≥(a−1)(E−L) から E≤2b が従うので LongSecond 専用候補。`WIDE_EVEN/WIDE_ODD/OVERLAP_BRIDGES` は t≥4, a≥3t, f(t)<E<f(t+1), E≤tL の両偶奇を扱う M、等号・負予算・小 t は別。`universal-row-transport-and-genuine-lanes` の scalar Hall 条件は実現性を含まない。[Abo–Ottaviani–Peterson の分割法](https://arxiv.org/abs/math/0607191)は `Split26` が読み戻せる木だけ利用。[Segre–Veronese の高次数結果](https://arxiv.org/abs/2406.20057)は三線型 (1,1,1) の代用ではない。

## 6. 順序と重複防止（確認後の分担案）
1. **最終型・被覆**：固定 Target、狭幅3の Middle、boundary/Cap、child/full 選択、既知領域の台帳。この担当だけが最終グラフに新しい出口を登録。
2. **有限証明書・区間**：既存 (a,b,r) の照合と V の昇格。smallDeficit の区間、early負枝、小幅・中幅の端点。実行列の直接証明書と実 receiver のデータを分離し、同じキーを二度検証しない。
3. **同一標点の受信先**：Split186/SixOne の readback とロスターの型を一人が所有。SIX_ONE、wide、Outer、Braid、Centered のデータ担当は局所 witness を出す。物理変数が異なる枝はデータ構築を共有しない。
4. **実記録と欠損**：WC の actual hReal/hVert を代表にし、比較器だけ Eleven/Projective/Upper47 に再利用。各族固有の支配性・費用は別。数学が E の場合、型だけを先に詰め、架空の義務解消を記録しない。
5. **無限構成**：largeFirst/Fourier、early薄枝、long low deficit、一様 lower/outer の E を担当。selector/D の実装を待たせず、紙面の仮定を個別照合。管理13の担当変更は行わない。
6. **検証・提出の組立**：strict/K の二段階、ソースハッシュ、サイズと測定の一元管理。両幾何系の端点が返ってから組立を通す。公式提出は後段。

## 7. 検証、工数の比較
- 現行 pin は leanprover/lean4:v4.33.1。固定 mathlib rev とソース SHA の一覧を残す。末端ソースとコンパイルログの一致を調べ、依存順に `lean -j1 -M3350 -DwarningAsError=true`、別過程で `leanchecker -v MODULE` を実行。既存 check233 は各180秒、共有 flock、MemAvailable≥4,450,000 KiB。各 strict/kernel の壁時間とピークRSSを別に保存。推移的 clean build は端点の再生と区別。余裕がない場合は guard を上げず、実行列と selector、物理分類と微分を別 import にする。
- 根とすべての公開端点の `#print axioms` を調べる。sorry/admit、追加公理、Lean.ofReduceBool、外部演算の結果を公理化する手段は使わない。公式パッケージは [公式テンプレート](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) の exact parent import。旧 Wave100 のメモに 512KiB/1800s とあるが提出時に現行 checker を再取得。研究ブランチの巨大 DAG を import できると仮定せず、小さい既存終端で同じ体裁のサイズ・clean build を先に計測。公式受理 O はローカルKとは別。
 
| 指標 | 根拠付き比較 | 限界 |
|---|---|---|
| 出口型 | 旧13 → 全域3再利用＋既存の残余10。表の新規境界は11契約（低欠損を2分岐）＋内部 E11/WC、最終組立1 | 11 新規 Lean 定理という意味でない。実装する補題・ファイル数は依存展開後に確定 |
| 狭幅 (13≤a≤24,b≤64) | strict 365,855／公式スコープの同階数右端144,310。狭幅3欄129,798形式、95,628右端。early11,296を別途採用すると残り候補右端最大37,386 | 数値は形式数。独立検証が異なる証拠を同一視しない |
| UPPER47 Late | 3,108,036形式 → 1,699,694 (a,b,r) キー。CENTERED は292,560→292,560 | 1,408,342少ないのは旧区間表に既に反映。新規の時間削減率ではない |
| matching ゲートとの交差 | CENTERED 4,169、UPPER47 Late 27,759。smallWide b=65..599 の下側10,541、上側33,050 | 算術上の交差、他証拠との重複控除・当該端点の K 未確認 |
| 深度と負荷 | 提案グラフは根→既存組立→剪定→共通証明器→実証明データ。PaperOrder126 は strict 23.311秒 / 3,205,860 KiB、kernel 12.302秒 / 2,834,128 KiB。Slim136 は 4.627秒 / 3,240,056 KiB と 12.330秒 / 2,840,152 KiB | これは入口の実測。最大 import 深度・全体の clean RSS・全完了時期・作業削減率は未算出 |
 
判定順：①既存証人と残余の型を照合、②3証明モードの各1代表を同一条件で計測、③明示的に D/E を更新、④全域の集合差を空にする定理、⑤根の clean build/K、⑥公式 checker。A/B/C の再利用数は入口をまとめて検証してから確定。

## 8. 固定証拠への入口と監査限界
- [統合本文・各担当節](https://github.com/miracleyacchi-lab/open-math-research/blob/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-Integrated/README.md)、[先行PDF](https://github.com/miracleyacchi-lab/open-math-research/blob/37f4689fbf23b8b918bc817741ff5c31f1bd096c/Friedland/Workstreams/RECT-H3/2026-12-16/paper/RECT-H3.pdf)、[旧統合原典・付録・台帳](https://github.com/miracleyacchi-lab/open-math-research/tree/406860f29b06ae98dba887dbed753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3)。
- [Wave36 固定本体](https://github.com/miracleyacchi-lab/open-math-research/tree/d367950139538e540e52769a5f49dd9bf3ef0db7/Friedland/Workstreams/RECT-H3)、[ElevenCore](https://github.com/miracleyacchi-lab/open-math-research/tree/44444ad2b37ab88b1f32330e544027de08c1e8cb/Friedland/Workstreams/RECT-H3/2026-12-18/ElevenCore)、[item4 の最新 STATUS・入口・SHA](https://github.com/miracleyacchi-lab/open-math-research/tree/32066b278cf308f941c30ba94b67afad085b5cc6/Friedland/Workstreams/RECT-H3/2026-12-19/Lean-Item4-Checkpoint)。item4 は371入口・1,337 source pin。順位 gate の47/76は local gate 数で GridSpan 47形式ではない。
- [Friedland 原論文](https://arxiv.org/abs/0805.3777)、[公式 R1](https://github.com/lefttosolve2/open-math-agents/pull/186426)、[公式 H1](https://github.com/lefttosolve2/open-math-agents/pull/255100)。狭幅証明の台帳は `2026-12-17/PaperRoute50/{README.md,CHECKED.tsv,check.py}`。チェックプログラムは文書整合検証で Lean カーネルではない。
- 本設計では公開 HEAD と主要履歴・本文・証明入口を照合。全ブランチの全過去コミットの全文、すべての重複 Lean blob、別チャットの非公開全文、新環境での全ログ再生までは完了していない。従って **全証拠を最大化した真の最終残域と、E の確定実装手順は未確定**。特に旧ログの source pin、未公開 Eleven 添付、V への全終端登録、実支配と物理 readback の紙面照合が残る。本書を最適化計画の初版とし、「H3完成」や「最適化完了」とは報告しない。
