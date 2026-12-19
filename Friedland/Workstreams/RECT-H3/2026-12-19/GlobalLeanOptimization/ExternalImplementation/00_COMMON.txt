# 共通定義・公式接続・全13欄台帳

本資料は長方形H3・第4版の非圧縮単体引継ぎです。

## 長方形H3 第4版・全13欄の実装台帳

これは第4版の変更・証明の提出ではない。欄番号は Lean `Target.lean::RectangularH3.PaperInputs` の宣言順を使う。論文の row 13 = largeFirst や early-first 残差の並びとは別。型の文字列を言い換えず、下の生ソースと同封ファイルを正とする。

## 公式への出口と互換性

1. 当初の13欄は `RectangularH3.span_of_paper_inputs (p : PaperInputs) {a b c} (h : Strict a b c) : SpanAt a b c` が `Coverage.partition` で消費する。`official_of_paper_inputs (p : PaperInputs) : H3Exact` は `exact_iff_grid.mpr` と `grid_of_complex` を適用する。
2. 第4版の本線では、三つの狭幅は `Backwards107.Middle` に入れ、残りを `Backwards107.PaperRows` に入れる。 `Backwards107.literal_child_iff_paperRows (m : Middle) : Reference.H2 ↔ PaperRows child`。 `reference_h3_iff_child_slim136 : Reference.H3 ↔ Reference.H2` が四除外を戻す。ここで H2 は H3.R1.H2 の child で、別の長方形H2ではない。完全な元のアダプターとは別に、研究再生の `Backwards107.Parametric` 版は第三ギャップ処理を明示引数 `hThird` として受ける。これを無条件の公式成立と呼ばない。
3. 盤面縮約の順序は `Need`（strict、active、Cap、第三ギャップが c=a+b+1 のときの tail）から `Late`（追加で 13≤a、L+5≤c、3b<E）。 `Cap P a b c` は「c+1 が許容範囲内かつ同じ P なら critical rank が変わる」。 `all_iff_ends` の projection は d≥c かつ rank 等号のときだけ、複素実現を先に縮めてから小さい有限格子へ戻す。既存の大きな格子マークをそのまま縮小盤面の許容証人としない。
4. `SpanAt a b c` は複素接和全射、`Goal a b c` は元の有限格子 `GridSpan a b c (expected a b c)`。固定標点を先に選ぶ。 `grid_of_complex` と `complex_of_grid` を明示的に使う。 `expected` は `Nat.ceilDiv`、`deficit` と `L` は Nat 減算。 `ℤ/ℚ/ℂ` に移す際は減算非負の仮定を先に出す。
5. 公式提出制約（許容 import、512 KiB、1200s/1800s）と研究用合格は別。提出はしない。標準公理のみ（`propext`, `Classical.choice`, `Quot.sound` の必要な部分）。

## 分類（義務に対する分類。欄全体の分類ではない）

A=既存検証済み宣言を適切な仮定の下で直接消費可能。B=型・境界・符号等の短い接続。C=原数学又は具体整数証明を確認したがLean実装が未完。D=原証明と実入力の対応が未照合。E=指定の数学的推論に確認済みの欠落。F=第4版の最終依存から除外可能。ログに実在する独立検証と strictのみを区別し、Aの本体があることと仮定が全域で満たされたことを区別する。

| # / 欄 | A：消費側／確認済み範囲 | B/C/D/E：残りの最小出口・仮定の供給 |
|---|---|---|
| 1 firstAxes | K: RectangularH3.Four.Jet.four_complete が a=4; firstAxesCell_iff_offTerminal127 が E≤L の末端を除く | B: 5≤a の off-terminal をルーティング。C/D: Axes/PROOF の a=5,6,7–8,9–10,11,12。SIX_ONE は同じ6軸ラベルの実列から SixOneReceiverToGrid145。中心・商・実列 membership は genuine family から。 |
| 2 largeFirst | pencil_grid39, balanced_grid40, strip_grid34, horizon_grid36 は条件つきの出口 | B: a=48–64,65–99,100–141,142–999,≥1000 と b₀ の厳密な割当。D: original FORTYEIGHT/Fourier, FIRST_1000 等の幅・欠損・同一記録の成立。C: その比較／実列を既存端点の仮定にそろえる。旧 E/b の誤不等式は F。 |
| 3 smallWide | 148 の既存 finite, fastShift の範囲。CORE_FANS hReal、hVert residual/fixed-base は独立済み | C: 614の同一 selected point、591/595/597の同じ商・外側基底・π、615の実内側、hReal/hVert を 596 に同じ614選点で一括供給。現稿の実適用は未検証。D: 上側以外の b≥65 台帳・低接触・別高さ。 |
| 4 early | 既存短軸、対角、一部第3 gap の整数格子証人。ThirdThinFamily109 の薄い系列は K 証拠 | B: third-tail の既存 conditional adapter と strict 端点の選択。C/D: 残る薄枝、奇×奇対角、gap1/2/4 の未覆集合。β の上限だけで full rank としない。 |
| 5 smallDeficit | K: LowDeficitLift127.actual_grid_through_penultimate と row3_of_actual_witnesses / endpoints。SmallDeficit87.exact_split は strict 記録、ここでは K としない | C: longSecond / longThird の実証人。B: 真の liveHi または下向きに届く actual witness。D: reduced-denominator の tail と dual 実列。L+6 の同型定理が使える箇所だけ使う。 |
| 6 smallLower | A: 既存の import 再生済み部分 | 再生中：MidRotor17P3 を通過済みの時点から先の閉包 → MidLowerResult → SmallLowerAssembly27 → MiddleFinal28 → ActualNarrowChild。既存ソースの再生であり新幾何を作らない。 |
| 7 smallUpper34 | A/K: NarrowFinal28 | B: narrow 三欄の既存 consumer に渡すだけ（境界 b≤34）。再実装 F。 |
| 8 smallUpper35 | A/K: U35Final | B: 35≤b≤64 のまま同じ consumer。再実装 F。 |
| 9 outer | A: OuterNearReceiverFrame59 の条件つき実 receiver 線形判定、lift_normalized_minor | C/D: LINEAR_MIXED (b≤3(c−L)) と SEVEN/EIGHT の原実列。owner の零行と受け手商が同じ実点の A,B,P であること。q'≥150 を一般外幅へ課さない。 |
| 10 braid | A/K: 固定代表の同一配置128行。K: BraidRepPrimaryCore の同一配置1,096行 | C: 同じ raw family の群150行＋通常57行、自由通常1257以上の実リフト。D: 他の受信者、parking、全BRAID dispatcher。独立に選んだ存在証人を単純合算する推論は E。 |
| 11 projective | A: 108→142 の条件つき rank/record・143 の費用アダプタ。固定(25,100,500)費用 terminal は strict-only | C: primaryセル微分、同じ projected pair 曲線上の内側 q(t), outer Z(t), dZ と内側微分を同じ記録から。D: 全箱の quotas、small contact 直和。 |
| 12 centered | A/K: 2,606配送区間、closedWidthMass25 等、paired(25,76,157)と Hall(25,25,55)の無条件の固定 GridSpan、同一マスクの容量 consumer | C: 26〜47 残幅を既存4幅再生、同じ選択の容量、Hall/Canonical 全域。G29 同一raw38ブロックは有限整数 C、Lean transfer は未完。配送質量だけで容量を結論する推論 E（局所反例、全域構成の反例ではない）。新しい容量ゲート F。 |
| 13 upper47 | A: 4端点と条件つき566/143等の consumer（該当する場合だけ） | C/D: HIGHER/MARKED の raw frame、INTEGER_CONTACT の実平衡 graph と Hessian、CONCENTRATION の packed rank。実費用は同一点、同じ記録、同じ cap。29×8 MARKED nonself 1組の有限 C は全域ではない。 |

## タスクの受入基準

編集するのは各 unit の新規宣言だけ。他の担当の出力型と互換を確認する。型を推測せず同封の namespace・import・`#check @...` と照合する。全入力の供給が書けない場合、当該 source 定義、型、未供給仮定、数学の該当節、再生した結果と最小エラーを返す。未確認は D であり、主張が偽とは限らない。各 unit の strict + independent + 公理監査が揃うまで「Lean 完了」ではない。

## 公式と同型の研究命題・13欄（Target.lean）

```lean
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))


structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c
```

## 第4版 10残差＋3 middle の適用型（研究 Parametric 版。元 PaperOrder126 と区別）

```lean
structure Middle : Prop where
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c

/-- A cap is only charged if the available third-gap proofs do not
automatically handle it. The third gap is c = L+3 = a+b+1. -/
structure Need (tail : Nat → Nat → Prop) (P : Scope) (a b c : Nat) : Prop where
  strict : Strict a b c
  active : P a b c
  cap : Cap P a b c
  third : c = a+b+1 → tail a b

/-- Common guards imposed before any of the width geometries. -/
structure Late (tail : Nat → Nat → Prop) (P : Scope) (a b c : Nat) : Prop extends Need tail P a b c where
  row : 13 ≤ a
  gap : L a b + 5 ≤ c
  cost : 3*b < deficit a b c


structure PaperRows (tail : Nat → Nat → Prop) (P : Scope) : Prop where
  early : ∀ {a b c}, Need tail P a b c → c ≤ L a b + 4 → Goal a b c
  firstAxes : ∀ {a b c}, Need tail P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c
  smallDeficit : ∀ {a b c}, Need tail P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late tail P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late tail P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c
```



## 数学・前提の供給元

### paper/Integrated/Main/PROOF.ja.md

```markdown
# 長方形 H3：既存の証明から公式の整数格子命題へ

**この稿の範囲。** [固定統合稿 406860f](https://github.com/miracleyacchi-lab/open-math-research/blob/406860f29b06ae98dba887dbedf753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3/PROOF.md) の証明を土台とし、各寸法がどの局所定理を使うかを明示する。局所定理は固定版を引用し、後の補証・訂正がある場合はそちらを併記する。以下は**引用を含む紙面上の統合**であり、引用先の幾何をすべて再証明した自立稿、Lean証明、または公式受理の報告ではない。

## 1. 命題と、全分岐で証明すべき一点

[公式 H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3) と同じく、(4le ale b<c<(a-1)(b-1)) とし、
[
 L=a+b-2,qquad R=leftlceilrac{abc}{L+c}
ight
ceil,
 qquad E=ab-R,qquad t=c-L .
]
この範囲の任意の三つ組を固定する。(A=mathbb C^a,B=mathbb C^b,C=mathbb C^c) と置く。各枝の共通の結論を次の (J) とする。

**(J)** ある一組の (R) 標点 (ig((x_s,y_s,z_s)ig)_{s=1}^R) において、次の速度の線形写像が全射である：
[
mathcal J(u,v,w)=sum_{s=1}^R
(u_sotimes y_sotimes z_s+x_sotimes v_sotimes z_s+x_sotimes y_sotimes w_s).
]
従って証明に使うのは三種類の**実際の接方向**である。割当の容量、射影記録の支配性、または余法線に関する必要不等式だけでは (J) ではない。

**共通の商。** (W_0=langle x_sotimes y_s:s=1,ldots,R
anglesubset Aotimes B) とする。第三腕だけの像は正確に (W_0otimes C) である。従って (mathcal J) が全射であることと、第一・第二腕が (((Aotimes B)/W_0)otimes C) を張ることは同値。証明が商次元 (E) を使う場合は、その標点配置で (dim W_0=R) を確認する。双対では (T:C	o W_0^perp) について各 (T(z_s)) が二つの腕 (Aotimes y_s, x_sotimes B) を消すことが、元の三腕の余法線条件と同値になる。このため、これらの方程式を保つ圧縮は使えるが、単に同じ次元の任意部分空間に取り替えることはできない。

## 2. (J) から公式命題へ

(mathcal J) の基底に関する行列は列ごとに上式のいずれかの腕であり、全成分は (x,y,z) の整数係数二次多項式である。(J) なら (abc) 列を選んだ小行列式 (P) が非零多項式で、各変数次数は高々 (2abc)。(S={0,ldots,2abc}) とする。もし (P) が (S) の直積上で消えれば、最後の座標を変数とした一変数多項式が各先行格子点で恒等的にゼロになる。一変数の根の上限と変数の個数についての帰納で係数が全てゼロになり矛盾。よって (P
e0) となる**一組**の格子標点がある。その同じ標点で任意の (T) に対して (mathcal J(u,v,w)=T) を解く。標点の存在を (T) より先に置くこと、(D=2abc+1) を変えないことが公式の量化と一致する。一般階数の下界や (c=(a-1)(b-1)) の別問題は使わない。

## 3. 局所結果を (J) として受け取る規則

1. **接行列の有限体証明。** 実際の三本の腕からできる行列が素数 (p) で全行階数なら、同一の標点を整数に持ち上げた元の行列の対応する小行列式が非零である。圧縮余法線法の場合は、第三腕で決まる値域と最初の二腕の方程式が、元の余法線と同値であることを別途示す。任意の有限体核の基底がそのまま整数で持ち上がるとは仮定しない。
2. **補助行列または整数比較。** 補助微分の有限体階数は、該当する固定版の支配性・同時配置の証明を経て初めて使う。整数の割当、端点比較の検査も、該当する幾何の仮定を確認するものであり、小行列式の直接検査と同一視しない。
3. **同じ (R) を保つ第三軸射影。** (c'le c) かつその寸法の臨界階数が同じなら、全射 (C	omathbb C^{c'}) の作用で (J) の像は縮小先全体になる。射影後の新しい行列に対して §2 を適用し、小さい方の格子上限を守る。臨界階数が変わる区間や別の軸への移動は、元の伸長定理なしには使わない。
4. **一つの標点配置。** 同じ既約パラメータ空間の上で各必要な小行列式が個別に非零なら、対応する有限個の非空開集合は交わる。枝ごとに別の特殊化を選ぶ途中計算は許されるが、異なる空間やファイバーに属する条件をこの理由で併合しない。摂動では、非零パラメータで元の接行列の行列操作を行った結果か、除去後の先頭係数が元の小行列式の非零性を含意することを確認する。

## 4. 先行条件を落とさない全13分岐

各行は**それ以前の行を満たさない**ことを追加条件として読む。この規則が、狭い有限証明書や接触評価を範囲外へ拡張しないために必要である。原典と数値の内訳、残る検討事項は各担当節に記した。

|行|分岐|引用する証明の経路|
|---:|---|---|
|1|(cle L+4)|[短第三軸、対角、第1〜4ギャップ](../Early/EARLY.md)|
|2|(ale12)|[FOUR, FIVE, SIX, SEVEN/EIGHT, TEN, ELEVEN, TWELVE](../Axes/PROOF.md)|
|3|(Ele3b)|[SECOND から幅非依存 THIRD](../Third/ROW3.md)|
|4|(13le ale24, bge65)|[TWELVE の広幅統合](../Axes13To24/PROOF.ja.md)|
|5|(13le ale24, ble64, cle2L-6)|[LOWER と PACKETS31](../Axes13To24/PROOF.ja.md)|
|6|(13le ale24, ble34, cge2L-5)|[LOWER34 と EXCEPTIONAL_COLUMNS](../Axes13To24/PROOF.ja.md)|
|7|(13le ale24, 35le ble64, cge2L-5)|[UPPER35](../Axes13To24/PROOF.ja.md)|
|8|(25le ale47, bge400a)|[外幅：HALL_WINDOW と LINEAR_MIXED](../Axes25To47/DISPATCH.ja.md)|
|9|(25le ale47, 4ale b<400a, cle L+b)|[BRAID_WINDOW](../Axes25To47/DISPATCH.ja.md)|
|10|(25le ale47, 4ale b<400a, c>L+b)|[PROJECTIVE_RECORD と PROJECTIVE_COVER](../Axes25To47/DISPATCH.ja.md)|
|11|(25le ale47, b<4a, cle2L-6)|[CENTERED](../Axes25To47/DISPATCH.ja.md)|
|12|(25le ale47, b<4a, cge2L-5)|[UPPER47](../Axes25To47/DISPATCH.ja.md)|
|13|(age48)|[FORTYEIGHT と大軸の後続分岐](../Large/PROOF.md)|

**被覆。** 1–3行を除くと (cge L+5, age13, Ege3b+1) である。(13le ale24) はまず幅65、次に整数の境界 (2L-6/2L-5)、上側だけ幅34/35で余さず分かれる。(25le ale47) は (b=4a,400a) の両端を含め、外幅・中幅・狭幅の三つに分かれる。中幅は (c=L+b) を第9行に、狭幅は (c=2L-6) を第11行に含める。残りは (age48)。空の枝に対して幾何を要求することはない。したがって**寸法上**の未割当はなく、各局所定理の (J) をまとめて §2 に戻せる。逆に、被覆だけから局所定理の正しさや補助条件を結論してはならない。

## 5. 訂正と独立検証の限界

旧 STATIONARY_FOURIER の (L+cle ab/q) は使用しない。(q=lfloor E/b
floor) からの正しい式は (L+cle aL/q)。[訂正済みバッチ容量](../../PaperProofFromH3-Projective/Projective/FOURIER-FORMATTED.ja.md) は (age48) だけではなく、(a=4,ldots,7) の別場合を含む全厳密長第三軸を扱う。これは容量の置換であり、後続する接触切断・現実化の証明を省略する理由ではない。

証拠を区別する：全13行への寸法の割当と格子補間はこの本文で証明した。局所の全階数は担当節が特定する固定論文・補証に依存する。一部の有限証明書は厳密に再実行済みだが、すべての固定補題や有限ログを今回独立に再検証したわけではない。不足・条件付きの接続が担当節で特定された場合は、そちらを優先し、本文の被覆をもって完成扱いしない。
```

## 型を読むための最小ひな型
```lean
import Target
import ParametricChildMiddleProbe
#check @RectangularH3.official_of_paper_inputs
#check @RectangularH3.Backwards107.Parametric.literal_child_iff_paperRows
```
実装共通部の型付き接続。一式の公式命題が成立したという主張ではない。
## 入力・検証の資料

### evidence/ExternalBaseInterfaceSmoke.log

```text
RectangularH3.H3Exact : Prop
RectangularH3.GridSpan (a b c r : ℕ) : Prop
RectangularH3.SpanAt (a b c : ℕ) : Prop
RectangularH3.PaperInputs : Prop
RectangularH3.official_of_paper_inputs (p : RectangularH3.PaperInputs) : RectangularH3.H3Exact
RectangularH3.Backwards107.Parametric.PaperRows (tail : ℕ → ℕ → Prop) (P : RectangularH3.Backwards107.Scope) : Prop
RectangularH3.Backwards107.Parametric.Middle : Prop
RectangularH3.Backwards107.Parametric.literal_h3_iff_paperRows {tail : ℕ → ℕ → Prop}
  (hThird :
    ∀ {a b : ℕ},
      4 ≤ a →
        a ≤ b →
          (tail a b → RectangularH3.Backwards107.Goal a b (a + b + 1)) →
            RectangularH3.Backwards107.Goal a b (a + b + 1))
  (m : RectangularH3.Backwards107.Parametric.Middle) :
  RectangularH3.Backwards107.Parametric.Reference.H3 ↔
    RectangularH3.Backwards107.Parametric.PaperRows tail RectangularH3.Backwards107.full
RectangularH3.Backwards107.Parametric.literal_child_iff_paperRows {tail : ℕ → ℕ → Prop}
  (hThird :
    ∀ {a b : ℕ},
      4 ≤ a →
        a ≤ b →
          (tail a b → RectangularH3.Backwards107.Goal a b (a + b + 1)) →
            RectangularH3.Backwards107.Goal a b (a + b + 1))
  (m : RectangularH3.Backwards107.Parametric.Middle) :
  RectangularH3.Backwards107.Parametric.Reference.H2 ↔
    RectangularH3.Backwards107.Parametric.PaperRows tail RectangularH3.Backwards107.child
'RectangularH3.official_of_paper_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RectangularH3.Backwards107.Parametric.literal_h3_iff_paperRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RectangularH3.Backwards107.Parametric.literal_child_iff_paperRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 検証と提出範囲
既存の研究用定義は変更しない。新規証明に sorry/admit/axiom/native_decide を使わず、独立チェックで許す公理は propext / Classical.choice / Quot.sound のみ。証明書生成や診断用外部計算は可だが、Lean の入力や当該計算結果を仮定にしない。既合格の依存を再実装しない。対象定理に `#print axioms` を付ける。第4版、担当と容量ゲート、公開研究ブランチの方針は維持。公式提出はしない。

復元する場合、同梱の manifest、toolchain とLake設定を配置してから以下を実行。下の順序一覧を BUILD-ORDER.txt とする。自分の新規ファイルは VendorUnit.lean として入力し、必要に応じてモジュール名を合わせる。Gemini がコード案を出すだけならコードブロックを読み、外部リポジトリを開く必要はない。

```bash
lake exe cache get
bash replay-capsule.sh BUILD-ORDER.txt VendorUnit
```

### lean-toolchain

```text
leanprover/lean4:v4.33.1
```

### lakefile.toml

```toml
name = "research_verification"
version = "0.1.0"
defaultTargets = ["ResearchVerification"]

[leanOptions]
autoImplicit = false

[[require]]
name = "formal_conjectures"
git = "https://github.com/google-deepmind/formal-conjectures"
rev = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"

[[lean_lib]]
name = "ResearchVerification"
```

### lake-manifest.json

```json
{
  "version": "1.2.0",
  "packagesDir": ".lake/packages",
  "packages": [
    {
      "url": "https://github.com/google-deepmind/formal-conjectures",
      "type": "git",
      "subDir": null,
      "scope": "",
      "rev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "name": "formal_conjectures",
      "manifestFile": "lake-manifest.json",
      "inputRev": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
      "inherited": false,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/mathlib4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "0df444a360eaa60ab8c11dca51a86af692955474",
      "name": "mathlib",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.1",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/plausible",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
      "name": "plausible",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/LeanSearchClient",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
      "name": "LeanSearchClient",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/import-graph",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "16f02aa7642864af59f1ff0e384a015994db9118",
      "name": "importGraph",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/ProofWidgets4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
      "name": "proofwidgets",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.lean"
    },
    {
      "url": "https://github.com/leanprover-community/aesop",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
      "name": "aesop",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/quote4",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "92c15be17b7caf78c2ad767ec40f89052d908d81",
      "name": "Qq",
      "manifestFile": "lake-manifest.json",
      "inputRev": "master",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover-community/batteries",
      "type": "git",
      "subDir": null,
      "scope": "leanprover-community",
      "rev": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
      "name": "batteries",
      "manifestFile": "lake-manifest.json",
      "inputRev": "main",
      "inherited": true,
      "configFile": "lakefile.toml"
    },
    {
      "url": "https://github.com/leanprover/lean4-cli",
      "type": "git",
      "subDir": null,
      "scope": "leanprover",
      "rev": "6130a47896ce867c6a4a55373441e59e565bad0f",
      "name": "Cli",
      "manifestFile": "lake-manifest.json",
      "inputRev": "v4.33.0",
      "inherited": true,
      "configFile": "lakefile.toml"
    }
  ],
  "name": "research_verification",
  "lakeDir": ".lake",
  "fixedToolchain": false
}
```

### replay-capsule.sh

```bash
#!/usr/bin/env bash
# Usage: from one capsule directory, after installing the pinned Lean and lake dependencies:
#   bash ../replay-capsule.sh [BUILD-ORDER.txt]
#   bash ../replay-capsule.sh BUILD-ORDER.txt VendorUnit
# Never launch concurrent jobs against the same checkout or proof cache.
set -euo pipefail
order=${1:-BUILD-ORDER.txt}
cap=$(pwd -P)
mkdir -p obj logs
command -v lake >/dev/null
lake env lean --version
lake env bash -c '
  set -euo pipefail
  c=$1; order=$2; shift 2
  export LEAN_PATH="$c/obj:${LEAN_PATH:-}"
  check_module () {
    local m=$1 file="${1//.//}"
    [[ "$m" =~ ^[A-Za-z0-9_.]+$ ]]
    mkdir -p "$(dirname "$c/obj/$file.olean")"
    timeout 180 lean -j1 -M3350 -DwarningAsError=true       -R "$c/src" -o "$c/obj/$file.olean" "$c/src/$file.lean"       >"$c/logs/$m.strict.log" 2>&1 || { cat "$c/logs/$m.strict.log"; return 1; }
    ! grep -Eq "sorryAx|Lean.ofReduceBool" "$c/logs/$m.strict.log"
    timeout 180 leanchecker -v "$m" >"$c/logs/$m.kernel.log" 2>&1 ||
      { cat "$c/logs/$m.kernel.log"; return 1; }
    sha256sum "$c/src/$file.lean" "$c/obj/$file.olean" >"$c/logs/$m.pins"
    printf "strict + kernel: %s\n" "$m"
  }
  while IFS= read -r m; do
    [ -z "$m" ] || check_module "$m"
  done <"$order"
  for m in "$@"; do check_module "$m"; done
' _ "$cap" "$order" "${@:2}"
```


## 復元する既存Leanソース（全文）

非パッケージ依存を下記の順に復元します。Mathlib と依存パッケージは下の固定 Lake 環境を使用。

```text
Coverage
GridBase
Target
Plateau
OfficialCore107
ParametricMiddleRoutesProbe
ParametricLiteralProbe
ParametricPaperOrderProbe
ParametricChildMiddleProbe
```

### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Coverage.lean

モジュール: `Coverage`。復元先: `src/Coverage.lean`。SHA-256: `fd0e2f5c2f8577bdd7264132f9f69882a16fef4372f99a88347c0105890b8679`。

```lean
import Lean

/-!
# Rectangular H3: the exact parameter partition of the manuscript

This module is deliberately independent of Mathlib and tensor algebra.
The deficit is an explicit parameter; the partition holds for every natural deficit.
No geometric statement or certificate is imported as an axiom.
-/
namespace RectangularH3

def L (a b : Nat) : Nat := a + b - 2

def Upper (a b : Nat) : Nat := (a - 1) * (b - 1)

structure Strict (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c < Upper a b

structure Inclusive (a b c : Nat) : Prop where
  first : 4 ≤ a
  ordered₁ : a ≤ b
  ordered₂ : b < c
  upper : c ≤ Upper a b

theorem inclusive_cases {a b c : Nat} (h : Inclusive a b c) :
    Strict a b c ∨ c = Upper a b := by
  rcases Nat.lt_or_eq_of_le h.upper with hlt | heq
  · exact Or.inl ⟨h.first, h.ordered₁, h.ordered₂, hlt⟩
  · exact Or.inr heq

/-- Section 4 uses arguments with addition in place of Nat subtraction.
For example, lower means c+6 ≤ 2L and upper means 2L ≤ c+5. -/
inductive Piece (a b c E : Nat) : Prop where
  | firstAxes (ha : a ≤ 12) : Piece a b c E
  | largeFirst (ha : 48 ≤ a) : Piece a b c E
  | smallWide (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 65 ≤ b) : Piece a b c E
  | early (hc : c ≤ L a b + 4) : Piece a b c E
  | smallDeficit (hE : E ≤ 3 * b) : Piece a b c E
  | smallLower (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 64)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) :
      Piece a b c E
  | smallUpper34 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : b ≤ 34)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | smallUpper35 (ha : 13 ≤ a) (ha' : a ≤ 24) (hb : 35 ≤ b) (hb' : b ≤ 64)
      (hc : 2 * L a b ≤ c + 5) (hE : 3 * b < E) : Piece a b c E
  | outer (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 400 * a ≤ b) : Piece a b c E
  | braid (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b) (hb' : b < 400 * a)
      (hc : L a b + 5 ≤ c) (hc' : c ≤ L a b + b) : Piece a b c E
  | projective (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : 4 * a ≤ b)
      (hc : L a b + b < c) : Piece a b c E
  | centered (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : L a b + 5 ≤ c) (hc' : c + 6 ≤ 2 * L a b) : Piece a b c E
  | upper47 (ha : 25 ≤ a) (ha' : a ≤ 47) (hb : b < 4 * a)
      (hc : 2 * L a b ≤ c + 5) : Piece a b c E

/-- The covering partition has no omitted integer seam. -/
theorem partition (a b c E : Nat) : Piece a b c E := by
  by_cases h₁ : a ≤ 12
  · exact .firstAxes h₁
  by_cases h₂ : 48 ≤ a
  · exact .largeFirst h₂
  by_cases hr : c ≤ L a b + 4
  · exact .early hr
  by_cases he : E ≤ 3 * b
  · exact .smallDeficit he
  have hlate : L a b + 5 ≤ c := by omega
  by_cases hs : a ≤ 24
  · have ha : 13 ≤ a := by omega
    by_cases hw : 65 ≤ b
    · exact .smallWide ha hs hw
    have hb : b ≤ 64 := by omega
    by_cases hlow : c + 6 ≤ 2 * L a b
    · exact .smallLower ha hs hb hlate hlow
    have hup : 2 * L a b ≤ c + 5 := by omega
    by_cases hb34 : b ≤ 34
    · exact .smallUpper34 ha hs hb34 hup (by omega)
    · exact .smallUpper35 ha hs (by omega) hb hup (by omega)
  · have ha : 25 ≤ a := by omega
    have ha' : a ≤ 47 := by omega
    by_cases ho : 400 * a ≤ b
    · exact .outer ha ha' ho
    by_cases hw : 4 * a ≤ b
    · by_cases ht : c ≤ L a b + b
      · exact .braid ha ha' hw (by omega) hlate ht
      · exact .projective ha ha' hw (by omega)
    · by_cases hlow : c + 6 ≤ 2 * L a b
      · exact .centered ha ha' (by omega) hlate hlow
      · exact .upper47 ha ha' (by omega) (by omega)

theorem early_split {l c : Nat} (h : c ≤ l + 4) :
    c < l ∨ c = l ∨ c = l + 1 ∨ c = l + 2 ∨ c = l + 3 ∨ c = l + 4 := by
  omega

#print axioms inclusive_cases
#print axioms partition
#print axioms early_split

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/GridBase.lean

モジュール: `GridBase`。復元先: `src/GridBase.lean`。SHA-256: `86d487adbeac2a0cae1d20580799f2e4d17532cff6d2e92acfa1a1ebc0b46c01`。

```lean
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Reused from the merged upstream reduction R1, blob 34ef7941b6dc9418c877acd25fef135c4b446715.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.lean
Apache-2.0; original contributors retain credit. Only namespace renamed for
standalone research CI; this is not a new mathematical result. -/

namespace ResearchVerification.Friedland.BoundedGrid.Grid

open MvPolynomial

/-- A nonzero polynomial of total degree at most `D` has a nonzero value on
`{0, …, D}` in each coordinate, even if the ambient variable type is infinite. -/
lemma nonvanishing {V : Type*} (P : MvPolynomial V ℂ) (D : ℕ)
    (hP : P ≠ 0) (hd : P.totalDegree ≤ D) :
    ∃ v : V → Fin (D+1), eval (fun i => ((v i).val : ℂ)) P ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨n,f,hf,Q,rfl⟩ := exists_fin_rename P
  apply hP
  suffices hQ : Q=0 by rw [hQ,map_zero]
  let castGrid : Fin (D+1) ↪ ℂ := ⟨fun j => (j.val : ℂ),fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  let S : Finset ℂ := Finset.univ.map castGrid
  apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S)
  · intro i
    have hq := (degreeOf_le_totalDegree (rename f Q) (f i)).trans hd
    rw [degreeOf_rename_of_injective hf] at hq
    simpa [S] using Nat.lt_succ_of_le hq
  · intro x hx
    have hhit (i : Fin n) : ∃ j : Fin (D+1), castGrid j=x i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (hx i)
      exact ⟨j,hj⟩
    choose u hu using hhit
    let v := Function.extend f u (fun _ => (0 : Fin (D+1)))
    have he : (fun i => ((v i).val : ℂ)) ∘ f=x := by
      funext i
      change ((Function.extend f u (fun _ => (0 : Fin (D+1))) (f i)).val : ℂ) = x i
      rw [hf.extend_apply]
      exact hu i
    simpa only [eval_rename,he] using hall v

/-- A degree bound on each entry bounds the determinant through the Leibniz formula. -/
lemma degree_det {I V : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial V ℂ))
    (d : ℕ) (hd : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ d*Fintype.card I := by
  classical
  have ci (z : ℤ) : ((z : MvPolynomial V ℂ)).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ) z,totalDegree_C]
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul _ _).trans
  rw [ci,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  exact (Finset.sum_le_sum (fun i _ => hd (σ i) i)).trans_eq (by simp [Nat.mul_comm])

/-- A surjective specialization of an entrywise quadratic matrix can be chosen with
all parameter coordinates integers between zero and twice the number of rows. -/
lemma quadratic_matrix {I J V : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (x₀ : V → ℂ) (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ v : V → Fin (2*Fintype.card I+1),
      Function.Surjective (M.map (eval (fun i => ((v i).val : ℂ)))).mulVec := by
  classical
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let L := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have hs (x : V → ℂ) : eval x L.det = (M.map (eval x)*B).det := by
    have hb : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x)=B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det,RingHom.mapMatrix_apply,show L = _ from rfl,Matrix.map_mul,hb]
  have h₁ : eval x₀ L.det=1 := by rw [hs,hB,Matrix.det_one]
  have hn : L.det≠0 := by intro h; rw [h,map_zero] at h₁; exact zero_ne_one h₁
  have hd : L.det.totalDegree ≤ 2*Fintype.card I := by
    apply degree_det
    intro i j
    change (∑ k, M i k * C (B k j)).totalDegree ≤ 2
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C,add_zero] using hm i k)
  obtain ⟨v,hv⟩ := nonvanishing L.det _ hn hd
  refine ⟨v,?_⟩
  let x : V → ℂ := fun i => ((v i).val : ℂ)
  have hdet : (M.map (eval x)*B).det≠0 := hs x ▸ hv
  have hsur : Function.Surjective (M.map (eval x)*B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  intro y
  obtain ⟨u,hu⟩ := hsur y
  exact ⟨B.mulVec u,(Matrix.mulVec_mulVec _ _ _).trans hu⟩

end ResearchVerification.Friedland.BoundedGrid.Grid

namespace ResearchVerification.Friedland.BoundedGrid

/-- One complex spanning tangent configuration gives a configuration whose
factor coordinates are integers between zero and twice the tensor dimension. -/
theorem bounded_of_witness {a b c r : ℕ} (h :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k) +
          x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    ∃ x : Fin r → Fin a → Fin (2*(a*b*c)+1), ∃ y : Fin r → Fin b → Fin (2*(a*b*c)+1),
      ∃ z : Fin r → Fin c → Fin (2*(a*b*c)+1), ∀ T : Fin a → Fin b → Fin c → ℂ,
        ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k)) := by
  classical
  let I := Fin a × Fin b × Fin c
  let J := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))
  let M : Matrix I J (MvPolynomial J ℂ) := fun (i,j,k) (t,s) =>
    match s with
    | .inl v => if v=i then MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inl v) => if v=j then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inr k)) else 0
    | .inr (.inr v) => if v=k then MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) else 0
  have degree (s t : J) : ((MvPolynomial.X s : MvPolynomial J ℂ)*MvPolynomial.X t).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hm : ∀ i j, (M i j).totalDegree ≤ 2 := by
    rintro ⟨i,j,k⟩ ⟨t,v|v|v⟩ <;> simp only [M] <;> split <;> first | apply degree | simp
  have action (p q : J → ℂ) (i : Fin a) (j : Fin b) (k : Fin c) :
      (M.map (MvPolynomial.eval p)).mulVec q (i,j,k) = ∑ t : Fin r,
        (q (t,.inl i)*(p (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(q (t,.inr (.inl j))*p (t,.inr (.inr k))) +
         p (t,.inl i)*(p (t,.inr (.inl j))*q (t,.inr (.inr k)))) := by
    change (∑ s : J, MvPolynomial.eval p (M (i,j,k) s)*q s) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [M,apply_ite,ite_mul,Finset.sum_ite_eq']
    ring
  let pack (x : Fin r → Fin a → ℂ) (y : Fin r → Fin b → ℂ) (z : Fin r → Fin c → ℂ) : J → ℂ :=
    fun (t,s) => s.elim (x t) (Sum.elim (y t) (z t))
  obtain ⟨x,y,z,hspan⟩ := h
  have hs : Function.Surjective (M.map (MvPolynomial.eval (pack x y z))).mulVec := by
    intro T
    obtain ⟨u,v,w,hu⟩ := hspan fun i j k => T (i,j,k)
    refine ⟨pack u v w,?_⟩
    funext ⟨i,j,k⟩
    rw [action]
    exact (hu i j k).symm
  have hcard : Fintype.card I = a*b*c := by simp [I,Nat.mul_assoc]
  obtain ⟨g₀,hg₀⟩ := Grid.quadratic_matrix M hm (pack x y z) hs
  let g (s : J) : Fin (2*(a*b*c)+1) := Fin.cast (congrArg (fun n => 2*n+1) hcard) (g₀ s)
  have hg : Function.Surjective (M.map (MvPolynomial.eval (fun s => ((g s).val : ℂ)))).mulVec := hg₀
  refine ⟨fun t i => g (t,.inl i), fun t j => g (t,.inr (.inl j)), fun t k => g (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨q,hq⟩ := hg (fun s => T s.1 s.2.1 s.2.2)
  refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)), fun t k => q (t,.inr (.inr k)), ?_⟩
  intro i j k
  exact (congrFun hq (i,j,k)).symm.trans (action _ q i j k)

end ResearchVerification.Friedland.BoundedGrid

#print axioms ResearchVerification.Friedland.BoundedGrid.bounded_of_witness
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Target.lean

モジュール: `Target`。復元先: `src/Target.lean`。SHA-256: `82fcfd1e068796a23e5d5f460ecfe04a19a7f36819283bdfc5db641c88d81c4b`。

```lean
import Coverage
import GridBase
import Mathlib.Algebra.Order.Floor.Div

/-!
# Rectangular H3: day-one assembly against the exact bounded-grid target

The inputs below are explicit propositions, not axioms or admitted lemmas.
This file proves that their genuine complex tangent witnesses imply the literal
official grid statement. Formalizing the individual geometric inputs remains
separate. See the manuscript's Proposition 2 and Section 4.
-/

namespace RectangularH3

open scoped Nat BigOperators

def expected (a b c : Nat) : Nat :=
  a * b * c ⌈/⌉ (a + b + c - 2)

def deficit (a b c : Nat) : Nat := a * b - expected a b c

def ComplexSpan (a b c r : Nat) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
          x t i * (v t j * z t k) + x t i * (y t j * w t k))

def GridSpan (a b c r : Nat) : Prop :=
  let D := 2 * (a * b * c) + 1
  ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
        ∀ i j k, T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
          ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- The literal official H3 target, not a generic-rank paraphrase. -/
def H3Exact : Prop :=
  ∀ a b c : Nat, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D,
    ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

/-- Reused arbitrary-three-axis grid interpolation; both the bound and
the quantifier order are exactly those of the official target. -/
theorem grid_of_complex {a b c r : Nat} (h : ComplexSpan a b c r) :
    GridSpan a b c r :=
  ResearchVerification.Friedland.BoundedGrid.bounded_of_witness h

theorem exact_iff_grid :
    H3Exact ↔ ∀ a b c : Nat, Strict a b c → GridSpan a b c (expected a b c) := by
  constructor
  · intro h a b c h₀
    exact h a b c h₀.first h₀.ordered₁ h₀.ordered₂ h₀.upper
  · intro h a b c ha hab hbc hc
    exact h a b c ⟨ha, hab, hbc, hc⟩

abbrev SpanAt (a b c : Nat) : Prop := ComplexSpan a b c (expected a b c)

/-- Exactly the sufficient-region statements required by the manuscript's
coverage theorem. This structure has no inhabitant asserted here. -/
structure PaperInputs : Prop where
  firstAxes : ∀ {a b c}, Strict a b c → a ≤ 12 → SpanAt a b c
  largeFirst : ∀ {a b c}, Strict a b c → 48 ≤ a → SpanAt a b c
  smallWide : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 65 ≤ b → SpanAt a b c
  early : ∀ {a b c}, Strict a b c → c ≤ L a b + 4 → SpanAt a b c
  smallDeficit : ∀ {a b c}, Strict a b c → deficit a b c ≤ 3 * b → SpanAt a b c
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  outer : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 400 * a ≤ b → SpanAt a b c
  braid : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b → b < 400 * a →
    L a b + 5 ≤ c → c ≤ L a b + b → SpanAt a b c
  projective : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → 4 * a ≤ b →
    L a b + b < c → SpanAt a b c
  centered : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  upper47 : ∀ {a b c}, Strict a b c → 25 ≤ a → a ≤ 47 → b < 4 * a →
    2 * L a b ≤ c + 5 → SpanAt a b c

theorem span_of_paper_inputs (p : PaperInputs) {a b c : Nat} (h : Strict a b c) :
    SpanAt a b c := by
  cases partition a b c (deficit a b c) with
  | firstAxes ha => exact p.firstAxes h ha
  | largeFirst ha => exact p.largeFirst h ha
  | smallWide ha ha' hb => exact p.smallWide h ha ha' hb
  | early hc => exact p.early h hc
  | smallDeficit hE => exact p.smallDeficit h hE
  | smallLower ha ha' hb hc hc' => exact p.smallLower h ha ha' hb hc hc'
  | smallUpper34 ha ha' hb hc he => exact p.smallUpper34 h ha ha' hb hc he
  | smallUpper35 ha ha' hb hb' hc he => exact p.smallUpper35 h ha ha' hb hb' hc he
  | outer ha ha' hb => exact p.outer h ha ha' hb
  | braid ha ha' hb hb' hc hc' => exact p.braid h ha ha' hb hb' hc hc'
  | projective ha ha' hb hc => exact p.projective h ha ha' hb hc
  | centered ha ha' hb hc hc' => exact p.centered h ha ha' hb hc hc'
  | upper47 ha ha' hb hc => exact p.upper47 h ha ha' hb hc

theorem official_of_paper_inputs (p : PaperInputs) : H3Exact :=
  exact_iff_grid.mpr (fun _ _ _ h => grid_of_complex (span_of_paper_inputs p h))

#print axioms grid_of_complex
#print axioms exact_iff_grid
#print axioms span_of_paper_inputs
#print axioms official_of_paper_inputs

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-16/paper/Lean/Plateau.lean

モジュール: `Plateau`。復元先: `src/Plateau.lean`。SHA-256: `e05e9ca1bd4d780c286a7e61aea5d75765508caab0acc23989efc86c46e84ad6`。

```lean
import Target

/-! Manuscript Lemma 4: the unchanged-rank projection step, and the
ceiling calculation at the inclusive endpoint. The boundary geometry is
not assumed or asserted here. -/

namespace RectangularH3

open scoped Nat BigOperators

theorem ceil_eq_iff {n d r : Nat} (hd : 0 < d) (hr : 0 < r) :
    n ⌈/⌉ d = r ↔ d * (r - 1) < n ∧ n ≤ d * r := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      have : n ⌈/⌉ d ≤ r - 1 := (_root_.ceilDiv_le_iff_le_mul hd).2 hle
      omega
    · exact (_root_.ceilDiv_le_iff_le_mul hd).1 (le_of_eq h)
  · rintro ⟨hlo, hhi⟩
    have hu : n ⌈/⌉ d ≤ r := (_root_.ceilDiv_le_iff_le_mul hd).2 hhi
    by_contra hne
    have hh : n ⌈/⌉ d ≤ r - 1 := by omega
    have : n ≤ d * (r - 1) := (_root_.ceilDiv_le_iff_le_mul hd).1 hh
    omega

/-- Natural-number version of the interval inequalities, with denominators
cleared. In the manuscript E>0 then gives the closed interval by division. -/
theorem critical_plateau {a b c r : Nat} (h₁ : 2 ≤ a + b) (hr : 0 < r)
    (hmax : r ≤ a*b) (hd : 0 < L a b + c) :
    expected a b c = r ↔
      (r-1) * L a b < (a*b-r+1) * c ∧ (a*b-r) * c ≤ r * L a b := by
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hsplit₁ : a*b*c = (r-1)*c+(a*b-r+1)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hsplit₂ : a*b*c = r*c+(a*b-r)*c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hp₁ : (L a b+c)*(r-1) = (r-1)*L a b+(r-1)*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  have hp₂ : (L a b+c)*r = r*L a b+r*c := by
    rw [Nat.mul_comm (L a b+c), Nat.mul_add]
  unfold expected
  rw [hden, ceil_eq_iff hd hr, hp₁, hp₂]
  constructor
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁] at hlo
      omega
    · rw [hsplit₂] at hhi
      omega
  · rintro ⟨hlo,hhi⟩
    constructor
    · rw [hsplit₁]
      omega
    · rw [hsplit₂]
      omega

/-- Coordinate projection suffices for the preserved-number-of-labels
argument; a general linear projection is not needed for this interface. -/
theorem span_project_last {a b c c' r : Nat} (hc : c' ≤ c)
    (h : ComplexSpan a b c r) : ComplexSpan a b c' r := by
  classical
  obtain ⟨x,y,z,hspan⟩ := h
  let emb : Fin c' → Fin c := Fin.castLE hc
  refine ⟨x, y, fun t k => z t (emb k), ?_⟩
  intro T
  let extended : Fin a → Fin b → Fin c → ℂ :=
    fun i j k => if hk : k.val < c' then T i j ⟨k.val,hk⟩ else 0
  obtain ⟨u,v,w,hw⟩ := hspan extended
  refine ⟨u,v,fun t k => w t (emb k), ?_⟩
  intro i j k
  simpa [extended,emb,k.isLt] using hw i j (emb k)

theorem grid_on_smaller_critical_plateau {a b c c' : Nat} (hc : c' ≤ c)
    (he : expected a b c' = expected a b c) (h : SpanAt a b c) :
    GridSpan a b c' (expected a b c') := by
  rw [he]
  exact grid_of_complex (span_project_last hc h)

/-- Arithmetic only: at the inclusive boundary the critical number of
labels is c+1. This is independent of the existence of a tangent witness. -/
theorem inclusive_expected {a b c : Nat} (ha : 4 ≤ a) (hb : a ≤ b)
    (hc : c = Upper a b) : expected a b c = c + 1 := by
  have hsplit : a*b = (a-1)*(b-1) + (a-1) + (b-1) + 1 := by
    calc
      a*b = ((a-1)+1)*((b-1)+1) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  have hprod : a*b = L a b + c + 1 := by unfold L Upper at *; omega
  have hden : a+b+c-2 = L a b+c := by unfold L; omega
  have hd : 0 < L a b+c := by unfold L; omega
  have hcd : c ≤ L a b + c := Nat.le_add_left c (L a b)
  have hcpos : 0 < c := by
    rw [hc]
    unfold Upper
    exact Nat.mul_pos (by omega) (by omega)
  have hn : a*b*c = (L a b+c)*c+c := by rw [hprod, Nat.add_mul, Nat.one_mul]
  unfold expected
  rw [hden, ceil_eq_iff hd (by omega), Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, hn]
  constructor
  · omega
  · omega

#print axioms ceil_eq_iff
#print axioms critical_plateau
#print axioms span_project_last
#print axioms grid_on_smaller_critical_plateau
#print axioms inclusive_expected

end RectangularH3
```


### Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave107/Reverse/OfficialCore107.lean

モジュール: `OfficialCore107`。復元先: `src/OfficialCore107.lean`。SHA-256: `6ab678e9ce5c8601e0bb7bbc9df381de91152c41e9cf64f8d9f56471c4f58f48`。

```lean
import Plateau

/-! The ceiling is evaluated at the literal format.  One may project only
from a larger c having *the same* rank.  The witness is first regarded as
complex; after projection the existing interpolation theorem reselects the
smaller bounded grid, rather than silently reusing an oversized grid.
Domain P can be the whole strict interior, or the live upstream child. -/
namespace RectangularH3.Backwards107
open scoped Nat BigOperators

abbrev Scope := Nat → Nat → Nat → Prop
abbrev Goal (a b c : Nat) := GridSpan a b c (expected a b c)
def All (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Goal a b c

/-- End of a consecutive critical-rank plateau within P. The P check is
essential if a carved-out format interrupts a plateau. -/
def Cap (P : Scope) (a b c : Nat) : Prop :=
  c + 1 < Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c

def Ends (P : Scope) : Prop :=
  ∀ a b c, Strict a b c → P a b c → Cap P a b c → Goal a b c

private theorem reach {P : Scope} {a b : Nat} (n : Nat) :
    ∀ c, Strict a b c → P a b c → Upper a b ≤ c+n →
    ∃ d, c ≤ d ∧ Strict a b d ∧ P a b d ∧ Cap P a b d ∧
      expected a b d = expected a b c := by
  induction n with
  | zero =>
    intro c hs _ hn
    have := hs.upper
    omega
  | succ n ih =>
    intro c hs hp hn
    by_cases hc : Cap P a b c
    · exact ⟨c,le_rfl,hs,hp,hc,rfl⟩
    unfold Cap at hc
    push Not at hc
    obtain ⟨h1,hp1,he⟩ := hc
    have hb := hs.ordered₂
    obtain ⟨d,hcd,hd,pd,cd,ed⟩ :=
      ih (c+1) ⟨hs.first,hs.ordered₁,by omega,h1⟩ hp1 (by omega)
    exact ⟨d,by omega,hd,pd,cd,ed.trans he⟩

theorem all_iff_ends {P : Scope} : All P ↔ Ends P := by
  constructor
  · intro h a b c hs hp _
    exact h a b c hs hp
  intro h a b c hs hp
  obtain ⟨d,hcd,hd,pd,cd,ed⟩ := reach (Upper a b) c hs hp (by omega)
  apply grid_on_smaller_critical_plateau hcd ed.symm
  obtain ⟨x,y,z,hspan⟩ := h a b d hd pd cd
  exact ⟨fun t i => ((x t i).val : ℂ), fun t j => ((y t j).val : ℂ),
    fun t k => ((z t k).val : ℂ), hspan⟩

def full : Scope := fun _ _ _ => True

theorem official_iff_ends : H3Exact ↔ Ends full := by
  rw [exact_iff_grid, ← all_iff_ends]
  exact ⟨fun h a b c hs _ => h a b c hs, fun h a b c hs => h a b c hs trivial⟩

/-- Literal four exclusions of H3.R1.H2; the H2 here is a child of H3. -/
def child : Scope := fun a b c =>
  (a,c) ≠ (4,b+1) ∧ (a,c) ≠ (5,b+1) ∧
  (∀ k : Nat, (a,b,c) ≠ (4,2*k,2*k+2)) ∧
  (∀ k : Nat, (a,b,c) ≠ (6,2*k,2*k+4))

#print axioms all_iff_ends
#print axioms official_iff_ends
end RectangularH3.Backwards107
```


### RECT-H3-External-Kit.tar.gz!/BASE/src/ParametricMiddleRoutesProbe.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `ParametricMiddleRoutesProbe`。復元先: `src/ParametricMiddleRoutesProbe.lean`。SHA-256: `87e966119f2468b08a7e7c3621508636553693a1bbffedefdd3f436f8a26ebe0`。

```lean
import OfficialCore107


/-! A residual proof API, NOT an inhabitant of it. Every geometric output
is the actual official integer-grid witness at the actual critical rank.
A later case never has to cover a point already assigned to an earlier case.
All logical arrows used to assemble a proof go from local witnesses to
the official goal. The reverse implication is only a necessity check. -/
namespace RectangularH3.Backwards107.Parametric

variable {tail : Nat → Nat → Prop}

/-- The pinned three signatures of PaperInputs, verbatim. -/
structure Middle : Prop where
  smallLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
    L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c
  smallUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c
  smallUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
    2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c

/-- A cap is only charged if the available third-gap proofs do not
automatically handle it. The third gap is c = L+3 = a+b+1. -/
structure Need (tail : Nat → Nat → Prop) (P : Scope) (a b c : Nat) : Prop where
  strict : Strict a b c
  active : P a b c
  cap : Cap P a b c
  third : c = a+b+1 → tail a b

/-- Common guards imposed before any of the width geometries. -/
structure Late (tail : Nat → Nat → Prop) (P : Scope) (a b c : Nat) : Prop extends Need tail P a b c where
  row : 13 ≤ a
  gap : L a b + 5 ≤ c
  cost : 3*b < deficit a b c

/-- Witnesses required *only* on the disjoint residual cells.  No full
PaperInputs, upper equality, lower generic-rank claim, or comparison
theorem occurs among the assumptions. -/
structure OpenCells (tail : Nat → Nat → Prop) (P : Scope) : Prop where
  firstAxes : ∀ {a b c}, Need tail P a b c → a ≤ 12 → Goal a b c
  early : ∀ {a b c}, Need tail P a b c → 13 ≤ a → c ≤ L a b + 4 → Goal a b c
  smallDeficit : ∀ {a b c}, Need tail P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late tail P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late tail P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c

private theorem dispatch {P : Scope} (m : Middle) (r : OpenCells tail P)
    {a b c : Nat} (h : Need tail P a b c) : Goal a b c := by
  by_cases hs : a ≤ 12
  · exact r.firstAxes h hs
  have ha : 13 ≤ a := by omega
  by_cases he : c ≤ L a b + 4
  · exact r.early h ha he
  have hg : L a b + 5 ≤ c := by omega
  by_cases hd : deficit a b c ≤ 3*b
  · exact r.smallDeficit h ha hg hd
  have ht : 3*b < deficit a b c := by omega
  have hl : Late tail P a b c := ⟨h,ha,hg,ht⟩
  by_cases hu : 48 ≤ a
  · exact r.largeFirst hl hu
  have h47 : a ≤ 47 := by omega
  by_cases h24 : a ≤ 24
  · by_cases hb : 65 ≤ b
    · exact r.smallWide hl h24 hb
    have h64 : b ≤ 64 := by omega
    apply grid_of_complex
    by_cases lo : c+6 ≤ 2*L a b
    · exact m.smallLower h.strict ha h24 h64 hg lo
    have hi : 2*L a b ≤ c+5 := by omega
    by_cases h34 : b ≤ 34
    · exact m.smallUpper34 h.strict ha h24 h34 hi ht
    exact m.smallUpper35 h.strict ha h24 (by omega) h64 hi ht
  have h25 : 25 ≤ a := by omega
  by_cases hw : 400*a ≤ b
  · exact r.outer hl h25 h47 hw
  by_cases hw' : 4*a ≤ b
  · by_cases hb : c ≤ L a b + b
    · exact r.braid hl h25 h47 hw' (by omega) hb
    exact r.projective hl h25 h47 hw' (by omega) (by omega)
  by_cases hb : c+6 ≤ 2*L a b
  · exact r.centered hl h25 h47 (by omega) hb
  exact r.upper47 hl h25 h47 (by omega) (by omega)

/-- Assembly uses only the three archived conclusions and the open cells.
In particular we do not assume that the whole third-gap theorem holds. -/
theorem all_of_cells {P : Scope} (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) (r : OpenCells tail P) : All P := by
  apply all_iff_ends.mpr
  intro a b c hs hp hc
  by_cases ht : c = a+b+1
  · subst c
    apply hThird hs.first hs.ordered₁
    intro htail
    exact dispatch m r ⟨hs,hp,hc,fun _ => htail⟩
  exact dispatch m r ⟨hs,hp,hc,fun e => (ht e).elim⟩

theorem cells_of_all {P : Scope} (h : All P) : OpenCells tail P := by
  constructor <;> intro a b c hclaim <;> intros <;>
    exact h a b c hclaim.strict hclaim.active

theorem official_iff_cells (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) : H3Exact ↔ OpenCells tail full := by
  rw [official_iff_ends, ← all_iff_ends]
  exact ⟨cells_of_all, all_of_cells hThird m⟩

theorem child_iff_cells (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) : All child ↔ OpenCells tail child :=
  ⟨cells_of_all, all_of_cells hThird m⟩

#print axioms all_of_cells
#print axioms official_iff_cells
#print axioms child_iff_cells
end RectangularH3.Backwards107.Parametric
```


### RECT-H3-External-Kit.tar.gz!/BASE/src/ParametricLiteralProbe.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `ParametricLiteralProbe`。復元先: `src/ParametricLiteralProbe.lean`。SHA-256: `67f9a1fc1b54af90548e5b2223716e398fb9c06ae90e9a742e7d864669a7c219`。

```lean
import ParametricMiddleRoutesProbe

/-! Verbatim definitions from the staged OMA reductions, in a private
research namespace. This is not an upstream filing or checker result.
The parent and the open child are deliberately kept distinct. -/
namespace RectangularH3.Backwards107.Parametric.Reference
open scoped Nat BigOperators
variable {tail : Nat → Nat → Prop}

def H3 : Prop := ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

def H2 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a - 1) * (b - 1) →
    (a, c) ≠ (4, b + 1) →
    (a, c) ≠ (5, b + 1) →
    (∀ k : ℕ, (a, b, c) ≠ (4, 2 * k, 2 * k + 2)) →
    (∀ k : ℕ, (a, b, c) ≠ (6, 2 * k, 2 * k + 4)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem strict_literal : H3 = H3Exact := rfl

theorem child_literal : H2 ↔ All child := by
  constructor
  · rintro h a b c hs ⟨h4,h5,h42,h64⟩
    exact h a b c hs.first hs.ordered₁ hs.ordered₂ hs.upper h4 h5 h42 h64
  · intro h a b c ha hab hbc hu h4 h5 h42 h64
    exact h a b c ⟨ha,hab,hbc,hu⟩ ⟨h4,h5,h42,h64⟩

theorem strict_iff_open (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) : H3 ↔ OpenCells tail full :=
  official_iff_cells hThird m

theorem child_iff_open (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) : H2 ↔ OpenCells tail child :=
  child_literal.trans (child_iff_cells hThird m)

#print axioms strict_literal
#print axioms child_literal
#print axioms strict_iff_open
#print axioms child_iff_open
end RectangularH3.Backwards107.Parametric.Reference
```


### RECT-H3-External-Kit.tar.gz!/BASE/src/ParametricPaperOrderProbe.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `ParametricPaperOrderProbe`。復元先: `src/ParametricPaperOrderProbe.lean`。SHA-256: `b8a5709c2b3ab8a29dd6e44b936cefd4fbce8464e0838e252382951524536322`。

```lean
import ParametricLiteralProbe

/-! The paper's *early-first* order, as an equivalent interface to the
archived Lean adapter. This module does not produce any open branch. -/
namespace RectangularH3.Backwards107.Parametric
variable {tail : Nat → Nat → Prop}

structure PaperRows (tail : Nat → Nat → Prop) (P : Scope) : Prop where
  early : ∀ {a b c}, Need tail P a b c → c ≤ L a b + 4 → Goal a b c
  firstAxes : ∀ {a b c}, Need tail P a b c → a ≤ 12 → L a b + 5 ≤ c → Goal a b c
  smallDeficit : ∀ {a b c}, Need tail P a b c → 13 ≤ a → L a b + 5 ≤ c →
    deficit a b c ≤ 3*b → Goal a b c
  largeFirst : ∀ {a b c}, Late tail P a b c → 48 ≤ a → Goal a b c
  smallWide : ∀ {a b c}, Late tail P a b c → a ≤ 24 → 65 ≤ b → Goal a b c
  outer : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 400*a ≤ b → Goal a b c
  braid : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    c ≤ L a b + b → Goal a b c
  projective : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → 4*a ≤ b → b < 400*a →
    L a b + b < c → Goal a b c
  centered : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    c + 6 ≤ 2*L a b → Goal a b c
  upper47 : ∀ {a b c}, Late tail P a b c → 25 ≤ a → a ≤ 47 → b < 4*a →
    2*L a b ≤ c + 5 → Goal a b c

theorem paperRows_iff_openCells {P : Scope} : PaperRows tail P ↔ OpenCells tail P := by
  constructor
  · intro r
    refine ⟨?_, ?_, r.smallDeficit, r.largeFirst, r.smallWide, r.outer,
      r.braid, r.projective, r.centered, r.upper47⟩
    · intro a b c h ha
      by_cases he : c ≤ L a b + 4
      · exact r.early h he
      · exact r.firstAxes h ha (by omega)
    · intro a b c h _ he
      exact r.early h he
  · intro r
    refine ⟨?_, ?_, r.smallDeficit, r.largeFirst, r.smallWide, r.outer,
      r.braid, r.projective, r.centered, r.upper47⟩
    · intro a b c h he
      by_cases ha : a ≤ 12
      · exact r.firstAxes h ha
      · exact r.early h (by omega) he
    · intro a b c h ha _
      exact r.firstAxes h ha

/-- Full strict statement, given three fixed middle witnesses and the
remaining early-first proof obligations. -/
theorem literal_h3_iff_paperRows (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) : Reference.H3 ↔ PaperRows tail full :=
  (Reference.strict_iff_open hThird m).trans paperRows_iff_openCells.symm

/-- The four-exclusion child of H3, not the distinct rectangular H2. -/
theorem literal_child_iff_paperRows (hThird : ∀ {a b : Nat}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1)) (m : Middle) : Reference.H2 ↔ PaperRows tail child :=
  (Reference.child_iff_open hThird m).trans paperRows_iff_openCells.symm

#print axioms paperRows_iff_openCells
#print axioms literal_h3_iff_paperRows
#print axioms literal_child_iff_paperRows
end RectangularH3.Backwards107.Parametric
```


### RECT-H3-External-Kit.tar.gz!/BASE/src/ParametricChildMiddleProbe.lean @ ca9ece560e2d774625be12b8a9508b658dd61c55

モジュール: `ParametricChildMiddleProbe`。復元先: `src/ParametricChildMiddleProbe.lean`。SHA-256: `29c79ece68e9388363e0b7ecbc8b3a1031f59d53fb429a0b21774f08f5b43a19`。

```lean
import ParametricPaperOrderProbe

namespace RectangularH3.Backwards107.Parametric

/-- The three narrow inputs are kept separate, so consumers can audit the
provenance of each actual SpanAt theorem without imposing them on the other cells. -/
theorem reference_child_of_narrow_and_residual_probe {tail : ℕ → ℕ → Prop}
    (hThird : ∀ {a b : ℕ}, 4 ≤ a → a ≤ b →
      (tail a b → Goal a b (a+b+1)) → Goal a b (a+b+1))
    (hLower : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 64 →
      L a b + 5 ≤ c → c + 6 ≤ 2 * L a b → SpanAt a b c)
    (hUpper34 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → b ≤ 34 →
      2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c)
    (hUpper35 : ∀ {a b c}, Strict a b c → 13 ≤ a → a ≤ 24 → 35 ≤ b → b ≤ 64 →
      2 * L a b ≤ c + 5 → 3 * b < deficit a b c → SpanAt a b c)
    (other : PaperRows tail child) : Reference.H2 :=
  (literal_child_iff_paperRows hThird ⟨hLower,hUpper34,hUpper35⟩).mpr other

#print axioms reference_child_of_narrow_and_residual_probe
end RectangularH3.Backwards107.Parametric
```
