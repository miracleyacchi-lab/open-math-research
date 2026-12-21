# 最新累積根から逆算した残存義務

基準P21は指定SHA 1ea9c545a500e2a92309b6b3f01d7033b2d75030、実際の開始P22は00bb6e55fba29096589ae71990f7bad9d45983b7。根の型・差分の確認は BASELINE-P22.md。

`Ends P` は `∀ a b c, Strict a b c → P a b c → Cap P a b c → GridSpan a b c (expected a b c)`。
`Cap P a b c` は `c+1<Upper a b → P a b (c+1) → expected a b (c+1) ≠ expected a b c`。
`afterHit P hit` の定義は `P ∧ Cap P ∧ ¬hit`。既存祖先の `Cap full` を維持し、さらに変換後の `Cap` を実際に消費する。

凍結 Coverage.partition 候補と最新 `Strict∧Scope∧Cap Scope` の交差であり、旧カタログ件数を現行残量とはみなさない。各行は重なり得る。

| 既存枝 | 現行に残る出口と未供給入力 | 既存・新規の選択 |
|---|---|---|
| firstAxes（a≤12） | SIX_ONE 等を除いた原ロスターの接全射 | V18 8.8（5≤a≤11）、旧7.32・上側・中央・有限Uを分離。付録Uから必要な物理代表だけ選ぶ。 |
| largeFirst（48≤a） | 実配分または同一商の指定と接触矛盾 | V18 8.12/8.15/8.17の閾値を照合。8.13–16の一般微分・原配置の入力が未供給。 |
| smallWide（13≤a≤24、65≤b） | 中央は共通第二因子と容量・配送、上側は同一点の接触排除 | V18 8.4を8.36–55・付録Tと7.27に分ける。数値条件だけではGridSpanなし。 |
| early（c≤L+4） | 短い第三辺の残存物理点、または第三ギャップの実配送 | 7.32(4)の幅条件、残りのS.3–5、一般G9/G2は別入口。A17の実証人は該当点に限る。実balanced quotaで覆う範囲は最新Scopeから先に除く。 |
| smallDeficit（E≤3b） | HIGHER/FIVECORE/POLESと小欠損幾何、BAND・D8の実単射 | t=0予算の整数化はP21の判定簡素化であって新Hitではない。他の幾何仮定を落とさない。BAND M.2 / D8 6.79は別配置。 |
| smallLower（13≤a≤24,b≤64,L+5≤c≤2L−6） | 旧7.32(2)の予約・同時配置と実列単射 | §7.76–84／付録S。8.4の紙面上の結論は別のLean証明ではない。 |
| smallUpper34 / smallUpper35（同a、幅≤34／35–64、2L≤c+5、3b<E） | 同一配置での幾何・容量・階数 | 7.32(2)または7.27の読戻し。幅ごとの真正入力を供給。 |
| outer（25≤a≤47,400a≤b） | 同一パラメータの全受信先の実配置 | V18 8.15の幅閾値には入るが§8.81–89の共通列指定のLean出口が必要。 |
| braid（25≤a≤47,4a≤b<400a,L+5≤c≤L+b） | 同一実ラベルへの輸送と共有費用を含む全射 | V18 §9.3の広幅中央は分類であり証明ではない。8.15/17との実交差だけを代替候補とする。 |
| projective（25≤a≤47,4a≤b,L+b<c） | 実記録・商・費用が同じ物理点に属すること | c>L+b と c≥2L−5 を同一視しない。 |
| centered（25≤a≤47,b<4a,L+5≤c≤2L−6） | 同じPlan.paintから配送・容量・接生成 | CENTERED 7形式は再走しない。G29にV18 8.18の混合8/9切片が写るが、同一接行列への読み戻しは未受理。 |
| upper47（25≤a≤47,b<4a,2L≤c+5） | 117鍵の同一raw配置、実階数からの出口 | 全件必要と仮定せず最新Scopeと交差。他の紙面閾値を使うには先に実入力を供給。 |


既存のHIGHER最小k算術は旧静的予算条件との同値であり、新規幾何と重複計上しない。D2/D7/D9、SIX_ONE、387、Pencil/Spare/Matching、広幅非Four等は既存祖先。aまたはbのrへの整除を理由に旧Spareを再証明しない。

## 新しい累積切断
- P23: `scopeAfterA17Last2232 = afterHit scopeAfterA17Next62018 wingA17LastHit2232`。新点は (17,64,82) のみ。
- P24: `scopeAfterBalancedQuotas2232 = afterHit scopeAfterA17Last2232 balancedQuotaHit2232`。旧広幅の十分条件を足さず、a≥25, floor(b/2)≥348, 真正なrank窓、各受け手の点数・容量・余裕の全条件がある領域を実消費。非空性は旧P23でliveの (117,696,814;40792) で厳格・独立合格。候補の数を現行範囲の件数と呼ばない。
- P24のBAND(13,13,95)、D8(13,38,375)、G29(25,47,75)については旧P23のlive証拠を輸送し、b<696から新quota hitを否定。後続の新切断が実受理されるまでは三点とも正式義務。
- 最終P25: `scopeAfterBalancedD8Paper2232 = afterHit scopeAfterBalancedQuotas2232 d8PaperHit2232`。最新root `RectangularH3.Backwards107.official_after_balanced_d8_paper_2232 : H3Exact ↔ Ends scopeAfterBalancedD8Paper2232`。D8 fixed GridSpanと369–375の輸送を実消費し、P24で生きていたc375を除く。もともと同階数の左側369–374は追加のlive端点ではない。上の表のD8は未供給義務から外し、別のD8幅については同じ証人があるとはみなさない。旧D8の大小行列の未検証79,030必要成分は今回の固定点には不要。BANDとG29は異なる(a,b)のため除外に含まれない。
