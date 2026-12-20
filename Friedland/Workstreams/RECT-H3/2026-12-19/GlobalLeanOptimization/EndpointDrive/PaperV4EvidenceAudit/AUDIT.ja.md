# 長方形H3 第4版後の照合監査（原稿・Lean 両面）

## 読み方と結論

**異なる文書の状態を分離する。** 406860fの英語統合稿 §§1–2,4 は、引用先の証明を用いた全域閉鎖を主張する。一方、5b712486の逆算監査稿 §冒頭, §§6–7 は局所論証の独立確定を主張しない。ebd50eceの「最終設計 第4版」は2行目および§7末尾で、終了したのは設計段階であり、数学・Lean証明の完了とは別と明記する。各稿を上書きしない。紙面の成立宣言をそのままLean合格にせず、第4版の旧Cを新Dへ機械的に移さない。

今回の分類は **A**＝指定した紙面の論証を確認、該当範囲のLean化が残る、**B**＝省略を指名した既存論証で補完できる、**C**＝Lean実装済みで検証または統合が残る、**D**＝原稿に実質的欠落を根拠付きで特定、**E**＝定義・範囲・引用連鎖の照合未了。**K**はstrict/独立カーネル済みの明示範囲のみ。分岐の中の責務ごとに付す。Kな条件付き定理を、その仮定のKとしない。有限体・整数再生はLeanとは別。見つけた旧誤式・不採用の抽象反例は「修正・禁止」欄で扱う。**現在照合した範囲に、新Dとして確定した未修正の欠落はない。Eが残るため、統合稿に欠落がないことまで認定しない。**

主参照は [統合稿406860f](https://github.com/miracleyacchi-lab/open-math-research/tree/406860f29b06ae98dba887dbed753496ea0803d/Friedland/Workstreams/RECT-H3/2026-12-16/complete-rectangular-h3)、[統合日本語稿§4–5・13行](https://github.com/miracleyacchi-lab/open-math-research/blob/c6cab75e84e4975c24e842bc53fe0d92b6df7419/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3-Integrated/Main/PROOF.ja.md#L38-L65)、[第4版§§1–7](https://github.com/miracleyacchi-lab/open-math-research/blob/c6cab75e84e4975c24e842bc53fe0d92b6df7419/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/Phase4/FINAL-DESIGN.ja.md)、[実Lean型ログ](https://github.com/miracleyacchi-lab/open-math-research/blob/c6cab75e84e4975c24e842bc53fe0d92b6df7419/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/BackwardReoptimization20261220/EXACT-TYPES.log)。ページ番号でなく、版固定の節・行・宣言名を用いる。

## 根・定義の索引

- 公式は Strict 4≤a≤b<c<(a−1)(b−1)。L=a+b−2、R=⌈abc/(L+c)⌉、E=ab−R、標点の座標は0〜2abc。単一標点を先に取り、その点で全テンソルの複素速度を選ぶ。上端等号、一般階数下界は別命題。再生した同階数の大きな c の座標を流用せず、射影後に対象寸法で再格子化する（逆算監査稿 §§1–4、v4 §1、ProjectedTangent）。c⋅b⋅a の対象を置き換えない。
- 統合紙第4行とLeanの smallWide、第13行と largeFirst が対応する。番号順の違いは命題差でない。PaperRows の旧アダプタの10欄は Phase3/TYPES-v3 の L312–327。現行 Parametric.PaperRows tail P では Need.tail が c=a+b+1 の暗黙の供給条件。Late は先行条件を含む。Middleの狭幅3は別入力。smallLower の Lean 型は E>3b を不要とする、紙の下側より広い型であり、逆向きの範囲推論はしない。
- **K/C**：ActualNarrowChild.actual_narrow_middle_endpoint : Middle と exact_parent_iff_residual_after_narrow。完全H3には tail 条件から第三ギャップを消費する hThird と PaperRows tail full の実供給が必要。Reference.H2 の child はここから除外枝を引いた公式子命題であり、別の長方形H2や無条件H3ではない。後から残集合でCapを再選択しない（v4 §1）。
- **E**：閾値ごとの「局所定理の入力を満たす集合」対「実際の全入力対象集合」を同一視しない。以下の表は13欄と現在索引で識別できた下位枝の監査。Eを残した入口・幾何は未監査であり、全引用の行単位検証は完了していない。

## 13欄の対応

|紙§4の行 / Lean欄|原資料（細目は枝別台帳）|現状と最小残り|
|---|---|---|
|1 early|Early/EARLY、短軸1143b1e、Gap1〜4の各固定稿|A/B/C/E。偶対角と固定例はK。一般奇奇対角、短軸全分岐取込、Gap2実列、Gap3公式根、Gap1/4未覆部。|
|2 firstAxes|Axes/PROOF §A–F；FOUR〜TWELVE；SIX_ONE §§1–2；ELEVEN-HANDOFF §§1–4|A/B/C/E。4行の既存Kと他の狭いKは保持。SIX_ONEのCauchy局所と共通積はK、実全受信先は未統合。a=11のE11実記録、a=12および5–10の長軸の全分岐照合はE。|
|3 smallDeficit|ROW3 §§1–5、WIDTHFREE_SECOND、HIGHER、SHARED_SPINE、THIRD|A/B/C/E。SmallDeficit87.exact_splitは帰着。端点の実係数・同一点接触・核の全幅供給を分離。|
|4 smallWide|SmallActualRecords/Wide/PROOF、TWELVE/SEAM、CORE_FANS §§1–3（v4 §4–5）|A/B/C/E。b=65–273、274–599、b≥600の非同型枝、全同一WC実入力の供給が残る。|
|5 Middle.smallLower|406860f LOWER §§1–3、PACKETS31 §§1–2|K。Packet.Lower26.smallLower。有限件数だけでなく個別無条件終端を消費済み。|
|6 Middle.smallUpper34|406860f LOWER34 §§1–4、EXCEPTIONAL_COLUMNS|K。SplitBatch27.Narrow.smallUpper34。p=kは元の式を直接確認した局所例で、一般MARKED k<aの適用外。|
|7 Middle.smallUpper35|406860f UPPER35 §§1–2|K。SplitBatch27.Upper35.smallUpper35。使用済みMiddleへの結合K。|
|8 outer|Integrated/Axes25To47/DISPATCH 第8行、HALL_WINDOW、LINEAR_MIXED|A/B/C/E。近側HALLと遠側3経路。四所有者は代替路、既存Kを保持。|
|9 braid|fc29f19 BRAID/BRAID_WINDOW §§1–3、27e4edf BRAID-COMMON §§1–4、v4 §3|A/B/C/E。正規化・共通標点の論証、各full/embedded実列と全区間の範囲を分ける。|
|10 projective|Integrated/Axes25To47/DISPATCH 第10行、PROJECTIVE_COVER・GLUING・CONCLUSION、v4 §4|A/B/C/E。142/143の同一チャート局所K、QuotasP/CapacityPと同一点の最終幅・記録・費用・旗はEが残る。|
|11 centered|CENTERED §§1–2、v4 §2,6、Hall/positive原稿|A/B/C/E。paired配送と同一Planの容量、Hall/positive全域の異なる実配置を分離。|
|12 upper47|UPPER47、HIGHER/MARKED、v4 §4–5|A/B/C/E。MARKED42局所数学と原定義を対照。自己・送信標識・共通実配置は残る。|
|13 largeFirst|Integrated/Large/PROOF、FIRST_1000/FORTYEIGHT各端点、訂正版27e4edf、v4 §5|A/B/C/E。既存実端点と数値順位、非整除の同一実profileを分離。|

## 数学の修正・禁止の記録（現行新Dとはしない）

1. 旧 STATIONARY_FOURIER の L+c≤ab/q は偽。q=⌊E/b⌋>0 とすると qb(L+c)≤abL より正しくは L+c≤aL/q。厳密例 a=b=48,c=100 は L=94、E=1116、q=23 で 194>2304/23。訂正版 [27e4edf STATIONARY_48_REPLACEMENT](https://github.com/miracleyacchi-lab/open-math-research/blob/27e4edff294658a3bf61af1cb7d04686439c14aa/Friedland/Workstreams/RECT-H3/2026-12-17/PaperProofFromH3/StationaryGeometry/STATIONARY_48_REPLACEMENT.md) に置換。訂正版の容量結果だけで別の実profileを保証しない。
2. ElevenCoreの「普通の制限全射＋最大階数⇒固定支持の全射」は偽。v4 ELEVEN-HANDOFF §1 の明示反例（全写像の残余2×2 det−5、固定支持の核F）。既に採用禁止の短絡であり、公式H3反例でも現行原稿の新Dでもない。実B・Γの固定ペア曲線を用い、同一記録と費用・ガードをEとして追う。
3. SIX_ONEの「新しい積が現受信先spanの外 ⇒ その中軸因子が既使用の所有者spanの外」は一般には導けない。yが既出でも z を変えると積は外へ出得る。原 SIX_ONE §2最終2段は順序付き核基底での選択を主張するので、そこに新しい空間を増やさず二つのproper部分空間の同時回避（分類B）を供給する。既使用集合の本数が核の次元未満、受信spanが⊤でない間に限る。別々の受信先に異なるゲージのまま証明を連結しない。
4. THIRDの誤ったFIVECORE参照先770ee673は ROW3 §4 で b505b832 に修正済み。c/ gcd(R,c)≤4 は固定R区間の末尾連続部分だけを外す条件で、一般の単調性は使わない。
