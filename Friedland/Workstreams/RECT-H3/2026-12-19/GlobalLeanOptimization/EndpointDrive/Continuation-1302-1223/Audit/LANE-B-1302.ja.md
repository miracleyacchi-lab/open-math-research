# 13:02 担当B：箱A全幅hcheckと既受理幾何の実消費
- 固定：旧V24実資料/原source対応、BoxATags1225のstrict/audit/K、95,628原真top・558 code、P50 actual finite mixed complement、既受理(13,22,55;179)。旧checkerの健全性は再検証なし。巨大点探索なし。
## 新受理
- BoxAWholeDivisor1302 (RectangularH3.Backwards107.spare_slice_of_exact_divisor1302, grid_rank_top_whole_divisor1302, direct_first_rank_box_half_divisor1302)：元MidSpareCritical.grid_sliceを厳密真topに実消費。a|rまたはb|rの全割を無条件GridSpanにし、A-Dの未供給は (a|2r∨b|2r) ∧ ¬a|r ∧ ¬b|r の半割だけ。source c3be511721058514ff3545cc42381d1f3c4b9b0a43a0db367948bd7537075a29; olean f7912cb0bd36cdecd7049be4fe512c2c5c69e17d6dbc6fb68094024a0af7661b。実receipt Divisor/BoxAWholeDivisor1302.*。
- BoxANumeric1302：純Init raw Nat式による source nibble のexact twin（新fallbackタグなし）。source 0cc81b609b0c172619958a9a135afd611d5429f644c09777994c7b641726b621; olean daf12ee286a68839ff9915972f856712fbd20919f87a7c73e76b154994c04086。元BoxATagsとの等式は別bridge待ち。
## 実測による採否
- A13 全52幅を元BoxATags importで直接決定：strict 8.103s RSS3431468 KiB kernel memory error exit1、K未実施。元 source a2158b294bda6c70c93196f393ba6427ce9feaffac9a7c83c67e80253d6b38ff、A13/ logs固定。再走なし。
- A13 純Init exact raw：strict19.176s RSS2898716 exit0、audit0.498s RSS763480 exit0、K17.029s RSS2830324 exit124。独立未合格、olean未受理。制限据置。直接4幅/worst幅pilotはより軽いpathを進めるため未起動撤回、重複検証しない。
- BoxANumericBridge1302 r0 strict13.317s RSS2785708 exit1：Bool coerced decideのsimp不足、unused simp linter。原source/log Failed/Bridge-r0。r1はEligible/PremiseそれぞれのBool等式→by_casesで合成する小型修正。
- BoxAStream1302 r0 strict0.712s RSS489564 exit1：2件 unused simp lintのみ、公理出力standard3以下。原source/log Failed/Stream-r0。r1はunused simp argsを削除。純Bool ble/blt と code>>>4 streaming が同じraw checkerであることをkernel証明する。r1受理後のみA13streamを実測し、残幅を分割する。
## 残る真の数学義務
AのhP/Uは全域供給未確認。E>3bなので旧higherStaticBudget(E≤3B≤3b), Case3a high(2E≤3b)条件外、wide sqrt b≥350条件外、third wing c=L+3<L+5。BAND/D7/D8/D9/G29固定点のAへの無断流用なし。V24 7.18(7.19/20/P.3実共有セル)、7.27(7.21/22/Q等の同一配置商とrank排除)の未供給は維持。その他H/C/B/J/R/S は既存のsource arithmetic結果だけでGridSpanにしない。
BoxAKnownMixedPoint1302は既受理(13,22,55;179)からexact mixedShortHitへ直接供給予定（live探索なし）。X.3原(75)と旧mixedShort長さは別、長門を旧Hitに流用しない。既受理new X2 collision短門は別ルートで保持。
新規A全称GridSpan・公式cutは現時点なし（全割の無条件点族とA-D consumer縮約は受理）。B/Cの全称も未供給。
- Dタグ源11024行の外部算術内訳: 全割7461、半割のみ3563（P50 live数・新cut数ではない）。全割条件は一般の受理定理を実消費済み。hcheck全558幅の供給が終わるまで源全体のLean網羅は数えない。
- 高速streamの最小比較が必要となる理由はraw A13 K17秒停止。BoxAWindow1302はさらに全eligibleから r>ab/2 と r<ab−3b を証明し、元checkerの前後不適格インデックスを除いて同じpacked source digitsだけ検査する。新必要条件だけの追加ではなく元チェックへのexact健全含意。stream受理後の比較用ticket依存待ち。原codeは一切変更していない。
## 13:20追記：元checkerへのexact再接続と高速化受理
- `boxANumWidth_eq1302 (a b code : ℕ) : boxANumWidth1302 a b code=boxAWidthCheck1225 a b code` と `boxAWidth_of_num1302` accepted。Bool同値の末尾とunused lint修正のみ。strict2.698s/2790164KiB、audit1.899s/2763392、K3.171s/2454440。source0697bff3ac35bebcb9bb472df252b1f09051892ca55e4980aa52811a2a7b5865, object0f64b1688d8ee512387d42108f3ef219f3c0ada8472d8553062dee433e87f6de.
- `boxAStream_width_eq1302` accepted。source2128479e8acd3e167340714f03de76ce3a7acc3ef589f5fe8d208931cb71530f, object1e8b245599f2d8578e53e01f007e2620506068b0590b8a0311e576cabf9a44c2. Bool全条件のexact同値、元nibbleを4bitずつ順次処理。
- `boxAStreamWidthAll13_sound1302 {b:Nat} (hb:13≤b) (hB:b≤64) : boxANumWidth1302 13 b (boxAStreamCode131302 b)=true` accepted。全52幅のoriginal source、4908 eligible行。strict14.697s/1973700,audit.651/763632,K15.729/1913368。source ce1f4dee7b80740ad224c066a1660cb9361ea209775996247e81989d901b5123, object7d6b92874029658d0d217c66330be8ee41ee1b1e295540e4083a05690547e482。
- `boxAWindow_implies_num1302 {a b code:Nat} (h: boxAWindowWidth1302 a b code=true) : boxANumWidth1302 a b code=true` accepted。適格なら ab/2+1≤r<min1344(ab−3b) をLeanで示し、除外したindexは非適格であるため元checkでtrue。strict.783s/828608,audit.467/798048,K2.027/740220。source d0fe1de7584db70f63289a09c9ab8c27bd7f01eb43448dd939144b2388a0a714 object8e37a32f5213ba04d1f4e79f17eaac086ca46b2a662f19441f076b6c53ba0671。
- `boxAWindowWidthAll24_sound1302 {b:Nat} (hb:24≤b) (hB:b≤64) : boxANumWidth1302 24 b (boxAWindowCode241302 b)=true` accepted。最大scan群41幅の実測 strict8.505s/1771440,audit.458/800056,K9.720/1693768。source 160871f188b68cd9e2cd7e1c72fb027bd51847b069fa89a708eeda5fbbe49358 object874d1377f7e07d490239b048dd8e710b0989b337ee7b99046c9509f53a03a37e。
- 以上は原sourceタグ算術の健全性と全幅比較のみ。各受理票のsource/olean/strict/kernel checksumは Numeric/*.accepted にあり、元checkを改変したりタグをrank証拠と誤認しない。幾何のhHalf/hP/hU/hOtherは未供給のまま。
- `boxA13_hcheck1302 {b:Nat} (hb:13≤b) (hB:b≤64) : boxAWidthCheck1225 13 b (boxAStreamCode131302 b)=true` accepted。旧checkerへの実供給。source12bd423e82a4bee4213f5dc56ea5a28505405899b91efce3448b849cc69abb63 objectbc7747dc75862e2a36c078fb3016a08fbb9ce0982bd3e361cd2828c7d509cf34、純total6.947s。初回は監査宣言の名前空間のみ不足、未受理物はFailed/A13HCheck-r0保存。
- A13とA24で算術93/558幅。残465幅をa=14..23に分け、受理済みWindowの共通健全性で原タグを検査する。未検証コードを合格扱いしない。全て揃ったときだけBoxAMixedNumericAll1302→BoxAMixedFullHCheck1302でhcheckを供給する。元sourceのタグ変更なし、既受理2群の再検査なし。
## 13:24最終：A全称hcheckを実供給【厳格/独立/audit合格】
```lean
RectangularH3.Backwards107.boxA_full_hcheck1302 :
  ∀ a b, 13≤a → a≤24 → a≤b → b≤64 →
    boxAWidthCheck1225 a b (boxAMixedNumericCode1302 a b) = true
```
正式 source Numeric/BoxAMixedFullHCheck1302.lean SHA 79fbde19360ddc301a98d3dcf1ed52281e43ee2dd6b07c7e6b5f3d7cb294316e、olean 0fb0c04233ba79f9c01805e2cc4ca2b156ec6a68a504e9d54c14d8facfa62138。strict2.558s/2786816KiB、audit2.125s/2765576、K3.118s/2456480、全部exit0・標準3。strict SHA b8e130f4f4ec167a6a700ab3383d353de69fb52e08945a52fa23f0c6e77cf525、kernel SHA 53378b0e22deb7bfe8dae456aad0145f02381520c10a49a9235414165cd6ef0e。
原A13全stream、A14..24 exact縮約windowの全558幅（元source eligible95,628行）を順次strict/audit/Kで受理、最後のBoxAMixedNumericAll1302→BoxAMixedFullHCheck1302も受理。全幅は単なる外部計算でなく元BoxATags1225 checkerへの全称証明済み。原タグsource e7c1771444c3db1b0c67f50c5ee750b49570b07bbebe6bd803d2066f1745dcd4 を変更しない。各実測・SHAは Report/BOX-A-ACCEPTANCE-1302.tsv、Numeric/*.accepted。全て単一dispatcher。
実最終適用：
```lean
direct_first_rank_box_half_divisor1302 P
  boxAMixedNumericCode1302 boxA_full_hcheck1302
  hHalf hP hU hOther
```
元 (P=) P50 等を正準に選ぶ。ここで hHalf（半割のみ）、hP（V24 7.18、7.19/20含む実共有セル）、hU（7.27、実同一配置商消去）、hOther（4≤source tag≤9、H/C/B/J/R/Sの原rank供給）だけがこのconsumerの未供給引数。hcheckは解消したが、タグ1..3以外のタグ算術はタグ域だけなので、原rank証明を別途消費する。新規無条件A全称GridSpan・公式除外は0。全割の一般無条件真topGridSpanはDivisorの受理証明済み。公式P50を変えない。
新規生成・投入停止。原A13 direct OOM、raw K timeout、bridge/stream/windowの型/名前修正、A13実consumer監査名前修正は失敗の記録を保持。その他に未検証のstream a14..24ソースは代替Window受理のため不使用。
既受理(13,22,55) mixed point の別gate consumer候補 BoxAKnownMixedPoint1302 はこの全称hcheck完遂の必要依存ではなく、未起動撤回、現受理には数えない。既存GridSpanは変更なし。Sourceのみ KnownPoint。
