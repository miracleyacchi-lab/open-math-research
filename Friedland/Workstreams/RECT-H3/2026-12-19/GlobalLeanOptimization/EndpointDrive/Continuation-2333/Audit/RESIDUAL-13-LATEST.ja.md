# P12残存域（21:59パケット基準）

公式起点は RectangularH3.Backwards107.official_after_first_axis10_below_split2113 : H3Exact ↔ Ends scopeAfterFirstAxis10BelowSplit2113。P12 exact canonical root は h3-root-2113/FreshClosureBelow10/FreshFinal/FirstAxis10BelowSplitCut2113.olean、SHA256 aa89133ea88b5ccd336b27215e075a827f51983d887b1684b77eabfa569176c1。strict/K/audit接受済み。以下では P_i を実 Lean の Scope 略記とする。元本 Coverage.lean と P7–P12 の証明本体、および h3-publish-2113/Audit/RESIDUAL-13-LATEST.ja.md の検証済み基表を照合した。

各行の真の義務: ∀ a b c, Strict a b c → P12 a b c → Cap P12 a b c → 当該条件 → GridSpan a b c (expected a b c)。
R=expected a b c、E=deficit a b c、L=a+b−2。元 Cap P a b c は c+1<Upper a b → P a b (c+1) → expected a b (c+1)≠R。Strict は 4≤a≤b<c<Upper=(a−1)(b−1)。行の範囲は重複し、排他的件数ではない。

## Scopeの正規形（展開の意味、別Lean定理ではない）

P0 = scopeAfterP38WideG9Centered1571818（native P38、G9広幅偶/奇/混合、CENTERED157を保持）。各i=1..12について P_i=afterHit P_(i−1) H_i。したがって P12(a,b,c)∧Cap P12(a,b,c) は P0(a,b,c)、同じ点での全祖先 Cap P0,...,Cap P12、および ¬H1,...,¬H12 と同値。Cap は P_i の個々の次幅述語であり、全てを Cap full に置換しない。P0 は元P38までの古い切断とCapを含み、ここから落とさない。

| i | 実Hitと成立範囲 |
|---|---|
|1| centeredPureQuotaPairHit1858 : (32,50,90) 又は (34,50,100) |
|2| evenPureQuotaHit1858 : ∃ n,m0,m1,q0,q1, a=2n ∧ EvenPureQuota1858 n b c R m0 m1 q0 q1 |
|3| pureNumericRosterHit1858 : Nonempty (PureNumericRoster1858 a b c R) |
|4| firstAxis447Hit1858 : (4,4,7) |
|5| firstAxis469Hit2033 : (4,6,9) |
|6| firstAxis7ShortShiftHit2033 : a=7,b=2m,c=2m+6,m≥5 |
|7| evenShortShiftHit2033 : a≥7,b=2m,c=2m+a−1,m≥5,R=am+⌊(a+3)/4⌋ |
|8| evenT2ShiftHit2113 : a≥7,b=2m,c=2m+a,m≥7,R=am+⌊(a+1)/2⌋ |
|9| firstAxis556Hit2113 : (5,5,6) |
|10| odd7ShortShiftHit2113 : a=7,b=2m+1,c=2m+7,m≥17 (R=7m+6) |
|11| firstAxis9BelowSplitHit2113 : a=9,b=2m,c=2m+8,5≤m≤12 (R=9m+2) |
|12| firstAxis10BelowSplitHit2113 : a=10,b=2m,c=2m+9,5≤m≤7 (R=10m+2) |

## 各葉の実効差分

|元Piece葉|追加条件|現行残存への実効差分と次入口|
|---|---|---|
|firstAxes|a≤12|E=L+2全域はP38で空。a=b=4、(a,b)=(4,5)の旧P4 Scope-only空性はstrict/K受理済みでP12へ射影可、追加cutではない。P4–P12の短幅/固定点以外に全域閉鎖なし。a=9,m=13..30の既固定cyclic roster は別監査の費用障害で機械延長不可。その幅の実Scope生存は未主張。|
|largeFirst|48≤a|P7/P8偶数短幅との条件付き交差、旧balanced/adaptive/HIGHER切断は保持。V24 8.15/8.17の紙面条件を元物理全射まで供給した独立受理は未確認。|
|smallWide|13≤a≤24,b≥65|旧G9共通WideBudgetは公式除外済み。P7/P8の短幅は別条件。G9小t/ギャップ外/予算外の一括実配送は未供給。|
|early|c≤L+4|P6–P8,P10–P12の実短幅とP9を保持。AllPencilSpare/Matchingは元祖先にあり、同ゲートの再排除は不要。c≤Lおよび短正側でゲート外の実通常列・余剰配送が残る。|
|smallDeficit|E≤3b|P9の点はこの葉にも所属。P8,P10–P12の新一般域はE>3bで交差しない。 (13,13,91;134) のP12 Strict∧Scope∧Capは既実受理、BAND物理出口は別義務。|
|smallLower|13≤a≤24,b≤64,L+5≤c,c+6≤2L|A17/wing祖先維持。今回短幅切断とは非交差。付録Sの整数割当と同一元接行列の読戻しが未供給。|
|smallUpper34|13≤a≤24,b≤34,2L≤c+5,3b<E|短幅の新Hitとは非交差。上側の元独立代表から同一実支持/全rankが未供給。|
|smallUpper35|13≤a≤24,35≤b≤64,2L≤c+5,3b<E|直上と同じ物理義務、幅35境界を保持。|
|outer|25≤a≤47,400a≤b|P7/P8の t=c−L=1,2 偶数短幅と条件付き交差。元通常列/余剰配送の別証人を要す。既祖先balanced quotaの幅条件だけでは物理予算は出ない。|
|braid|25≤a≤47,4a≤b<400a,L+5≤c≤L+b|短幅の新Hitと非交差。既局所satellite parkingのみでは同じ元配置の全rank未供給。|
|projective|25≤a≤47,4a≤b,L+b<c|PureNumericRoster は必要条件3c≤4Lのためこの葉の出口にならない。各商を同一ラベル・共通コアから埋めるgeometryが残る。|
|centered|25≤a≤47,b<4a,L+5≤c,c+6≤2L|CENTERED157・固定2点・quotaのcut維持。今回短幅と非交差。中央の最新同一raw hHall/hReadは別担当の実receiptを使用。|
|upper47|25≤a≤47,b<4a,2L≤c+5|PureNumericRoster はアクセス不可（3c≤4Lに反する）。117鍵の原・標数0・同一物理配置でのrankに対する無条件出口は未確認。|

大分類の空性を棄却できるのは実Scope∧Capの明示例がある範囲だけ。幾何証拠なしに現行残存がゼロとも断定しない。P12でのBAND91生存とa4旧空性は別の独立受理による。新たなcutは実親への消費・厳格/K・公理監査が揃った場合だけ追記する。

### 採否の差分（まだ新規Lean受理ではない）

P7のfirst二軸swapだけでは b奇数の新域は得られない。swap後の第一辺を b≥11、a=2m≤b とすると b は奇数、q=⌊(b+3)/4⌋≥3、s=b−4(q−1)≤3。既受理 even_short_rank_data2113 の gate (q−1)(2b−3)<s*m は左≥4b−6、右≤3b/2 で偽。P8 swap後の奇数第一辺 b も (b−1)^2<2m≤b に反する。どちらも旧結果の再検証・live候補列挙は停止。

a=6の新候補は別の実幾何: b=2m+1,c=2m+6,m≥5、R=6m+5。a<8なので PureNumericRoster1858 には属さず、第一辺3組のため evenPureQuota の minPairs≥4 条件も不成立。M=m+1（i=0だけm）、d=(0,1,1,1,1,0)、実+3ドナー。g=0需要m+1、g=1需要m−4を幅1のM=m+1で担い、他は−3。t≥4 かつ幅スロットは2⌈(m+1)/4⌉≤m。元の outer shift consumerに直接渡す。同一配置の計画であり、新しい一般ラッパーではない。実非空候補は (6,11,16;35)。R次幅=36。明示的旧ゲートと祖先CapのLean証明なしにP12 liveとは数えない。

### 現行P13（P12との差分）

OfficialAfterBelowQSymbolic2159 の actual/fresh 受理による P13 = afterHit P12 belowQSymbolicHit2159。Hit は ∃h,m, 2≤h,2h+1≤m≤2h²+2h,(h−1)(8h−1)<5m,a=4h+1,b=2m,c=2m+4h。正確な R=(4h+1)m+h。P12で真正な例 (13,20,32;133) を除外 (early)。常に c=L+1、E=(4h+1)m−h>3b。h=2 はP11のm=5..12に完全包含されるので firstAxes の新差分ではない。smallWide の論理的交差は h=4,5 で b≥65 の条件を別に要し、largeFirst の論理的交差は h≥12。outer のa=25..47では h≤11,m≤264 なので b≤528<400a で非交差。他の上側/中央葉との直接交差もない。追加の実Scope非空性は確定例以外に主張しない。

### 現行P14（P13との差分）

RectangularH3.Backwards107.official_after_odd6_short_shift2159 : H3Exact ↔ Ends scopeAfterOdd6ShortShift2159。P14 = afterHit P13 odd6ShortShiftHit2159、Hit は ∃m,5≤m ∧ a=6 ∧ b=2m+1 ∧ c=2m+6。一般 GridSpan 6 (2m+1) (2m+6) (6m+5) と正確 rank を厳格/Kで受理。実P13の Strict∧Scope∧Cap を満たした (6,11,16;35) を実際に切断。E=6m+1≤3b=6m+3 かつ c=L+1 のため firstAxes, early, smallDeficit だけと交差。他の葉と重複計上しない。actual/fresh object SHA256 15b624e39853915d14a76a2552fe826c7235c4dd881a2fe47e47a8a1ba4f3ff0。旧P13 BAND91とP14の不交差は形式確認が別担当、BAND物理rankは別義務。

### 現行P15（P14との差分）

RectangularH3.Backwards107.official_after_odd_short_tail2159 : H3Exact ↔ Ends scopeAfterOddShortTail2159。P15 = afterHit P14 oddShortTailHit2159。条件 h≥2,1≤e≤3,m≥h+1,a=4h+e,b=2m+1,c=2m+a と a(2a−3)<(4−e)(4m+2a−1)。R=am+3h+e、E=am+h>3b、c=L+1。実P14上で (9,17,25;79) が非空で、P15で切断済み。actual/fresh SHA256 4a66e95c375a6f039b1c6dde19d203d1db07b044df4ecb64c6b44e822f21523c。firstAxes/early と、条件を加えた largeFirst/smallWide/outer に論理的交差。後三者で追加の真の非空点は未確認。smallDeficit・large-c葉・中央はこのHitと非交差。a=4h はe≠0のためこのP15では排除されない。

### P16（P15との差分）

RectangularH3.Backwards107.official_after_odd_four_short_shift2159 : H3Exact ↔ Ends scopeAfterOddFourShortShift2159。P16 = afterHit P15 oddFourShortShiftHit2159。Hit は ∃h,m, h≥2,m≥h+1,(h−1)(8h−1)<4m+2h,a=4h,b=2m+1,c=2m+a。R=am+3h（狭義のrank gateは別の厳格・独立受理したiff）。4値ブロックでの実群化配分を、元の同一owner roster・物理 full cyclic consumer へ接続。数値階数テストだけではない。P15の実残存例 (16,45,60;364) を実際に除外。P3 PureNumericRoster の不成立は全owner幅合計と受信側weighted需要を両検証済み。E=am+h>3b,c=L+1 で、firstAxes/early と、条件付きに largeFirst/smallWide/outer のみと交差。P15の a≡1,2,3 mod4 とP16の a≡0 mod4 は互いに素。a≥48などでの個々の実Scope非空性はこの試験点から推論しない。13葉の全域閉鎖ではない。

### P17（2253、実受理）
RectangularH3.Backwards107.official_after_four_short_shift2253 : H3Exact ↔ Ends scopeAfterFourShortShift2253。
P17 = afterHit P16 fourShortShiftHit2253。Hit a=4 ∧ 8≤b ∧ c=b+3。実非空 (4,10,13;21)。firstAxes・early・smallDeficitのみ交差。P17 object df813e8e03370c328adcf3ceaf323de25b2dc1d07c9872cafd855a94b42b1efe、同一SHA空選択再生。13葉全域閉鎖は0。
V24 6.36（a∣R または b∣R）は祖先Spareに完全包含：ceiling ab c≤R(a+L(b,c))、R=am を代入し a>0 で消去して bc≤R+m L(b,c)（第二軸は置換）。6.86の偶数owner 2s ではR/s偶数なら6.36、k=E/s≤2はStrictのE≥L・両軸≥5より不能。odd mかつk≥3は同じ物理変数上の共同商・一階配送・動くz旗の原入口が未供給。V24の主張だけを公式消費しない。
OUTER(25≤a≤47, b≥400a) の短幅数式監査（Lean未形式化、公式増分0）：既受理P7/P8は偶数幅t=c−L=1,2を覆う、P15/P16は奇数幅t=1を覆う。奇数幅t=2はa∣RでSpare、t=3は旧AllFour、偶数幅t=4はa∣RでSpare。奇数幅t=4・偶数aはEvenPureQuotaの候補（実budget全型未確認）、奇数aはP3の別ロスター候補を確認中。c≤Lやt≥4の全域は証明されていない。上側・中央・braid/projectiveの全域閉鎖とは別。

### P18（2253、実受理）
RectangularH3.Backwards107.official_after_below_two_symbolic2253 : H3Exact ↔ Ends scopeAfterBelowTwoSymbolic2253。
P18 = afterHit P17 belowTwoSymbolicHit2253。∃h,m, h≥2,2h+1≤m≤h²+h,(h−1)(8h+1)<6m,a=4h+2,b=2m,c=2m+4h+1。R=am+h,E=am−h,c=L+1。実P17例(14,18,31;129)を除外。元のP16で生存を証明し a≠4 でP17へ輸送。前回P13のa=4h+1とは別。二つの受信先への同一送信者の分割配送は全配分・合法性・予算まで受理。firstAxes/early、条件付きにsmallWide/largeFirst/outerの論理的交差に留め、各葉で実非空と断言しない。E>3bの下位枝交差は正確条件別判定。現時点で公式新cut 2、全13葉閉鎖0。

### P19
RectangularH3.Backwards107.official_after_odd5_short_shift2253 : H3Exact ↔ Ends scopeAfterOdd5ShortShift2253。
P19 = afterHit P18 odd5ShortShiftHit2253。Hit ∃m≥4, a=5,b=2m+1,c=2m+5、R=5m+4。真のP18例(5,9,13;24)除外。firstAxes/early/smallDeficitのみ交差。P17とP18の定理・祖先Capを全部保持。BAND91のP19実所属が改めて合格。全13葉閉鎖0、最新公式cut合計3。

### P20 (2333, strict/audit/K＋同一SHA空選択再生)
RectangularH3.Backwards107.official_after_below_three15_2333 : H3Exact ↔ Ends scopeAfterBelowThree15_2333。P20=afterHit P19 belowThree15Hit2333。∃m,8≤m≤10,a=15,b=2m,c=2m+14、R=15m+3、L=2m+13、E=15m−3>3b。earlyだけと交差（a=15,b≤20,c=L+1）。P19の実残存例(15,18,32;138)を切断した。全3形の実残存を主張しない。object ba51f064d1bdad5a4b4265c21082a125537c6d32baba27fc39ead846f1599f37。
### P21 (2333, strict/audit/K＋同一SHA空選択再生)
RectangularH3.Backwards107.official_after_odd_t2_residual_6713_2253 : H3Exact ↔ Ends scopeAfterOddT2Residual67132253。P21=afterHit P20 oddT2Residual6713Hit2253、a=6,b=7,c=13。R=23,L=11,E=19≤3b、firstAxes/early/smallDeficitだけと交差。P20の実残存例そのものを除外。object 7dba9390b8ab686152cbc9b9f8b4625dbd073ca15e1fcc1159fba272c2b60932。P16以前からの祖先CapおよびP17–P21を保持。新cut2、13葉全域閉鎖0。正準P21の13条件表はP21-CANONICAL-13.ja.md。
